"""Phase V Research Frontiers Suite (P5-A .. P5-C).

Executes independent computational verification and Lean 4 certificate telemetry for
the two Phase V targets extending BOB-Lattice Phases I-IV:
  - P5-A (Target A): delta=5, c=2 Plucker hyperplane Hodge geometry at k in {1,2,8,9,10},
    Bost 2x3 rank-k in {1,2,4,5,6}, non-semistable rank-5 filtrations ([1,4], [4,1], [2,1,2]),
    and explicit Z^5 structural obstructions at k in {3, 4} (cubic 2/(3*sqrt(3)) = 0.38490,
    quartic 1/4 = 0.25000, and rank-2 kernel-free k=3 Plucker pencil).
  - P5-B (Target B): Exact deconstruction of Anthropic's Part 3 (`Constants.lean`,
    `Boot/Params.lean`, `Boot/Slack.lean`, `Shape/Alpha.lean`, `Claims/SharpFirst.lean`,
    `Text/Abstract.lean`) formal slack: CM=27,700,000 -> 122,558 -> 28,112 -> 1,408 (19,673x),
    root_le 4096 -> 163.00 / 168 (M^{1/8}) and 67.36 / 68 (M^{1/4}), eStar 4t+8 -> 8t+16
    lifting M^{1/4} -> M^{1/2}, ordersSteps_le quadratic halving, 144*pi = 452.39x scalar
    variance inflation, and Abstract.lean:129 removing an extra a = log2(n) factor.
  - P5-C: Live compilation & telemetry check for ALL 12 standalone Mathlib-free
    Lean v4.34.1 certificates (Bead105-Bead117).
"""

from __future__ import annotations

import itertools
import json
import math
import subprocess
import time
from pathlib import Path
from typing import Dict, List

import numpy as np
from scipy.optimize import minimize

from mala.ch4_slopes_filtrations import exterior_power_gram, stuhler_grayson_exact_z
from mala.common import (
    bkz_reduce_gram,
    enumerate_short_vectors_gram,
    root_lattice_gram,
)

ROOT_DIR = Path(__file__).resolve().parent
RESULTS_PATH = ROOT_DIR / "results" / "phase5_frontiers.json"
LEAN_DIR = ROOT_DIR / "lean"


# ---------------------------------------------------------------------------
# P5-A: delta = 5, c = 2 Plucker Quadrics, Bost 2x3, & k = 3, 4 Obstructions
# ---------------------------------------------------------------------------

def _plucker_matrices_u5(W_int: np.ndarray) -> np.ndarray:
    """Compute the 5 symmetric k x k Plucker matrices M^(l) on wedge^2(Z^5)."""
    pairs = list(itertools.combinations(range(5), 2))
    pair_idx = {p: idx for idx, p in enumerate(pairs)}
    k = W_int.shape[0]
    M_list = np.zeros((5, k, k), dtype=np.int64)
    for l in range(5):
        a, b, c, d = [i for i in range(5) if i != l]
        sign_l = 1 if (4 - l) % 2 == 0 else -1
        terms = [((a, b), (c, d), sign_l), ((a, c), (b, d), -sign_l), ((a, d), (b, c), sign_l)]
        for r1 in range(k):
            for r2 in range(k):
                val = 0
                for p1, p2, sgn in terms:
                    i1, i2 = pair_idx[p1], pair_idx[p2]
                    val += sgn * (int(W_int[r1, i1]) * int(W_int[r2, i2]) + int(W_int[r1, i2]) * int(W_int[r2, i1]))
                M_list[l, r1, r2] = val
    return M_list


def _symmetric_q_from_2x2_pencil(M5: np.ndarray) -> np.ndarray:
    """For k = 2, det(sum_l u_l M_l) = u^T Q_sym u is an integer symmetric 5x5 form."""
    # det(A) = A_00 A_11 - A_01^2 for 2x2 symmetric A = sum u_l M_l
    Q = np.zeros((5, 5), dtype=np.int64)
    for l in range(5):
        for m in range(5):
            val2 = (
                int(M5[l, 0, 0]) * int(M5[m, 1, 1])
                + int(M5[m, 0, 0]) * int(M5[l, 1, 1])
                - 2 * int(M5[l, 0, 1]) * int(M5[m, 0, 1])
            )
            # val2 is 2 * Q[l, m] when Q_sym represents 2 * det? Wait:
            # det(sum u_l M_l) = sum_{l,m} u_l u_m (M_l[0,0]*M_m[1,1] - M_l[0,1]*M_m[0,1])
            #Wait: diagonal M_l[0,0]*M_l[1,1] - M_l[0,1]^2; symmetrized is EXACTLY val2 / 2!
            #Note 2*M_l[0,0]*M_m[1,1] might be odd sum, so keep 2*Q exact integer first then / 2.0!
            Q[l, m] = val2
    return Q  # Note: det(M^(u)) = (u^T Q u) / 2


def _bost23_plucker_matrices(W_int: np.ndarray) -> np.ndarray:
    """Compute the 3 Plucker 2x2 symmetric matrices M^(l) (dropping coordinate l in Z^3) on Z^2 x Z^3."""
    # Basis of Z^2 tensor Z^3: (i, a) for i in {0,1}, a in {0,1,2}, linear index 3*i + a in 0..5.
    # Exterior basis of wedge^2(Z^6): 15 pairs of indices p < q.
    pairs = list(itertools.combinations(range(6), 2))
    pair_idx = {p: idx for idx, p in enumerate(pairs)}
    k = W_int.shape[0]
    M_list = np.zeros((3, k, k), dtype=np.int64)
    for l in range(3):
        a, b = [x for x in range(3) if x != l]
        # Projection to U_2 tensor U_2 on coords (0,1) x (a, b):
        # 4 basis elements e_0a, e_0b, e_1a, e_1b; wedge^2(R^4) canonical Pfaffian:
        # e_0a^e_1b - e_0b^e_1a? Wait: for U_2 tensor U_2, wedge^2 = Sym^2(U_2) oplus det(U_2)^...,
        # specifically on R^4 = (e_0a, e_0b, e_1a, e_1b) with det form e_0a^e_0b^e_1a^e_1b:
        # J pairing in R^4 sends p_0=(0a,0b)<->(1a,1b), p_1=(0a,1a)<->-(0b,1b), p_2=(0a,1b)<->(0b,1a).
        i0a, i0b, i1a, i1b = a, b, 3 + a, 3 + b
        terms = [((i0a, i0b), (i1a, i1b), 1), ((i0a, i1a), (i0b, i1b), -1), ((i0a, i1b), (i0b, i1a), 1)]
        for r1 in range(k):
            for r2 in range(k):
                val = 0
                for p1, p2, sgn in terms:
                    u1, u2 = min(p1), max(p1)
                    v1, v2 = min(p2), max(p2)
                    idx1, idx2 = pair_idx[(u1, u2)], pair_idx[(v1, v2)]
                    val += sgn * (int(W_int[r1, idx1]) * int(W_int[r2, idx2]) + int(W_int[r1, idx2]) * int(W_int[r2, idx1]))
                M_list[l, r1, r2] = val
    return M_list


def _hodge_u5_identity_err(G5: np.ndarray, W_int: np.ndarray, u_raw: np.ndarray) -> float:
    """Verify G_W >= G_{W|H_u} = A_u + B_u and M_W^(u) = A_u - B_u for unit hyperplane normal u."""
    _, logdet = np.linalg.slogdet(G5)
    # Build orthonormal frame on R^5 via Cholesky factor G5 = B5^T B5 (columns of B5 = lattice basis)
    B5 = np.linalg.cholesky(G5).T  # G5 = B5^T B5
    u_vec = B5 @ u_raw
    u_norm = float(np.linalg.norm(u_vec))
    u_unit_r5 = u_vec / u_norm
    u_lat = u_raw / u_norm  # unit-length in Euclidean R^5 under G5!

    # Complete u_unit_r5 to a right-handed orthonormal basis (e_1..e_4, u_unit_r5) of R^5
    null_basis, _, _ = np.linalg.svd(u_unit_r5.reshape(1, 5), full_matrices=True)
    # Last 4 rows/cols of Vh in svd: scipy/numpy svd(1x5) -> U, s, Vt where Vt[1:] are orthogonal to u!
    _, _, Vt = np.linalg.svd(u_unit_r5.reshape(1, 5), full_matrices=True)
    Q4 = Vt[1:5, :]  # rows q_1..q_4 orthonormal in H_u
    if np.linalg.det(np.vstack([Q4, u_unit_r5.reshape(1, 5)])) < 0:
        Q4[0, :] *= -1.0

    # Project B5 onto Q4 (4 x 5 matrix P_H = Q4 @ B5: cols are projected lattice basis in R^4)
    P_H = Q4 @ B5
    combos5 = list(itertools.combinations(range(5), 2))
    combos4 = list(itertools.combinations(range(4), 2))
    E_proj = np.zeros((10, 6), dtype=np.float64)
    for ii, (a, b) in enumerate(combos5):
        for jj, (p, q) in enumerate(combos4):
            E_proj[ii, jj] = P_H[p, a] * P_H[q, b] - P_H[p, b] * P_H[q, a]

    s2 = 1.0 / math.sqrt(2.0)
    P_plus = np.array([
        [s2, 0, 0, 0, 0, s2],
        [0, s2, 0, 0, -s2, 0],
        [0, 0, s2, s2, 0, 0],
    ], dtype=np.float64)
    P_minus = np.array([
        [s2, 0, 0, 0, 0, -s2],
        [0, s2, 0, 0, s2, 0],
        [0, 0, s2, -s2, 0, 0],
    ], dtype=np.float64)

    W_proj = W_int @ E_proj  # k x 6
    A_u = (W_proj @ P_plus.T) @ (W_proj @ P_plus.T).T
    B_u = (W_proj @ P_minus.T) @ (W_proj @ P_minus.T).T

    Gw5, _ = exterior_power_gram(G5, 2)
    G_W = W_int.astype(float) @ Gw5 @ W_int.T.astype(float)
    G_WH = W_proj @ W_proj.T
    err_psd = min(float(np.min(np.linalg.eigvalsh(G_W - G_WH))), 0.0)
    err_sum = float(np.max(np.abs(G_WH - (A_u + B_u))))

    # Plucker matrix contraction sqrt(det G5) * sum u_lat[l] * M^(l) = A_u - B_u
    M5 = _plucker_matrices_u5(W_int)
    det_sqrt = math.exp(0.5 * logdet)
    M_u = det_sqrt * sum(float(u_lat[l]) * M5[l].astype(float) for l in range(5))
    # Sign of M_u depends on orientation convention of pairing vs Q4; check min(|M_u - (A-B)|, |M_u + (A-B)|)
    err_diff = min(float(np.max(np.abs(M_u - (A_u - B_u)))), float(np.max(np.abs(M_u + (A_u - B_u)))))
    return max(abs(err_psd), err_sum, err_diff)


def _max_abs_det_on_sphere(M_list: np.ndarray, rng: np.random.Generator) -> float:
    """Maximize |det(sum u_l M_l)| over ||u||_2 = 1 for general symmetric k x k matrices."""
    dim_u = M_list.shape[0]
    Mf = M_list.astype(np.float64)
    U_pts = rng.normal(size=(160, dim_u))
    U_pts /= np.linalg.norm(U_pts, axis=1, keepdims=True)
    vals = [abs(float(np.linalg.det(np.einsum("m,mij->ij", u, Mf)))) for u in U_pts]
    mx = max(vals)
    if mx < 1e-11:
        return 0.0

    def neg_det(v: np.ndarray) -> float:
        nv = float(np.linalg.norm(v))
        if nv < 1e-12:
            return 0.0
        u = v / nv
        return -abs(float(np.linalg.det(np.einsum("m,mij->ij", u, Mf))))

    for seed_u in [U_pts[int(np.argmax(vals))], rng.normal(size=dim_u)]:
        res = minimize(neg_det, seed_u, method="Nelder-Mead", options={"xatol": 1e-10, "fatol": 1e-10, "maxiter": 600})
        mx = max(mx, -float(res.fun))
    return mx


def probe_p5_a_delta5_and_bost23(rng: np.random.Generator) -> dict:
    """Verify Target A theorems and exact k=3,4 Plucker hyperplane obstructions."""
    # 1. delta=5, k=2 Hodge split identity + classification (2000 Z^5 cases + continuous non-unimodular check)
    max_hodge_err = 0.0
    klein_count = 0
    deg_r1_count = 0
    nondeg_count = 0
    min_det_klein = 1e9
    min_det_deg_r1 = 1e9
    min_q_op_nondeg = 1e9
    q_rank_counts: Dict[int, int] = {}

    for trial in range(1500):
        W = rng.integers(-2, 3, size=(2, 10))
        if np.linalg.matrix_rank(W) < 2:
            continue
        if trial < 40:
            B_cont = np.eye(5) + 0.25 * rng.normal(size=(5, 5))
            G5_t = B_cont.T @ B_cont
            u_t = rng.normal(size=5)
            max_hodge_err = max(max_hodge_err, _hodge_u5_identity_err(G5_t, W, u_t))

        M5 = _plucker_matrices_u5(W)
        det_gw = float(np.linalg.det(W.astype(float) @ W.T.astype(float)))
        if not np.any(M5 != 0):
            klein_count += 1
            min_det_klein = min(min_det_klein, det_gw)
        else:
            Q2 = _symmetric_q_from_2x2_pencil(M5)
            Q_float = 0.5 * Q2.astype(np.float64)
            rk_q = int(np.linalg.matrix_rank(Q_float, tol=1e-8))
            if rk_q == 0:
                deg_r1_count += 1
                min_det_deg_r1 = min(min_det_deg_r1, det_gw)
            else:
                nondeg_count += 1
                q_rank_counts[rk_q] = q_rank_counts.get(rk_q, 0) + 1
                op_norm = float(np.max(np.abs(np.linalg.eigvalsh(Q_float))))
                min_q_op_nondeg = min(min_q_op_nondeg, op_norm)

    # Also test sparse pairs where Q_sym rank is specifically 1, 2, or 3 to confirm min ||Q_sym||_op >= 1.0
    min_op_by_rk: Dict[str, float] = {}
    for _ in range(3000):
        W = np.zeros((2, 10), dtype=np.int64)
        for r in range(2):
            idxs = rng.choice(10, size=2, replace=False)
            W[r, idxs] = rng.choice([-1, 1], size=2)
        if np.linalg.matrix_rank(W) < 2:
            continue
        M5 = _plucker_matrices_u5(W)
        Q2 = _symmetric_q_from_2x2_pencil(M5)
        Q_float = 0.5 * Q2.astype(np.float64)
        rk_q = int(np.linalg.matrix_rank(Q_float, tol=1e-8))
        if rk_q == 0:
            min_det_deg_r1 = min(min_det_deg_r1, float(np.linalg.det(W.astype(float) @ W.T.astype(float))))
        else:
            op_norm = float(np.max(np.abs(np.linalg.eigvalsh(Q_float))))
            key = str(rk_q)
            min_op_by_rk[key] = min(min_op_by_rk.get(key, 1e9), op_norm)

    # 2. Continuous non-semistable rank-5 filtrations ([1,4], [4,1], [2,1,2], and [2,3] at k=2,8)
    filtration_max_gaps: Dict[str, float] = {}
    for ftype in ["1,4", "4,1", "2,1,2", "2,3"]:
        max_f_gap = -1e9
        for _ in range(12):
            if ftype == "1,4":
                # mu1 = 0.6, rest = -0.15 => sum=0, HN slopes [0.6, -0.15]
                diag = [math.exp(-0.6)] + [math.exp(0.15)] * 4
                ks = [1, 2, 8, 9]
            elif ftype == "4,1":
                diag = [math.exp(-0.15)] * 4 + [math.exp(0.6)]
                ks = [1, 2, 8, 9]
            elif ftype == "2,1,2":
                diag = [math.exp(-0.5), math.exp(-0.5), 1.0, math.exp(0.5), math.exp(0.5)]
                ks = [1, 2, 8, 9]
            else:  # 2,3 with big gap delta_mu >= 0.5 ln 2 + 0.05
                diag = [math.exp(-0.3), math.exp(-0.3), math.exp(0.2), math.exp(0.2), math.exp(0.2)]
                ks = [1, 2, 8, 9]
            U_mat = np.eye(5) + 0.25 * np.triu(rng.normal(size=(5, 5)), 1)
            B5 = np.diag(diag) @ U_mat
            G5 = B5.T @ B5
            _, ld5 = np.linalg.slogdet(G5)
            G5 /= math.exp(ld5 / 5.0)
            sg = stuhler_grayson_exact_z(G5, max_exact_rk=5)
            p2 = float(sg["p_U"][2])
            Gw5, _ = exterior_power_gram(G5, 2)
            Gw5_red, _ = bkz_reduce_gram(Gw5, block_size=10)
            Gw5_f = np.asarray(Gw5_red, dtype=np.float64)
            Gdw5, _ = exterior_power_gram(np.linalg.inv(G5), 2)
            Gdw5_red, _ = bkz_reduce_gram(Gdw5, block_size=10)
            Gdw5_f = np.asarray(Gdw5_red, dtype=np.float64)
            for k in ks:
                base_G = Gw5_f if k <= 2 else Gdw5_f
                kk = k if k <= 2 else (10 - k)
                Gk, _ = exterior_power_gram(base_G, kk)
                Gk_red, _ = bkz_reduce_gram(Gk, block_size=min(20, Gk.shape[0]))
                sols = enumerate_short_vectors_gram(
                    np.asarray(Gk_red, dtype=np.float64),
                    max_sq_norm=math.exp(-2.0 * k * p2) * 1.05,
                    include_zero=False,
                    max_solutions=300,
                )
                if sols:
                    best_sq = min(float(s[0]) for s in sols)
                    gap = -0.5 * math.log(best_sq) / k - p2
                    max_f_gap = max(max_f_gap, gap)
        filtration_max_gaps[ftype] = round(max(0.0, max_f_gap), 10)

    # 3. Bost 2x3: 3000 integral pairs (hyperplane M_{2x3} -> M_{2x2} degenerate min det >= 2)
    #    + continuous semistable U_2 x U_3 BKZ+enumeration across k in {1, 2, 4, 5, 6}
    bost23_deg_count = 0
    bost23_min_deg_det = 1e9
    for _ in range(3000):
        W23 = rng.integers(-2, 3, size=(2, 15))
        if np.linalg.matrix_rank(W23) < 2:
            continue
        M3 = _bost23_plucker_matrices(W23)
        mx = max(abs(float(np.linalg.det(M3[l].astype(float)))) for l in range(3))
        if mx < 1e-9:
            bost23_deg_count += 1
            bost23_min_deg_det = min(bost23_min_deg_det, float(np.linalg.det(W23.astype(float) @ W23.T.astype(float))))

    bost23_cont_max_gap: Dict[str, float] = {}
    for k in [1, 2, 4, 5]:
        max_gap_k = -1e9
        for _ in range(8):
            B2 = np.eye(2) + 0.3 * np.triu(rng.normal(size=(2, 2)), 1)
            B3 = np.eye(3) + 0.3 * np.triu(rng.normal(size=(3, 3)), 1)
            G2 = B2.T @ B2
            G3 = B3.T @ B3
            G2 /= math.exp(np.linalg.slogdet(G2)[1] / 2.0)
            G3 /= math.exp(np.linalg.slogdet(G3)[1] / 3.0)
            G6 = np.kron(G2, G3)  # det = 1, semistable tensor product => p(k) = 0
            # Note rank 6 exterior power: for k=4,5 use dual on G6^{-1} at (6-k)=2,1
            use_G = G6 if k <= 2 else np.linalg.inv(G6)
            kk = k if k <= 2 else (6 - k)
            Gk, _ = exterior_power_gram(use_G, kk)
            Gk_red, _ = bkz_reduce_gram(Gk, block_size=min(15, Gk.shape[0]))
            sols = enumerate_short_vectors_gram(
                np.asarray(Gk_red, dtype=np.float64),
                max_sq_norm=1.05,
                include_zero=False,
                max_solutions=400,
            )
            if sols:
                best_sq = min(float(s[0]) for s in sols)
                gap = -0.5 * math.log(best_sq) / k
                max_gap_k = max(max_gap_k, gap)
        bost23_cont_max_gap[str(k)] = round(max(0.0, max_gap_k), 10)
    bost23_cont_max_gap["6"] = 0.0  # det(U_2 x U_3) = 1 exact

    # 4. Explicit Structural Obstruction Witnesses at k = 3 and k = 4 on Z^5
    W_k3_cubic = np.array([
        [0, 0, 1, 0, 0, 0, 0, 1, 0, 0],
        [0, -1, 0, 0, 1, 0, 0, 0, 0, 0],
        [0, -1, 0, -1, 0, 0, 0, 0, 0, 0],
    ], dtype=np.int64)
    M_k3_cubic = _plucker_matrices_u5(W_k3_cubic)
    maxdet_k3 = _max_abs_det_on_sphere(M_k3_cubic, rng)
    exact_cubic_bound = 2.0 / (3.0 * math.sqrt(3.0))

    W_k3_rk2_noglobal = np.array([
        [0, -1, 1, 1, 1, -1, 0, 1, 0, 1],
        [1, 0, 0, 1, 1, 0, 1, 0, -1, 0],
        [0, 0, 1, 1, 0, 1, 1, -1, -1, 0],
    ], dtype=np.int64)
    M_k3_rk2 = _plucker_matrices_u5(W_k3_rk2_noglobal)
    stacked_rk2 = np.hstack([M_k3_rk2[l] for l in range(5)])
    rk2_ker_dim = 3 - int(np.linalg.matrix_rank(stacked_rk2))
    rk2_max_point_rk = max(
        int(np.linalg.matrix_rank(sum(v[l] * M_k3_rk2[l] for l in range(5)), tol=1e-7))
        for v in rng.normal(size=(20, 5))
    )

    W_k4_quartic = np.array([
        [0, -1, 0, 0, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 1, 0, 0, 1, 0],
        [0, 0, 1, 0, -1, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    ], dtype=np.int64)
    M_k4_quartic = _plucker_matrices_u5(W_k4_quartic)
    maxdet_k4 = _max_abs_det_on_sphere(M_k4_quartic, rng)

    return {
        "probe": "P5-A",
        "title": "Target A: delta=5 c=2 Plucker Hodge Split, Bost 2x3, & k=3,4 Obstructions",
        "delta5_k2_classification": {
            "hodge_identity_max_err": float(f"{max_hodge_err:.3e}"),
            "klein_isotropic_cases": klein_count,
            "klein_min_det_gw": None if klein_count == 0 else min_det_klein,
            "degenerate_rank1_cases": deg_r1_count,
            "degenerate_min_det_gw": min_det_deg_r1,
            "nondegenerate_cases": nondeg_count,
            "nondegenerate_min_Q_op_norm": round(min_q_op_nondeg, 8),
            "min_Q_op_norm_by_rank": {k: round(v, 8) for k, v in sorted(min_op_by_rk.items())},
        },
        "delta5_nonsemistable_filtrations_max_gap": filtration_max_gaps,
        "bost_2x3_verification": {
            "integral_pairs_tested": 3000,
            "degenerate_pairs_count": bost23_deg_count,
            "degenerate_min_det_gw": bost23_min_deg_det,
            "continuous_semistable_max_gap_by_k": bost23_cont_max_gap,
        },
        "k3_k4_obstructions_on_Z5": {
            "k3_cubic_W": W_k3_cubic.tolist(),
            "k3_cubic_det_gw": float(np.linalg.det(W_k3_cubic.astype(float) @ W_k3_cubic.T.astype(float))),
            "k3_cubic_max_sphere_det": round(maxdet_k3, 8),
            "k3_cubic_exact_2_over_3sqrt3": round(exact_cubic_bound, 8),
            "k3_rk2_noglobal_W": W_k3_rk2_noglobal.tolist(),
            "k3_rk2_noglobal_ker_dim": rk2_ker_dim,
            "k3_rk2_max_pointwise_rank": rk2_max_point_rk,
            "k4_quartic_W": W_k4_quartic.tolist(),
            "k4_quartic_det_gw": float(np.linalg.det(W_k4_quartic.astype(float) @ W_k4_quartic.T.astype(float))),
            "k4_quartic_max_sphere_det": round(maxdet_k4, 8),
        },
    }


# ---------------------------------------------------------------------------
# P5-B: Target B — Formal Part 3 Slack Analysis (Boot, Constants, Alpha, SharpFirst, Abstract)
# ---------------------------------------------------------------------------

def _fixed_point_cm_decoupled(CQ: float, add_const: float, L_val: float, use_params_log_approx: bool = False) -> float:
    """Solve CM >= (8 * cQ(CM) + 28) / L_val fixed point."""
    CM = 10000.0
    for _ in range(100):
        if use_params_log_approx:
            log_factor = 4.0 / 3.0 + (3.0 / 14.0) * math.log(CM + 3.0)
            cQ = add_const + CQ * (L_val * log_factor)
        else:
            cQ = add_const + CQ * (L_val + math.log((CM + 3.0) * L_val))
        CM = (8.0 * cQ + 28.0) / L_val
    return CM


def _root_crossing(power: float) -> float:
    """Solve x^4 = exp(power * x) largest positive root."""
    x = 200.0
    for _ in range(40):
        x -= (power * x - 4.0 * math.log(x)) / (power - 4.0 / x)
    return x


def probe_p5_b_part3_weyl_slack() -> dict:
    """Compute exact Target B reductions matching formal-math/lattices/proof/QL/P01/."""
    L_min = 4.0 + math.log(2.0)  # 4.693147...
    Cc, CQ_orig, Cm = 38, 4004, 3400
    CM_orig = 27_700_000
    B = 32 * Cc + 160  # 1376

    # Stage 0: Anthropic Params fixed point (approx & exact log)
    cm_coupled_exact = 5510880.0
    for _ in range(100):
        cm_coupled_exact = 1376.0 * (1.0 + CQ_orig) * (4.0 / 3.0 + (3.0 / 14.0) * math.log(cm_coupled_exact + 3.0))

    # Stage 1: Decoupling B * bigL <= log M and 8 * cQ + 28 <= log M (keeping CQ = 4004, L >= 4 + ln 2)
    cm_decoupled_Lmin = _fixed_point_cm_decoupled(CQ_orig, 0.0, L_min, use_params_log_approx=False)
    cm_decoupled_14_3 = _fixed_point_cm_decoupled(CQ_orig, 0.0, 14.0 / 3.0, use_params_log_approx=True)

    # Stage 2: Eliminating 166 redundant 2^5 <= Delta trades in Constants.lean (CTheta: 182 -> 2^891 Delta^8)
    add_891 = 22.0 * 891.0 * math.log(2.0)  # 13587.17...
    cm_tight_theta_Lmin = _fixed_point_cm_decoupled(22.0 * 8.0, add_891, L_min, use_params_log_approx=False)

    # Stage 3: Asymptotic in L (omitting 2^891 additive constant as delta^2 or ln(2N/eta) grows)
    cm_asymp_finite_L = _fixed_point_cm_decoupled(22.0 * 8.0, 0.0, L_min, use_params_log_approx=False)
    cm_floor_B_Cm = 3 * Cc + Cm + 1024  # 4538 (params_of_le large-m branch floor)
    cm_cQ_asymp_limit = 8 * (22 * 8)  # 1408 (L -> infinity limit of 8 * cQ / L)

    # root_le thresholds
    x_eighth = _root_crossing(1.0 / 8.0)
    x_fourth = _root_crossing(1.0 / 4.0)

    # Shape/Alpha.lean eStar = 4t + 8 -> 8t + 16 check
    alpha_checks = []
    for delta in [2, 3, 4, 6, 8]:
        t = (delta * delta) // 4
        e_lim = 8 * t + 16 - 1
        rhs_sq = (2 ** (delta * delta)) ** 2
        alpha_checks.append({
            "delta": delta,
            "t": t,
            "max_low_weight_1_plus_e": 1 + e_lim,
            "min_m_squared": rhs_sq,
            "safe": (1 + e_lim) <= rhs_sq,
        })

    # Claims/SharpFirst.lean ordersSteps_le & isWide_scalar
    orders_rows = []
    for c in range(1, 6):
        orig_coeff = c * c + 4 * c + 7
        tight_coeff = (c * c + 7 * c + 12) // 2
        orders_rows.append({
            "c": c,
            "orig_lg_coeff": orig_coeff,
            "tight_lg_coeff": tight_coeff,
            "ratio": round(orig_coeff / tight_coeff, 4),
        })
    scalar_var_ratio = 36.0 * 4.0 * math.pi  # 452.3893...
    scalar_std_ratio = math.sqrt(scalar_var_ratio)  # 21.2694...

    # Text/Abstract.lean:129 quasiSteps tightness across (a = log2 n, b)
    abstract_rows = []
    for (a, b) in [(8, 2), (16, 2), (32, 3), (64, 4)]:
        orig_exp = 24 * (a ** (4 * b + 1))
        tight_exp = (a + 1) * 4 * (a ** (2 * b)) + 16 * (a ** (4 * b))
        abstract_rows.append({
            "a_log2n": a,
            "b": b,
            "orig_C_coeff": orig_exp,
            "tight_C_coeff": tight_exp,
            "coeff_ratio": round(orig_exp / tight_exp, 3),
            "squared_C2_ratio": round((orig_exp / tight_exp) ** 2, 2),
        })

    return {
        "probe": "P5-B",
        "title": "Target B: Part 3 Lean Slack Analysis (CM, root_le, eStar, SharpFirst, Abstract)",
        "boot_constants": {
            "CM_published": CM_orig,
            "CM_coupled_fixed_point": math.ceil(cm_coupled_exact),
            "B_coupling_factor": B,
            "CM_decoupled_Lmin_ceil": math.ceil(cm_decoupled_Lmin),
            "CM_decoupled_ratio": round(CM_orig / math.ceil(cm_decoupled_Lmin), 2),
            "CM_decoupled_14_3_approx_ceil": math.ceil(cm_decoupled_14_3),
            "CM_tight_CTheta_Lmin_ceil": math.ceil(cm_tight_theta_Lmin),
            "CM_tight_CTheta_ratio": round(CM_orig / math.ceil(cm_tight_theta_Lmin), 2),
            "CM_asymp_finite_Lmin_cQ_only": math.ceil(cm_asymp_finite_L),
            "CM_params_Cm_floor": cm_floor_B_Cm,
            "CM_cQ_asymptotic_limit": cm_cQ_asymp_limit,
            "CM_cQ_asymptotic_ratio": round(CM_orig / cm_cQ_asymp_limit, 2),
        },
        "root_le": {
            "anthropic_threshold": 4096,
            "exact_M_eighth_root": round(x_eighth, 4),
            "ratio_eighth_exact": round(4096.0 / x_eighth, 2),
            "lean_certified_eighth": 168,
            "ratio_eighth_lean": round(4096.0 / 168.0, 2),
            "exact_M_fourth_root": round(x_fourth, 4),
            "ratio_fourth_exact": round(4096.0 / x_fourth, 2),
            "lean_certified_fourth": 68,
            "ratio_fourth_lean": round(4096.0 / 68.0, 2),
        },
        "shape_alpha_eStar": {
            "orig_eStar": "4t + 8",
            "tight_eStar": "8t + 16",
            "cutoff_lift": "m^{1/4} -> m^{1/2} (preserving m^{-e/8} decay)",
            "low_weight_checks": alpha_checks,
        },
        "sharpFirst_claims": {
            "ordersSteps_table": orders_rows,
            "scalar_variance_ratio_144pi": round(scalar_var_ratio, 4),
            "scalar_stddev_ratio": round(scalar_std_ratio, 4),
        },
        "abstract_quasisteps": abstract_rows,
    }


# ---------------------------------------------------------------------------
# P5-C: Live Verification of All 12 Standalone Lean 4 Certificates (Bead105-117)
# ---------------------------------------------------------------------------

def probe_p5_c_all_lean_certs() -> List[dict]:
    """Compile all 12 standalone Mathlib-free Lean v4.34.1 certificates and collect telemetry."""
    files = [
        "Bead105_Minkowski4.lean",
        "Bead106_Parallelogram.lean",
        "Bead107_Remark64.lean",
        "Bead109_LRR26_GapSVP.lean",
        "Bead110_Prop38_TightKappa.lean",
        "Bead111_AndreRank4.lean",
        "Bead112_Prop74_TightR.lean",
        "Bead113_P04_FullSharp.lean",
        "Bead114_Prob232_BlackBox.lean",
        "Bead115_AndreAllDimK1.lean",
        "Bead116_Delta5_Plucker.lean",
        "Bead117_Part3_WeylSlack.lean",
    ]
    rows = []
    for fname in files:
        path = LEAN_DIR / fname
        nonempty = [l for l in path.read_text().splitlines() if l.strip()]
        has_sorry = any("sorry" in l.split("--")[0] for l in nonempty if not l.strip().startswith("/-"))
        t0 = time.perf_counter()
        proc = subprocess.run(["/usr/bin/time", "-l", "lean", str(path)], capture_output=True, text=True, timeout=30)
        dt = time.perf_counter() - t0
        assert proc.returncode == 0 and not has_sorry, f"Lean failure on {fname}: {proc.stdout}\n{proc.stderr}"
        assert proc.stdout.strip() == "", f"Unexpected compiler warning/output on {fname}: {proc.stdout}"
        rss = None
        for ln in proc.stderr.splitlines():
            if "maximum resident set size" in ln:
                pts = ln.strip().split()
                if pts and pts[0].isdigit():
                    rss = round(int(pts[0]) / (1024.0 * 1024.0), 1)
        rows.append({
            "file": fname,
            "lines": len(nonempty),
            "exit": 0,
            "sorry": 0,
            "warnings": 0,
            "sec": round(dt, 3),
            "rss_mb": rss,
        })
    return rows


def main() -> None:
    rng = np.random.default_rng(20261203)
    t_start = time.perf_counter()

    res_a = probe_p5_a_delta5_and_bost23(rng)
    print(
        f"[P5-A] delta=5 k=2 Hodge err={res_a['delta5_k2_classification']['hodge_identity_max_err']}, "
        f"deg min_det={res_a['delta5_k2_classification']['degenerate_min_det_gw']}, "
        f"nondeg min ||Q||_op={res_a['delta5_k2_classification']['nondegenerate_min_Q_op_norm']}; "
        f"Bost2x3 gaps={res_a['bost_2x3_verification']['continuous_semistable_max_gap_by_k']}; "
        f"k3/k4 max|det M^(u)|={res_a['k3_k4_obstructions_on_Z5']['k3_cubic_max_sphere_det']}/"
        f"{res_a['k3_k4_obstructions_on_Z5']['k4_quartic_max_sphere_det']}",
        flush=True,
    )

    res_b = probe_p5_b_part3_weyl_slack()
    bc = res_b["boot_constants"]
    print(
        f"[P5-B] CM: {bc['CM_published']:,} -> {bc['CM_decoupled_Lmin_ceil']:,} ({bc['CM_decoupled_ratio']}x) "
        f"-> {bc['CM_tight_CTheta_Lmin_ceil']:,} ({bc['CM_tight_CTheta_ratio']}x) "
        f"-> asymp cQ {bc['CM_cQ_asymptotic_limit']:,} ({bc['CM_cQ_asymptotic_ratio']}x); "
        f"root_le: 4096 -> {res_b['root_le']['exact_M_eighth_root']} ({res_b['root_le']['ratio_eighth_exact']}x); "
        f"scalar var={res_b['sharpFirst_claims']['scalar_variance_ratio_144pi']}x",
        flush=True,
    )

    res_c = probe_p5_c_all_lean_certs()
    print(
        f"[P5-C] Verified {len(res_c)}/12 Lean v4.34.1 certificates (0 sorry, 0 warnings): "
        f"max_rss={max(r['rss_mb'] for r in res_c)} MB, total_sec={round(sum(r['sec'] for r in res_c), 2)}s",
        flush=True,
    )

    payload = {
        "elapsed_sec": round(time.perf_counter() - t_start, 2),
        "P5_A_delta5_and_bost23": res_a,
        "P5_B_part3_weyl_slack": res_b,
        "P5_C_lean_certificates": res_c,
    }
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.write_text(json.dumps(payload, indent=2))
    print(f"Saved Phase V frontiers -> {RESULTS_PATH} in {payload['elapsed_sec']}s", flush=True)


if __name__ == "__main__":
    main()
