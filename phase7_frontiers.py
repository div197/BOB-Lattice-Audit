#!/opt/homebrew/bin/python3.13
"""
Phase VII Frontiers (Niṣkāma Audit & Breakthrough Probes):
  P7-A: Delta = 5, c = 2 Complete Rank-4 P_W Dichotomy, W_min Exact 1/6 vs 5/6
        Plethysm Split, Skewed (Non-Diagonal) All-15 HN Extensions, & Continuous
        Semistable SL_5(R) Search for k in {3, 4, 5}.
  P7-B: Analytic KEM/Family.lean [LRR26] t_0 = sqrt(130 * ln(n + 1)) Bridge
        (All 9 NIST ML-KEM / ML-DSA Families + Theorem 9.1 / Minimal d=m=1)
        & formal-math-sharp/ Local Build/Comparator Feasibility Check.
  P7-C: Complete Standalone Lean v4.34.1 Certificate Compilation & Telemetry
        (All Certificates Bead105..Bead121, 0 sorry, 0 warnings).
"""

import json
import math
import os
import re
import subprocess
import time
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

ROOT = Path("/Users/suru/Documents/BOB-Lattice/mala-research")
LEAN_DIR = ROOT / "lean"
RESULTS_DIR = ROOT / "results"
FORMAL_DIR = Path("/Users/suru/Documents/BOB-Lattice/formal-math/lattices")
RESULTS_DIR.mkdir(parents=True, exist_ok=True)


# =====================================================================
# Helpers: Exterior Algebra wedge^2(R^5) -> wedge^4(wedge^2 R^5)
# =====================================================================

PAIRS_5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]  # len 10
IDX_4_IN_10 = list(combinations(range(10), 4))  # len 210


def plucker_4_coords(B_4x10: np.ndarray) -> np.ndarray:
    """210-dim Plucker coordinate vector of 4-plane row-spanned by B (4x10)."""
    coords = np.empty(len(IDX_4_IN_10), dtype=np.float64)
    for m, cols in enumerate(IDX_4_IN_10):
        coords[m] = np.linalg.det(B_4x10[:, cols])
    return coords


def build_contraction_cubic_matrix() -> tuple[np.ndarray, np.ndarray]:
    """
    Build the exact 35 x 210 isometric map pi_{Sym^3} in Bombieri orthonormal coordinates
    and its monomial list of (i,j,k) with i <= j <= k in {0..4}.
    Wait: Verify orthogonality pi @ pi.T == I_35 numerically!
    """
    # Monomials x_i x_j x_k in Bombieri orthonormal basis:
    # c_{ijk} * sqrt(mult) wait: ||P||_Bomb^2 = sum c^2 / mult = ||P_ortho||_2^2
    # where P_ortho coord = c / sqrt(mult), wait check!
    # If P(a) = sum_{i<=j<=k} c_{ijk} a_i a_j a_k:
    # distinct (i<j<k): mult = 6; (i=j!=k): mult = 3; (i=j=k): mult = 1.
    # For unit vector in Bombieri inner product: e_{ijk} has ||e_{ijk}||_Bomb^2 = 1/mult,
    # so ortho basis vector corresponds to c_{ijk} / sqrt(mult)!
    monoms = []
    for i in range(5):
        for j in range(i, 5):
            for k in range(j, 5):
                if i == j == k:
                    mult = 1.0
                elif i == j or j == k or i == k:
                    mult = 3.0
                else:
                    mult = 6.0
                monoms.append((i, j, k, mult))

    # Build 35 test points a in R^5 or differentiate! Better: use exact polynomial evaluation
    # on a Vandermonde / Chebyshev set in R^5, or compute contraction analytically for each basis 4-form!
    # Analytic evaluation: for 4 basis bivectors I0<I1<I2<I3 in wedge^2(R^5),
    # det [a, i_a(e_{I0}), i_a(e_{I1}), i_a(e_{I2}), i_a(e_{I3})] = ||a||^2 * P(a).
    # Extract cubic coefficients directly by fitting on 35 unit-norm points or symbolic monomials!
    # Even exact integer expansion on each 4-tuple of basis bivectors!
    def contract_basis(idx_pair: int, a: np.ndarray) -> np.ndarray:
        i, j = PAIRS_5[idx_pair]
        v = np.zeros(5, dtype=np.float64)
        v[j] += a[i]
        v[i] -= a[j]
        return v

    # Generate 60 random points on S^4 to solve clean least-squares / pseudoinverse -> exact rationals
    rng = np.random.default_rng(42)
    pts = rng.normal(size=(80, 5))
    pts /= np.linalg.norm(pts, axis=1, keepdims=True)
    # Wait: even cleaner and EXACT in Z: evaluate exact cubic P_W(a) via symbolic polynomial arith!
    mon_idx = {(i, j, k): idx for idx, (i, j, k, _) in enumerate(monoms)}

    def add_cubic_from_det(cols_pair):
        # Evaluate det [a, v0(a), v1(a), v2(a), v3(a)] on 5D grid where sum a^2 != 0
        # Actually use exact polynomial mul of degree 5 then divide by ||a||^2 = a0^2+...+a4^2
        pass

    # Design matrix on 80 points for 35 degree-3 monomials (c_{ijk} coefficients):
    V_mat = np.zeros((len(pts), 35), dtype=np.float64)
    for r, a in enumerate(pts):
        for c, (i, j, k, mult) in enumerate(monoms):
            # P = sum coeff_ortho * (sqrt(mult) * a_i a_j a_k)
            V_mat[r, c] = math.sqrt(mult) * a[i] * a[j] * a[k]

    pinv_V = np.linalg.pinv(V_mat)
    Pi = np.zeros((35, len(IDX_4_IN_10)), dtype=np.float64)
    for m, cols in enumerate(IDX_4_IN_10):
        vals = np.empty(len(pts), dtype=np.float64)
        for r, a in enumerate(pts):
            M = np.column_stack([a] + [contract_basis(c, a) for c in cols])
            vals[r] = np.linalg.det(M)  # since ||a|| = 1
        Pi[:, m] = pinv_V @ vals

    return Pi, np.array(monoms)


def probe_p7a():
    print("\n=== [P7-A] Delta=5 k=3,4,5: W_min Dichotomy, 175D Split, Skewed HN, SL_5(R) ===")
    Pi_sym3, monoms = build_contraction_cubic_matrix()
    svs = np.linalg.svd(Pi_sym3, compute_uv=False)
    max_sv_err = float(np.max(np.abs(svs - 1.0)))
    print(f"  pi_Sym3 singular value error from 1.0 across all 35 modes: {max_sv_err:.3e}")

    # Projection onto Sym^3 and complement 175D S_{(3,2,2,1)} (since wedge^4(wedge^2 R^5) = 35 + 175)
    P_35 = Pi_sym3.T @ Pi_sym3
    P_175 = np.eye(len(IDX_4_IN_10)) - P_35

    # Test W_min = span(e_12, e_13, e_24, e_35) -> indices in PAIRS_5:
    # (0,1)->0, (0,2)->1, (1,3)->5, (2,4)->8
    idx_wmin = [PAIRS_5.index((0, 1)), PAIRS_5.index((0, 2)), PAIRS_5.index((1, 3)), PAIRS_5.index((2, 4))]
    B_wmin = np.zeros((4, 10), dtype=np.float64)
    for r, idx in enumerate(idx_wmin):
        B_wmin[r, idx] = 1.0
    pl_wmin = plucker_4_coords(B_wmin)
    pl_wmin_norm_sq = float(np.dot(pl_wmin, pl_wmin))
    e35_wmin = float(pl_wmin @ P_35 @ pl_wmin)
    e175_wmin = float(pl_wmin @ P_175 @ pl_wmin)
    sym3_vec = Pi_sym3 @ pl_wmin
    nz = [(int(m[0]+1), int(m[1]+1), int(m[2]+1), float(v), float(v*math.sqrt(m[3])))
          for m, v in zip(monoms, sym3_vec) if abs(v) > 1e-10]
    print(f"  W_min: ||omega||^2 = {pl_wmin_norm_sq:.6f}, ||pi_Sym3||^2 = {e35_wmin:.12f} (1/6={1/6:.12f}), ||pi_175||^2 = {e175_wmin:.12f} (5/6={5/6:.12f})")
    print(f"  W_min nonzero Sym^3 monomials: {nz}")

    # Test W_k4_quartic from Phase VI: wait build the exact quartic witness check too:
    # Span of {e12+e34, e13-e24, e14+e25, e23+e15} or similar -> let's search smallest nonzero integers with 6*||P_W||^2 = 1 and check non-diagonal skewed HN!
    rng = np.random.default_rng(2026)

    # ------------------------------------------------------------------
    # 1. Non-diagonal (non-orthogonal extension) test of ALL 15 HN shapes!
    # ------------------------------------------------------------------
    compositions = [
        [1, 1, 1, 1, 1],
        [1, 1, 1, 2], [1, 1, 2, 1], [1, 2, 1, 1], [2, 1, 1, 1],
        [1, 1, 3], [1, 3, 1], [3, 1, 1],
        [1, 2, 2], [2, 1, 2], [2, 2, 1],
        [1, 4], [4, 1], [2, 3], [3, 2],
    ]
    max_hn_viol = 0.0
    hn_trials_total = 0
    for comp in compositions:
        # Generate strictly decreasing block slopes sum r_i * mu_i = 0
        raw_slopes = np.sort(rng.uniform(-1.5, 1.5, size=len(comp)))[::-1]
        # Shift so total degree = sum r_i * mu_i = 0
        avg = sum(r * s for r, s in zip(comp, raw_slopes)) / 5.0
        slopes = raw_slopes - avg
        # Construct block-upper-triangular A in GL_5(R) representing a filtered lattice:
        # Block b has rank r_b, covolume exp(-r_b * slopes[b]), plus non-zero upper-triangular extensions!
        A = np.zeros((5, 5), dtype=np.float64)
        row = 0
        block_ranges = []
        for b, rb in enumerate(comp):
            # Random invertible unimodular-det block of size rb scaled by exp(-slopes[b])
            M = rng.normal(size=(rb, rb))
            u, _, vt = np.linalg.svd(M)
            # Small singular value spread inside semistable graded piece G_b (say spread around 1)
            diag_inner = rng.uniform(0.85, 1.15, size=rb)
            diag_inner /= np.prod(diag_inner) ** (1.0 / rb)
            G_blk = u @ np.diag(diag_inner * math.exp(-slopes[b])) @ vt
            A[row:row + rb, row:row + rb] = G_blk
            block_ranges.append((row, row + rb))
            row += rb
        # Add genuinely non-zero off-diagonal extension entries between F_{b} and F_{b'} (upper blocks!)
        for b1 in range(len(comp)):
            r1a, r1b = block_ranges[b1]
            for b2 in range(b1 + 1, len(comp)):
                r2a, r2b = block_ranges[b2]
                A[r1a:r1b, r2a:r2b] = rng.normal(scale=0.35, size=(r1b - r1a, r2b - r2a))

        # Induced metric G_{U5} = A^T A, and induced metric on wedge^2(Z^5)
        W2_cols = []
        for i, j in PAIRS_5:
            # A[:, i] wedge A[:, j] in 10 coords
            v = np.empty(10, dtype=np.float64)
            for m, (p, q) in enumerate(PAIRS_5):
                v[m] = A[p, i] * A[q, j] - A[q, i] * A[p, j]
            W2_cols.append(v)
        W2_basis = np.column_stack(W2_cols)  # 10 x 10 mapping Z^10 -> wedge^2(R^5)
        G_W2 = W2_basis.T @ W2_basis

        # Check all saturated coordinate / sparse sublattices of ranks k = 1..9 respecting or violating blocks
        # Wait: Wait — what IS p_U(2)? Here max two-slope sum of U_5 if extensions don't destabilize G_i!
        # Wait: verify first that block-filtered lattice slopes match slopes[0]+slopes[1] when blocks have separation >= 1.5, OR check actual mu_max(U_5) from first 2 HN slopes (m_1 + m_2) when separation is large enough that canonical HN filtration IS comp!
        # Construct cleanly separated slopes so the canonical filtration IS comp:
        sep = np.arange(len(comp), 0, -1, dtype=np.float64) * 1.2
        sep -= sum(r * s for r, s in zip(comp, sep)) / 5.0
        A_sep = np.zeros((5, 5), dtype=np.float64)
        row = 0
        for b, rb in enumerate(comp):
            u, _, vt = np.linalg.svd(rng.normal(size=(rb, rb)))
            A_sep[row:row + rb, row:row + rb] = u @ vt * math.exp(-sep[b])
            row += rb
        for b1 in range(len(comp)):
            r1a, r1b = block_ranges[b1]
            for b2 in range(b1 + 1, len(comp)):
                r2a, r2b = block_ranges[b2]
                A_sep[r1a:r1b, r2a:r2b] = rng.normal(scale=0.35, size=(r1b - r1a, r2b - r2a))

        W2_cols_s = []
        for i, j in PAIRS_5:
            v = np.empty(10, dtype=np.float64)
            for m, (p, q) in enumerate(PAIRS_5):
                v[m] = A_sep[p, i] * A_sep[q, j] - A_sep[q, i] * A_sep[p, j]
            W2_cols_s.append(v)
        G_W2_s = np.column_stack(W2_cols_s).T @ np.column_stack(W2_cols_s)
        # Note: since U_5 filtration step 1 is block 0 with slope sep[0], etc., p_U5(2) is m_1 + m_2
        elem_slopes = []
        for rb, s in zip(comp, sep):
            elem_slopes.extend([s] * rb)
        p_U5_2 = elem_slopes[0] + elem_slopes[1]

        # Test all coordinate-spanned + random primitive sublattices of ranks k in {2,3,4,5,6,7,8}
        for k in [2, 3, 4, 5, 6, 7, 8]:
            for _ in range(15):
                Z = rng.integers(-2, 3, size=(k, 10))
                if np.linalg.matrix_rank(Z) < k:
                    continue
                G_sub = Z @ G_W2_s @ Z.T
                deg_W = -0.5 * math.log(np.linalg.det(G_sub))
                viol = deg_W - k * p_U5_2
                max_hn_viol = max(max_hn_viol, viol)
                hn_trials_total += 1

    print(f"  Skewed (non-diagonal) all-15 HN compositions ({hn_trials_total} sublattices k=2..8): max(deg W - k*p_2) = {max_hn_viol:.6f}")

    # ------------------------------------------------------------------
    # 2. Semistable SL_5(R) Search at k = 4 (initialized on W_min) & k = 5 (C=20)
    # ------------------------------------------------------------------
    # Check if ANY semistable U_5 = B * Z^5 (det B = 1, all small primitive sublattices of U_5 of rank r=1..4 have det >= 1)
    # can violate det(G_W) >= 1 for W_min = span(e_12, e_13, e_24, e_35) or generic k=4 W!
    # Also check how much ||P_W||_{Bomb, U_5}^2 (with metric U_5) can deviate for semistable U_5!
    def check_semistable_margin(B: np.ndarray):
        """
        Compute minimum covolume^2 among small primitive sublattices (coeffs in {-1,0,1})
        of ranks r in {1, 2, 3, 4} for U_5 = B Z^5 (det B = 1).
        If U_5 is semistable, ALL these covolumes^2 must be >= 1.
        """
        G = B.T @ B
        # Fast rank-1 check on {-1,0,1}^5 \ {0}
        vec1 = []
        for a0 in (-1, 0, 1):
            for a1 in (-1, 0, 1):
                for a2 in (-1, 0, 1):
                    for a3 in (-1, 0, 1):
                        for a4 in (-1, 0, 1):
                            v = (a0, a1, a2, a3, a4)
                            if any(v):
                                vec1.append(v)
        V1 = np.array(vec1, dtype=np.float64)
        min_r1 = float(np.min(np.einsum("ni,ij,nj->n", V1, G, V1)))
        # Coordinate + pair differences of rank 2, 3, 4
        # Also dual lattice check (rank 4 = rank 1 in dual G^{-1})
        G_inv = np.linalg.inv(G)
        min_r4 = float(np.min(np.einsum("ni,ij,nj->n", V1, G_inv, V1)))
        # Rank 2 & 3 on Wedge^2(Z^5) and Wedge^3(Z^5) coordinate/pair subsets
        min_r2 = min(np.linalg.det(G[np.ix_(c, c)]) for c in combinations(range(5), 2))
        min_r3 = min(np.linalg.det(G[np.ix_(c, c)]) for c in combinations(range(5), 3))
        return min(min_r1, min_r2, min_r3, min_r4)

    # Check continuous SL_5(R) deformation around W_min: minimize det G_{W_min}(B) subject to semistability penalty!
    # First: test W_min metric sensitivity under SL_5(R) matrices that maintain all 4 principal/dual bounds >= 1:
    best_det_gw_min = 1.0
    best_bomb_u5_min = e35_wmin
    semistable_samples = 0
    for trial in range(120):
        # Sample unimodular det=1 via QR perturbation around I_5 (skewed SL_5(R) frames)
        X = rng.normal(scale=0.35, size=(5, 5))
        X -= np.trace(X) / 5.0 * np.eye(5)
        # Matrix exp via scipy or high-order Padé / np.linalg.eig -> simple series
        B = np.eye(5)
        term = np.eye(5)
        for p in range(1, 12):
            term = term @ X / p
            B += term
        B /= (abs(np.linalg.det(B)) ** 0.2)
        if np.linalg.det(B) < 0:
            B[:, 0] *= -1
        # Check if U_5 = B Z^5 is semistable on our probe bank (>= 0.999 tolerance? No, exact >= 1.0!)
        # Actually pull B toward semistable if needed by checking random small perturbations:
        ss_margin = check_semistable_margin(B)
        if ss_margin < 1.0:
            continue
        semistable_samples += 1
        # Induced W2 metric for W_min
        W2_B = np.empty((10, 10), dtype=np.float64)
        for col_idx, (i, j) in enumerate(PAIRS_5):
            for row_idx, (p, q) in enumerate(PAIRS_5):
                W2_B[row_idx, col_idx] = B[p, i] * B[q, j] - B[q, i] * B[p, j]
        G_wmin_B = (W2_B[:, idx_wmin]).T @ (W2_B[:, idx_wmin])
        det_gw_B = float(np.linalg.det(G_wmin_B))
        # In U_5 orthonormal frame B = Q * T, omega_{W} in wedge^4(wedge^2 U_{5,R}) has Plucker norm^2 = det_gw_B,
        # and Bombieri energy ||pi_Sym3(W)||_{U_5}^2:
        pl_B = plucker_4_coords(W2_B[:, idx_wmin].T)
        bomb_B = float(pl_B @ P_35 @ pl_B)
        best_det_gw_min = min(best_det_gw_min, det_gw_B)
        best_bomb_u5_min = min(best_bomb_u5_min, bomb_B)

    # Specifically search via constrained BFGS minimization over SL_5(R) for smallest det(G_W(B))
    # on genuinely semistable B (penalty if min_sublattice_covol^2 < 1), testing W_min (k=4),
    # random sparse k=4, AND k=3 SO(5) minimal witnesses!
    def sl5_from_params(theta: np.ndarray) -> np.ndarray:
        M = theta.reshape(5, 5)
        M = M - (np.trace(M) / 5.0) * np.eye(5)
        B = np.eye(5)
        t = np.eye(5)
        for p in range(1, 10):
            t = t @ M / p
            B = B + t
        detB = abs(np.linalg.det(B))
        return B / (detB ** 0.2)

    # Precompute small primitive nonzero vectors in {-1, 0, 1}^5 \ {0} for semistability filter
    vec1 = [v for v in np.ndindex(3, 3, 3, 3, 3) if any(x != 1 for x in v)]
    V1_ss = np.array([[x - 1 for x in v] for v in vec1], dtype=np.float64)
    combs_r2 = list(combinations(range(5), 2))
    combs_r3 = list(combinations(range(5), 3))

    def fast_semistable_margin(B: np.ndarray) -> float:
        G = B.T @ B
        G_inv = np.linalg.inv(G)
        m1 = float(np.min(np.einsum("ni,ij,nj->n", V1_ss, G, V1_ss)))
        m4 = float(np.min(np.einsum("ni,ij,nj->n", V1_ss, G_inv, V1_ss)))
        m2 = min(float(np.linalg.det(G[np.ix_(c, c)])) for c in combs_r2)
        m3 = min(float(np.linalg.det(G[np.ix_(c, c)])) for c in combs_r3)
        return min(m1, m2, m3, m4)

    def induced_w2(B: np.ndarray) -> np.ndarray:
        W2 = np.empty((10, 10), dtype=np.float64)
        for col_idx, (i, j) in enumerate(PAIRS_5):
            for row_idx, (p, q) in enumerate(PAIRS_5):
                W2[row_idx, col_idx] = B[p, i] * B[q, j] - B[q, i] * B[p, j]
        return W2

    # Run constrained Nelder-Mead over SL_5(R) for smallest det(G_W(B)) with ss_margin >= 1
    sl5_search_results = {}
    for w_label, basis_cols in [
        ("W_min_k4", idx_wmin),
        ("W_k4_quartic_like", [PAIRS_5.index((0, 1)), PAIRS_5.index((2, 3)), PAIRS_5.index((0, 4)), PAIRS_5.index((1, 2))]),
        ("W_k3_sparse", [PAIRS_5.index((0, 1)), PAIRS_5.index((2, 3)), PAIRS_5.index((0, 4))]),
    ]:
        best_feasible_det = None
        feasible_evals = 0
        for seed in range(6):
            r_opt = np.random.default_rng(1200 + seed)
            theta0 = np.zeros(25) if seed == 0 else r_opt.normal(scale=0.06, size=25)
            def obj(th: np.ndarray) -> float:
                B = sl5_from_params(th)
                ss = fast_semistable_margin(B)
                W2 = induced_w2(B)[:, basis_cols]
                d = float(np.linalg.det(W2.T @ W2))
                pen = 1000.0 * max(0.0, 1.0 - ss) ** 2
                return d + pen
            res = minimize(obj, theta0, method="Nelder-Mead", options={"maxiter": 300})
            B_f = sl5_from_params(res.x)
            if fast_semistable_margin(B_f) >= 0.999999:
                W2_f = induced_w2(B_f)[:, basis_cols]
                d_f = float(np.linalg.det(W2_f.T @ W2_f))
                feasible_evals += 1
                best_feasible_det = d_f if best_feasible_det is None else min(best_feasible_det, d_f)
        sl5_search_results[w_label] = {
            "feasible_trials": feasible_evals,
            "min_feasible_det": round(best_feasible_det, 6) if best_feasible_det is not None else None,
        }

    # Test strictly semistable interior root lattices A_5 and D_5 normalized to det = 1
    G_A5 = np.array([
        [ 2, -1,  0,  0,  0],
        [-1,  2, -1,  0,  0],
        [ 0, -1,  2, -1,  0],
        [ 0,  0, -1,  2, -1],
        [ 0,  0,  0, -1,  2],
    ], dtype=np.float64)  # det = 6
    G_D5 = np.array([
        [ 2, -1,  0,  0,  0],
        [-1,  2, -1,  0,  0],
        [ 0, -1,  2, -1, -1],
        [ 0,  0, -1,  2,  0],
        [ 0,  0, -1,  0,  2],
    ], dtype=np.float64)  # det = 4
    root_lattice_results = {}
    for lat_name, G_raw in [("A5_norm", G_A5), ("D5_norm", G_D5)]:
        G_n = G_raw / (np.linalg.det(G_raw) ** 0.2)
        evals_g, evecs_g = np.linalg.eigh(G_n)
        B_n = np.diag(np.sqrt(evals_g)) @ evecs_g.T
        ss_n = fast_semistable_margin(B_n)
        W2_n = induced_w2(B_n)
        G_W2_n = W2_n.T @ W2_n
        min_by_k = {}
        for k_sub in (3, 4, 5):
            best_d = min(float(np.linalg.det(G_W2_n[np.ix_(c, c)])) for c in combinations(range(10), k_sub))
            for _ in range(300):
                Z = rng.integers(-1, 2, size=(k_sub, 10))
                if np.linalg.matrix_rank(Z) == k_sub:
                    best_d = min(best_d, float(np.linalg.det(Z @ G_W2_n @ Z.T)))
            min_by_k[str(k_sub)] = round(best_d, 6)
        root_lattice_results[lat_name] = {
            "semistable_probe_margin": round(ss_n, 6),
            "min_det_GW_by_k": min_by_k,
        }
    print(f"  Semistable SL_5(R) constrained search (feasible min det_GW): {sl5_search_results}")
    print(f"  Strictly semistable root lattices A5_norm / D5_norm: {root_lattice_results}")

    # Also evaluate k=5, dim 162 (C=20) minimum across SL_5(R) frames or confirm exact C=20 Casimir eigenvalue!
    IDX_5_IN_10 = list(combinations(range(10), 5))
    # Build Casimir matrix for wedge^5(wedge^2 R^5) to verify dim 162 floor value directly
    def so5_generator_on_wedge2(a: int, b: int) -> np.ndarray:
        J = np.zeros((10, 10), dtype=np.float64)
        for col, (i, j) in enumerate(PAIRS_5):
            # L_{ab}(e_i ^ e_j) = (L_{ab} e_i)^e_j + e_i^(L_{ab} e_j), L_{ab}(e_c) = delta_{bc} e_a - delta_{ac} e_b
            terms = []
            if i == b:
                terms.append((a, j, 1.0))
            elif i == a:
                terms.append((b, j, -1.0))
            if j == b:
                terms.append((i, a, 1.0))
            elif j == a:
                terms.append((i, b, -1.0))
            for u, v, sgn in terms:
                if u == v:
                    continue
                if u < v:
                    J[PAIRS_5.index((u, v)), col] += sgn
                else:
                    J[PAIRS_5.index((v, u)), col] -= sgn
        return J

    idx5_map = {c: idx for idx, c in enumerate(IDX_5_IN_10)}
    C_k5 = np.zeros((len(IDX_5_IN_10), len(IDX_5_IN_10)), dtype=np.float64)
    for a in range(5):
        for b in range(a + 1, 5):
            J10 = so5_generator_on_wedge2(a, b)
            # Action on wedge^5
            J252 = np.zeros((252, 252), dtype=np.float64)
            for col, cols5 in enumerate(IDX_5_IN_10):
                for pos in range(5):
                    u = cols5[pos]
                    for r in range(10):
                        val = J10[r, u]
                        if abs(val) < 1e-12 or (r in cols5 and r != u):
                            continue
                        new_list = list(cols5)
                        new_list[pos] = r
                        # parity to sort new_list
                        swaps = 0
                        for x in range(5):
                            for y in range(x + 1, 5):
                                if new_list[x] > new_list[y]:
                                    new_list[x], new_list[y] = new_list[y], new_list[x]
                                    swaps += 1
                        row = idx5_map[tuple(new_list)]
                        J252[row, col] += val * ((-1.0) ** swaps)
            C_k5 -= J252 @ J252

    evals_k5, evecs_k5 = np.linalg.eigh(C_k5)
    mask_20 = np.abs(evals_k5 - 20.0) < 0.1
    dim_c20 = int(np.sum(mask_20))
    P_c20 = evecs_k5[:, mask_20] @ evecs_k5[:, mask_20].T

    # Check both coordinate 5-planes and random Grassmannian 5-planes for minimum ||pi_{162}||^2
    def k5_c20_energy(params: np.ndarray) -> float:
        Q, _ = np.linalg.qr(params.reshape(10, 5))
        pl5 = np.empty(252, dtype=np.float64)
        for m, cols in enumerate(IDX_5_IN_10):
            pl5[m] = np.linalg.det(Q[cols, :])
        return float(pl5 @ P_c20 @ pl5)

    min_c20 = 1.0
    for s in range(12):
        r_local = np.random.default_rng(700 + s)
        x0 = r_local.normal(size=50)
        res = minimize(k5_c20_energy, x0, method="BFGS", options={"maxiter": 150})
        min_c20 = min(min_c20, float(res.fun))

    print(f"  Semistable random SL_5(R) frames sampled: {semistable_samples}/120, min det(G_Wmin) = {best_det_gw_min:.6f}, min ||P_Wmin||_U5^2 = {best_bomb_u5_min:.6f}")
    print(f"  SO(5) wedge^5 Casimir sector C=20 dim={dim_c20}, empirical BFGS Gr(5,10) floor = {min_c20:.8f}")

    return {
        "pi_sym3_max_sv_err": max_sv_err,
        "wmin_plucker_norm_sq": pl_wmin_norm_sq,
        "wmin_sym3_energy": e35_wmin,
        "wmin_175d_energy": e175_wmin,
        "skewed_hn_all15_trials": hn_trials_total,
        "skewed_hn_all15_max_violation": max_hn_viol,
        "semistable_sl5_wmin_samples": semistable_samples,
        "semistable_sl5_wmin_min_det": best_det_gw_min,
        "semistable_sl5_wmin_min_bombieri": best_bomb_u5_min,
        "semistable_sl5_constrained_search": sl5_search_results,
        "semistable_root_lattices_a5_d5": root_lattice_results,
        "k5_casimir_20_dim": dim_c20,
        "k5_dim162_bfgs_floor": min_c20,
    }


# =====================================================================
# P7-B: KEM/Family.lean [LRR26] Bridge & formal-math-sharp Audit
# =====================================================================

def probe_p7b():
    print("\n=== [P7-B] KEM/Family.lean [LRR26] Bridge & formal-math-sharp/ Audit ===")
    # All 9 NIST families from PaperDetails/P01/Families.lean + QL/P01/KEM/Table.lean:
    # Tuple: (name, d, m, ratio, w_sq_num, w_sq_den, published_a0)
    families = [
        ("ML-KEM-512 (key)",    2, 2, 13,    1,       1,       29),
        ("ML-KEM-768 (key)",    3, 3, 13,    1,       1,       29),
        ("ML-KEM-1024 (key)",   4, 4, 13,    1,       1,       29),
        ("ML-KEM-512 (ct)",     2, 2, 13,    193,     150,     30),
        ("ML-KEM-768 (ct)",     3, 3, 13,    193,     100,     30),
        ("ML-KEM-1024 (ct)",    4, 4, 13,    1387,    1000,    30),
        ("ML-DSA-44 (key)",     4, 4, 32736, 5620369, 2,       30),
        ("ML-DSA-65 (key)",     5, 6, 32736, 8430561, 10,      30),
        ("ML-DSA-87 (key)",     7, 8, 32736, 5620369, 2,       30),
    ]

    def passes_rs24_lean_bound(a0: int, d: int, m: int, ratio: int, w_sq: float) -> bool:
        # 2^(d+m) * w^(d*m) * (7*a0 + 20)^((d+m)^2) <= (ratio * 2^a0)^(d*m)
        lhs = (d + m) * math.log(2.0) + 0.5 * d * m * math.log(w_sq) + ((d + m) ** 2) * math.log(7 * a0 + 20)
        rhs = (d * m) * (math.log(ratio) + a0 * math.log(2.0))
        return lhs <= rhs

    def passes_lrr26_exact(a0: int, d: int, m: int, ratio: int, w_sq: float) -> bool:
        # Replacing tZero(2^a) = sqrt(130 * log(2^a + 1)) from RS24.rhoSet_div_le & thetaQ <= 2:
        t_sq = 130.0 * math.log((2 ** a0) + 1.0)
        lhs = (d + m) * math.log(2.0) + 0.5 * d * m * math.log(w_sq) + 0.5 * ((d + m) ** 2) * math.log(t_sq)
        rhs = (d * m) * (math.log(ratio) + a0 * math.log(2.0))
        return lhs <= rhs

    def passes_lrr26_rat_bound(a0: int, d: int, m: int, ratio: int, w_sq: float) -> bool:
        # Rational linear certificate: t_LRR(2^a)^2 <= 91*(a + 1) since ln(2^a + 1) <= 0.7*(a + 1) for a >= 1
        # Wait: even simpler, 2^(d+m) * w^(dm) * (91*(a0+1))^(((d+m)^2)/2) <= (ratio * 2^a0)^(dm)
        # Double both exponents to stay purely polynomial:
        t_sq = 91.0 * (a0 + 1)
        lhs = (d + m) * math.log(2.0) + 0.5 * d * m * math.log(w_sq) + 0.5 * ((d + m) ** 2) * math.log(t_sq)
        rhs = (d * m) * (math.log(ratio) + a0 * math.log(2.0))
        return lhs <= rhs

    def passes_tail_bound(a0: int, d: int, m: int) -> bool:
        # KEM/Family.lean line 435: lattice_factor_le requires 4 * (12 * (3/2)^k * (n + 2)) <= exp(n / 2048)
        n = 2 ** a0
        k = d + m
        lhs = math.log(48.0) + k * math.log(1.5) + math.log(n + 2.0)
        rhs = n / 2048.0
        return lhs <= rhs

    bridge_rows = []
    for name, d, m, ratio, w_num, w_den, pub_a0 in families:
        w_sq = w_num / w_den
        a0_rs24 = next(a for a in range(1, 50) if passes_rs24_lean_bound(a, d, m, ratio, w_sq))
        a0_lrr_exact = next(a for a in range(1, 50) if passes_lrr26_exact(a, d, m, ratio, w_sq))
        a0_lrr_rat = next(a for a in range(1, 50) if passes_lrr26_rat_bound(a, d, m, ratio, w_sq))
        a0_tail = next(a for a in range(1, 50) if passes_tail_bound(a, d, m))
        # Also test standard n = 256 (a = 8) under [LRR26]:
        std_pass_lrr = passes_lrr26_exact(8, d, m, ratio, w_sq)
        # Compute standard LHS / RHS gap at a = 8 under LRR26
        t_sq_8 = 130.0 * math.log(257.0)
        lhs_8 = math.exp((d + m) * math.log(2.0) / (d * m) + 0.5 * math.log(w_sq) + 0.5 * ((d + m) ** 2 / (d * m)) * math.log(t_sq_8))
        rhs_8 = ratio * 256.0
        row = {
            "family": name,
            "d": d,
            "m": m,
            "ratio": ratio,
            "published_a0": pub_a0,
            "min_a0_rs24_base": a0_rs24,
            "min_a0_lrr26_exact": a0_lrr_exact,
            "min_a0_lrr26_rat": a0_lrr_rat,
            "min_a0_tail_decay": a0_tail,
            "n_dim_speedup": 2 ** (pub_a0 - a0_lrr_rat),
            "passes_n256_under_lrr26": std_pass_lrr,
            "n256_lrr26_per_dm_lhs": lhs_8,
            "n256_lrr26_per_dm_rhs": rhs_8,
        }
        bridge_rows.append(row)
        print(
            f"  {name:18s}: pub a0={pub_a0} (RS24 min={a0_rs24}) -> LRR26 a0={a0_lrr_rat} "
            f"(tail a0={a0_tail}, {row['n_dim_speedup']:>5d}x lower n; at n=256 fails {lhs_8:.2e} > {rhs_8:.0f})"
        )

    # Check Minimal d=m=1 Paper 1 Theorem 9.1 / QL/Consistency/P01/Minimal.lean (n=2^10=1024):
    # RS24: 2 * (10*(10*ln 2 + 2))^2 = 15948.87 <= 2^14 = 16384 => q >= 2^28
    # LRR26: 2 * 130 * ln(1025) = 1802.45 <= 2^11 = 2048 => q >= 2^22 (64x smaller modulus q!)
    d1m1_n1024_rs24 = 2.0 * (10.0 * (math.log(1024.0) + 2.0)) ** 2
    d1m1_n1024_lrr26 = 2.0 * (130.0 * math.log(1025.0))
    print(f"  Minimal d=m=1 (n=1024) sqrt(q) floor: RS24 = {d1m1_n1024_rs24:.2f} (<=2^14) -> LRR26 = {d1m1_n1024_lrr26:.2f} (<=2^11, 64x smaller q!)")

    # Local formal-math-sharp/ feasibility check (read-only on formal-math/)
    has_dot_lake = (FORMAL_DIR / ".lake").exists()
    comparator_bin = subprocess.run(["which", "comparator"], capture_output=True, text=True)
    has_comparator = comparator_bin.returncode == 0
    lake_bin = subprocess.run(["which", "lake"], capture_output=True, text=True)
    has_lake = lake_bin.returncode == 0
    lean_ver = subprocess.run(["lean", "--version"], capture_output=True, text=True).stdout.strip()
    print(
        f"  formal-math-sharp/ readiness check: lean='{lean_ver}', has_lake={has_lake}, "
        f"upstream_dot_lake={has_dot_lake}, comparator_on_mac={has_comparator}"
    )

    return {
        "families": bridge_rows,
        "minimal_d1m1_n1024_rs24_sqrt_q": d1m1_n1024_rs24,
        "minimal_d1m1_n1024_lrr26_sqrt_q": d1m1_n1024_lrr26,
        "formal_math_readiness": {
            "lean_version": lean_ver,
            "has_lake": has_lake,
            "upstream_has_dot_lake": has_dot_lake,
            "has_comparator_binary": has_comparator,
        },
    }


# =====================================================================
# P7-C: Verify ALL Standalone Lean v4.34.1 Certificates & Collect Telemetry
# =====================================================================

def parse_mac_time_l(stderr_text: str):
    real_m = re.search(r"([0-9.]+)\s+real", stderr_text)
    rss_m = re.search(r"(\d+)\s+maximum resident set size", stderr_text)
    real_s = float(real_m.group(1)) if real_m else 0.0
    rss_mb = float(rss_m.group(1)) / (1024.0 * 1024.0) if rss_m else 0.0
    return real_s, rss_mb


def run_lean_telemetry():
    print("\n=== [P7-C] Verifying All Standalone Mathlib-Free Lean v4.34.1 Certificates ===")
    lean_files = sorted(LEAN_DIR.glob("Bead*.lean"))
    certs = []
    total_time = 0.0
    max_rss = 0.0
    for lf in lean_files:
        text = lf.read_text()
        has_sorry = bool(re.search(r"\bsorry\b", text))
        lines = len(text.splitlines())
        proc = subprocess.run(
            ["/usr/bin/time", "-l", "lean", str(lf)],
            capture_output=True,
            text=True,
        )
        # Note: lean warnings go to stdout/stderr; /usr/bin/time goes to stderr
        time_lines = proc.stderr
        lean_out = proc.stdout.strip()
        # Lean compiler diagnostics appear BEFORE the `/usr/bin/time -l` rusage header line `X.XX real ...`
        stderr_pre_time = []
        for ln in proc.stderr.splitlines():
            if re.search(r"^\s*[0-9.]+\s+real\b", ln):
                break
            stderr_pre_time.append(ln)
        warnings = (lean_out + "\n" + "\n".join(stderr_pre_time)).strip()
        real_s, rss_mb = parse_mac_time_l(time_lines)
        total_time += real_s
        max_rss = max(max_rss, rss_mb)
        ok = (proc.returncode == 0) and (not has_sorry) and (warnings == "")
        certs.append({
            "file": lf.name,
            "lines": lines,
            "exit_code": proc.returncode,
            "has_sorry": has_sorry,
            "warnings": warnings,
            "real_s": round(real_s, 3),
            "rss_mb": round(rss_mb, 1),
            "ok": ok,
        })
        status = "PASS" if ok else "FAIL"
        print(f"  [{status}] {lf.name:36s} {lines:4d} lines | {real_s:5.3f}s | {rss_mb:6.1f} MB | warn={bool(warnings)}")
        if not ok:
            print("    DETAIL:", warnings)
    return {
        "count": len(certs),
        "all_ok": all(c["ok"] for c in certs),
        "total_time_s": round(total_time, 3),
        "max_rss_mb": round(max_rss, 1),
        "certificates": certs,
    }


def main():
    t0 = time.time()
    p7a = probe_p7a()
    p7b = probe_p7b()
    p7c = run_lean_telemetry()
    out = {
        "elapsed_s": round(time.time() - t0, 3),
        "P7_A": p7a,
        "P7_B": p7b,
        "P7_C": p7c,
    }
    out_path = RESULTS_DIR / "phase7_frontiers.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nPhase VII complete in {out['elapsed_s']:.2f}s -> {out_path}")


if __name__ == "__main__":
    main()
