"""Phase II High-Leverage Probes (Moves 1, 2, and 3).

Pushes directly along the three research frontiers identified by the 108-bead audit:
  - P2-A (Move 2A): Push Andre's exterior-power question mu_max(wedge^c U) <= p_U(c)
    onto extremal lattices (E8, K12, BW16, Leech Lambda_24), primitive Leech/K12/BW16
    slices (ranks 6..10), skewed O_2 = Z[sqrt(2)] modules, and Nelder-Mead adversaries.
  - P2-B (Move 2B): Push Bost's tensor multiplicativity nd_min(U (x) U') = nd_min(U) nd_min(U')
    onto extremal/root pairs up to rank 36 (D4^2, D5^2, E6^2, E6xE6*, K12xA2/A3, BW16xA2,
    Leech-slice pairs, skewed O_2-modules, and adversarial rank-3/4 searches) with BKZ-16..20.
  - P2-C (Move 3): Derive & verify Subgaussian-Poisson Chernoff tail bound + decoupled Klein
    width s = a*sqrt(R) for Paper 1 Prop 3.8, then solve exact self-consistent fixed points
    for both Part 1 (2^840 baseline) and Part 5 Thm 37.13 (2^551 baseline, matching SharpFirst.lean).
  - P2-D (Move 1B): Verify [LRR26] sqrt(ln r) substitution curves & crossover certificates
    matching Lean 4 proof Bead109_LRR26_GapSVP.lean + Bead110_Prop38_TightKappa.lean.
  - P2-E (Move 3 Addendum): Audit classical BKZ-beta preprocessing cost (Chen 2013 GSA
    delta_beta & BDGL16 2^{0.292*beta} sieve) for R = 2m and full Pareto frontier,
    cleanly separating pure proof tightening (R=145m^2), zero-BKZ Prop 7.4 (R=m^2),
    and BKZ-assisted R=2m.
"""

from __future__ import annotations

import json
import math
import subprocess
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np
from scipy.optimize import minimize

from mala.ch4_slopes_filtrations import (
    _unimodular_row_hnf_any,
    exterior_power_gram,
    stuhler_grayson_exact_z,
)
from mala.ch6_ideals_isometries import _construct_bw16
from mala.common import (
    bkz_reduce_gram,
    enumerate_short_vectors_gram,
    gso_from_gram,
    kleins_sample_gram_batch,
    lll_reduce_gram,
    root_lattice_gram,
    sample_discrete_gaussian_exact_gram,
)


ROOT_DIR = Path(__file__).resolve().parent
RESULTS_PATH = ROOT_DIR / "results" / "phase2_probes.json"
LEAN_DIR = ROOT_DIR / "lean"


# ---------------------------------------------------------------------------
# Extremal Lattice Constructors (Verified Exact Invariants)
# ---------------------------------------------------------------------------

def build_leech_gram() -> np.ndarray:
    """Construct the exact 24D Leech lattice Lambda_24 via [24,12,8] Golay code (det=1, even, min^2=4)."""
    qres_11 = {pow(x, 2, 11) for x in range(1, 11)}
    B12 = np.zeros((12, 12), dtype=int)
    B12[0, 1:] = 1
    B12[1:, 0] = 1
    for i in range(11):
        for j in range(11):
            if (i - j) % 11 not in qres_11:
                B12[i + 1, j + 1] = 1
    G_golay = np.hstack([np.eye(12, dtype=int), B12])
    rows = [2 * G_golay[i] for i in range(12)]
    for i in range(1, 24):
        v = np.zeros(24, dtype=int)
        v[0] = 4
        v[i] = 4
        rows.append(v)
    v_glue = np.ones(24, dtype=int)
    v_glue[0] = -3
    rows.append(v_glue)
    R_hnf, _, _, rk = _unimodular_row_hnf_any(np.array(rows, dtype=object))
    assert rk == 24
    B_leech = np.array([[int(R_hnf[i, j]) for j in range(24)] for i in range(24)], dtype=object)
    G_num = B_leech @ B_leech.T
    G_leech = G_num // 8
    assert np.array_equal(G_num, 8 * G_leech)
    G_red, _ = bkz_reduce_gram(np.asarray(G_leech, dtype=np.float64), block_size=24)
    G_int = np.rint(np.asarray(G_red, dtype=np.float64)).astype(np.int64)
    assert abs(float(np.linalg.det(G_int.astype(np.float64))) - 1.0) < 1e-6
    assert np.all(np.diag(G_int) == 4)
    return G_int.astype(np.float64)


def build_k12_gram() -> np.ndarray:
    """Construct the exact 12D Coxeter-Todd lattice K12 via [6,3,4] F_4 hexacode (det=729, even, min^2=4)."""
    def f4_mul(a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        return [1, 2, 3][((a - 1) + (b - 1)) % 3]

    G_hex = [[1, 0, 0, 1, 2, 2], [0, 1, 0, 2, 1, 2], [0, 0, 1, 2, 2, 1]]
    G_E2 = np.array([[2, -1], [-1, 2]], dtype=object)
    G_amb2 = np.kron(np.eye(6, dtype=object), G_E2)
    f4_to_e = {0: (0, 0), 1: (1, 0), 2: (0, 1), 3: (1, 1)}
    rows = []
    for i in range(12):
        r = np.zeros(12, dtype=object)
        r[i] = 2
        rows.append(r)
    for row in G_hex:
        for scale in [1, 2]:
            r = np.zeros(12, dtype=object)
            for j in range(6):
                r[2 * j], r[2 * j + 1] = f4_to_e[f4_mul(scale, row[j])]
            rows.append(r)
    R_hnf, _, _, rk = _unimodular_row_hnf_any(np.array(rows, dtype=object))
    assert rk == 12
    B_k12 = np.array([[int(R_hnf[i, j]) for j in range(12)] for i in range(12)], dtype=object)
    G_2 = B_k12 @ G_amb2 @ B_k12.T
    G_k12 = G_2 // 2
    assert np.array_equal(G_2, 2 * G_k12)
    G_red, _ = bkz_reduce_gram(np.asarray(G_k12, dtype=np.float64), block_size=12)
    G_int = np.rint(np.asarray(G_red, dtype=np.float64)).astype(np.int64)
    assert abs(float(np.linalg.det(G_int.astype(np.float64))) - 729.0) < 1e-4
    return G_int.astype(np.float64)


def build_bw16_gram() -> np.ndarray:
    """Return unit-scale BW16 Gram matrix (norm^2 min = 4, det = 256, integer-valued)."""
    _, _, G_X, _ = _construct_bw16()
    return G_X.astype(np.float64)


def sample_primitive_slice_gram(G_parent: np.ndarray, rk: int, rng: np.random.Generator, skew_power: float = 0.0) -> np.ndarray:
    """Extract a primitive rank-`rk` slice M <= parent lattice (optionally mixing short & medium vectors)."""
    n = G_parent.shape[0]
    C = np.zeros((rk, n), dtype=object)
    # Use small integer linear combinations of parent reduced basis to induce both tight and skewed slices
    for i in range(rk):
        row = np.zeros(n, dtype=int)
        picks = rng.choice(n, size=min(3, n), replace=False)
        for p in picks:
            coeff = int(rng.integers(1, 3 + int(skew_power * i)))
            row[p] = coeff * (1 if rng.random() < 0.5 else -1)
        C[i, :] = row
    H, _, _, r_got = _unimodular_row_hnf_any(C)
    if r_got != rk:
        C = np.eye(rk, n, dtype=object)
    else:
        C = H[:rk, :]
    Cf = np.asarray(C, dtype=np.float64)
    G_sl = Cf @ G_parent @ Cf.T
    G_red, _ = bkz_reduce_gram(G_sl, block_size=min(rk, 12))
    return np.asarray(G_red, dtype=np.float64)


def build_skewed_o2_module(rank_o2: int, rng: np.random.Generator, skew_t: float = 1.6, offdiag: float = 0.35) -> np.ndarray:
    """Build Z-Gram of a rank-`rank_o2` O_2 = Z[sqrt(2)] module with twisted real places (t, 1/t) and coupling."""
    # O_2 real embeddings: v_1(a + b sqrt(2)) = a + b sqrt(2), v_2 = a - b sqrt(2)
    s2 = math.sqrt(2.0)
    E_o2 = np.array([[1.0, s2], [1.0, -s2]], dtype=np.float64)  # rows correspond to basis {1, sqrt(2)} -> cols to v1, v2
    # Place metric diag(t^2, 1/t^2) preserves trace volume (det=1 per factor) while twisting real places!
    place_w = np.diag([skew_t, 1.0 / skew_t])
    # Hermitian O_2 matrix A_herm in GL_{rank_o2}(R) built from lower triangular factor over O_2 (or embedded):
    dim = 2 * rank_o2
    Phi = np.zeros((dim, dim), dtype=np.float64)
    for r in range(rank_o2):
        # Diagonal embedding block
        Phi[2 * r : 2 * r + 2, 2 * r : 2 * r + 2] = E_o2 @ place_w
        for c in range(r):
            # Add O_2 off-diagonal skew (a + b sqrt(2)) multiplying E_o2:
            a = offdiag * rng.normal()
            b = offdiag * rng.normal()
            M_el = np.array([[a, 2.0 * b], [b, a]], dtype=np.float64)  # action of (a + b sqrt(2)) on {1, sqrt(2)}!
            Phi[2 * r : 2 * r + 2, 2 * c : 2 * c + 2] = M_el @ (E_o2 @ place_w)
    G = Phi @ Phi.T
    G_red, _ = bkz_reduce_gram(G, block_size=min(dim, 12))
    return np.asarray(G_red, dtype=np.float64)


def _bkz_prefix_ndmin(G: np.ndarray, block_size: int = 16) -> Tuple[float, int, float]:
    """Return (best_nd_prefix, best_k, lambda_1_bkz) via BKZ-`block_size`."""
    r = G.shape[0]
    G_red, _ = bkz_reduce_gram(np.asarray(G, dtype=np.float64), block_size=min(r, block_size))
    _, r_sq = gso_from_gram(G_red)
    lam1 = math.sqrt(max(float(r_sq[0]), 1e-300))
    # Also refine rank-1 minimum via short vector check when dim <= 36
    if r <= 36:
        sols = enumerate_short_vectors_gram(
            np.asarray(G_red, dtype=np.float64),
            max_sq_norm=float(r_sq[0]) * 1.0001,
            include_zero=False,
            max_solutions=20,
            already_reduced=True,
        )
        if sols:
            lam1 = min(lam1, math.sqrt(max(sols[0][0], 1e-300)))
    best_nd = lam1
    best_k = 1
    log_prod = 0.0
    for k in range(1, r + 1):
        log_prod += 0.5 * math.log(max(float(r_sq[k - 1]), 1e-300))
        nd_k = math.exp(log_prod / k)
        if nd_k < best_nd:
            best_nd = nd_k
            best_k = k
    return best_nd, best_k, lam1


# ---------------------------------------------------------------------------
# Probe P2-A (Move 2A): High-Rank Andre's Exterior-Power Question
# ---------------------------------------------------------------------------

def probe_p2_a_andre_extremal(rng: np.random.Generator) -> dict:
    """Push Andre's inequality mu_max(wedge^c U) <= p_U(c) onto extremal slices & skewed O_2 modules."""
    G_leech = build_leech_gram()
    G_k12 = build_k12_gram()
    G_bw16 = build_bw16_gram()
    G_e8 = root_lattice_gram("E", 8).astype(np.float64)

    records = []
    max_excess_exact = -1e9
    max_excess_semistable = -1e9
    violations = 0

    # 1. Exact Stuhler-Grayson test on rank-6 Leech, K12, BW16 slices & skewed O_2 modules (ranks 4, 6):
    # Check BOTH mu_max from rank-1 short vectors AND full prefix nd_min(wedge^c U) via BKZ-16!
    exact_cases = []
    for i in range(6):
        exact_cases.append((f"Leech_slice6_{i}", sample_primitive_slice_gram(G_leech, 6, rng, skew_power=0.8 * i), [2, 3]))
    for i in range(4):
        exact_cases.append((f"K12_slice6_{i}", sample_primitive_slice_gram(G_k12, 6, rng, skew_power=0.7 * i), [2, 3]))
        exact_cases.append((f"BW16_slice6_{i}", sample_primitive_slice_gram(G_bw16, 6, rng, skew_power=0.7 * i), [2, 3]))
    for t in [1.0, 1.5, 2.5, 4.0]:
        exact_cases.append((f"O2_rk2_t{t}", build_skewed_o2_module(2, rng, skew_t=t, offdiag=0.55), [2]))
        exact_cases.append((f"O2_rk3_t{t}", build_skewed_o2_module(3, rng, skew_t=t, offdiag=0.55), [2, 3]))

    for name, G, cs in exact_cases:
        sg = stuhler_grayson_exact_z(G, max_exact_rk=6)
        p_U = sg["p_U"]
        for c in cs:
            Gc, _ = exterior_power_gram(G, c)
            nd_c, best_k_ext, lam1_ext = _bkz_prefix_ndmin(Gc, block_size=min(Gc.shape[0], 16))
            mu_max_ext = -math.log(max(nd_c, 1e-300))
            mu_rk1_ext = -math.log(max(lam1_ext, 1e-300))
            gap = mu_max_ext - float(p_U[c])
            max_excess_exact = max(max_excess_exact, gap)
            if gap > 1e-6:
                violations += 1
            records.append({
                "lattice": name,
                "rk_U": G.shape[0],
                "c": c,
                "rk_wedge": Gc.shape[0],
                "p_U_c": round(float(p_U[c]), 5),
                "mu_max_wedge_bkz16": round(mu_max_ext, 5),
                "mu_rk1_wedge": round(mu_rk1_ext, 5),
                "best_sub_k": best_k_ext,
                "gap_mu_minus_pUc": round(gap, 6),
                "semistable_U": bool(sg["semistable"]),
            })

    # 2. High-rank semistable / extremal exact-p_U checks:
    # For any semistable U of det D and rank r, p_U(c) = c * mu(U) = -(c / (2*r)) * ln D identically!
    high_rank_cases = [
        ("E8", G_e8, 0.0, [2, 3]),             # det=1 => p_U(c) = 0
        ("K12", G_k12, math.log(729.0) / 24.0, [2]),  # rank 12, det=729 => mu(U) = -ln(729)/24
        ("BW16", G_bw16, math.log(256.0) / 32.0, [2]), # rank 16, det=256 => mu(U) = -ln(256)/32
    ]
    for name, G, neg_mu, cs in high_rank_cases:
        for c in cs:
            p_Uc = -c * neg_mu
            Gc, _ = exterior_power_gram(G, c)
            # For rk 28..120 use BKZ-12 on Gc (exact on small rank + catches any decomposable/entangled sublattice)
            bs = 14 if Gc.shape[0] <= 66 else 10
            nd_c, best_k_ext, lam1_ext = _bkz_prefix_ndmin(Gc, block_size=bs)
            mu_max_ext = -math.log(max(nd_c, 1e-300))
            gap = mu_max_ext - p_Uc
            max_excess_semistable = max(max_excess_semistable, gap)
            if gap > 1e-6:
                violations += 1
            records.append({
                "lattice": name,
                "rk_U": G.shape[0],
                "c": c,
                "rk_wedge": Gc.shape[0],
                "p_U_c": round(p_Uc, 5),
                "mu_max_wedge_bkz": round(mu_max_ext, 5),
                "best_sub_k": best_k_ext,
                "gap_mu_minus_pUc": round(gap, 6),
                "semistable_U": True,
            })

    # 3. Rank-7 and Rank-8 Leech/K12/O_2-rk4 slices: lower bound p_U(c) >= d_U(c) (check against full degree & BKZ prefix upper bound!)
    rk78_records = []
    for label, G in [
        ("Leech_slice7", sample_primitive_slice_gram(G_leech, 7, rng, skew_power=1.0)),
        ("Leech_slice8", sample_primitive_slice_gram(G_leech, 8, rng, skew_power=1.0)),
        ("K12_slice8", sample_primitive_slice_gram(G_k12, 8, rng, skew_power=1.0)),
        ("O2_rk4_skew", build_skewed_o2_module(4, rng, skew_t=3.0, offdiag=0.5)),
    ]:
        # Compute upper bound on p_U(c) from BKZ-16 reduced prefix slopes + verify mu_max(wedge^c U) <= p_U(c)!
        _, r_sq = gso_from_gram(G)
        slopes_bkz = sorted([-0.5 * math.log(max(float(x), 1e-300)) for x in r_sq], reverse=True)
        p_U_approx_2 = slopes_bkz[0] + slopes_bkz[1]
        Gc, _ = exterior_power_gram(G, 2)
        nd_c, best_k_ext, _ = _bkz_prefix_ndmin(Gc, block_size=14)
        mu_max_ext = -math.log(max(nd_c, 1e-300))
        gap_approx = mu_max_ext - p_U_approx_2
        rk78_records.append({
            "lattice": label,
            "rk_U": G.shape[0],
            "c": 2,
            "rk_wedge": Gc.shape[0],
            "bkz_prefix_pU2": round(p_U_approx_2, 5),
            "mu_max_wedge_bkz14": round(mu_max_ext, 5),
            "gap_vs_bkz_pU2": round(gap_approx, 6),
        })

    # 4. Adversarial Nelder-Mead deformation around skewed O_2 rk=3 (delta=6, c=2 and c=3) maximizing mu_max(wedge^c) - p_U(c)
    G_seed = build_skewed_o2_module(3, rng, skew_t=2.5, offdiag=0.45)
    L_seed = np.linalg.cholesky(G_seed)
    tril_idx = np.tril_indices(6)

    def nm_obj(vec: np.ndarray) -> float:
        M = L_seed.copy()
        M[tril_idx] += 0.20 * np.tanh(vec)
        G_t = M @ M.T
        sg_t = stuhler_grayson_exact_z(G_t, max_exact_rk=6)
        G_ext, _ = exterior_power_gram(G_t, 2)
        nd_e, _, _ = _bkz_prefix_ndmin(G_ext, block_size=15)
        mu_e = -math.log(max(nd_e, 1e-300))
        return -(mu_e - float(sg_t["p_U"][2]))

    opt = minimize(nm_obj, np.zeros(len(tril_idx[0])), method="Nelder-Mead", options={"maxiter": 140})
    adv_max_gap = float(-opt.fun)
    if adv_max_gap > 1e-6:
        violations += 1

    return {
        "probe": "P2-A",
        "title": "High-Rank Andre Exterior-Power Audit (Leech/K12/BW16/E8 & Skewed O_2)",
        "num_cases": len(records),
        "violations_found": violations,
        "max_excess_exact_delta_le_6": round(max_excess_exact, 7),
        "max_excess_extremal_semistable": round(max_excess_semistable, 7),
        "adversarial_o2_rk3_nelder_mead_max_gap": round(adv_max_gap, 7),
        "rk7_rk8_checks": rk78_records,
        "sample_records": records[:10] + [r for r in records if r["lattice"] in ("E8", "K12", "BW16")],
    }


# ---------------------------------------------------------------------------
# Probe P2-B (Move 2B): High-Rank Bost Tensor Multiplicativity (up to rk 36)
# ---------------------------------------------------------------------------

def probe_p2_b_bost_extremal(rng: np.random.Generator) -> dict:
    """Test Bost's tensor multiplicativity nd_min(U (x) U') ?= nd_min(U)*nd_min(U') on extremal/O_2 lattices up to rk 36."""
    G_leech = build_leech_gram()
    G_k12 = build_k12_gram()
    G_bw16 = build_bw16_gram()

    L4_a = sample_primitive_slice_gram(G_leech, 4, rng, skew_power=0.5)
    L4_b = sample_primitive_slice_gram(G_leech, 4, rng, skew_power=1.0)
    L5_a = sample_primitive_slice_gram(G_leech, 5, rng, skew_power=0.7)
    L6_a = sample_primitive_slice_gram(G_leech, 6, rng, skew_power=0.8)
    K4_a = sample_primitive_slice_gram(G_k12, 4, rng, skew_power=0.5)

    O2_2_bal = build_skewed_o2_module(2, rng, skew_t=1.0, offdiag=0.3)
    O2_2_skw = build_skewed_o2_module(2, rng, skew_t=3.0, offdiag=0.5)
    O2_3_skw = build_skewed_o2_module(3, rng, skew_t=2.5, offdiag=0.4)

    E6 = root_lattice_gram("E", 6).astype(np.float64)
    E6_dual = np.linalg.inv(E6)
    E8 = root_lattice_gram("E", 8).astype(np.float64)
    D4 = root_lattice_gram("D", 4).astype(np.float64)
    D5 = root_lattice_gram("D", 5).astype(np.float64)
    A2 = root_lattice_gram("A", 2).astype(np.float64)
    A3 = root_lattice_gram("A", 3).astype(np.float64)

    # Known exact or Stuhler-Grayson nd_min for components:
    def comp_ndmin(name: str, G: np.ndarray) -> float:
        r = G.shape[0]
        if r <= 6:
            return math.exp(-float(stuhler_grayson_exact_z(G, max_exact_rk=6)["mu_max"]))
        # Extremal E8 (unimodular, min^2=2, semistable), K12 (det=729, semistable), BW16 (det=256, semistable):
        if name in ("E8", "K12", "BW16"):
            return math.exp(float(np.linalg.slogdet(G)[1]) / (2.0 * r))
        nd_est, _, _ = _bkz_prefix_ndmin(G, block_size=min(r, 16))
        return nd_est

    named_lattices = {
        "A2": A2, "A3": A3, "D4": D4, "D5": D5, "E6": E6, "E6*": E6_dual, "E8": E8,
        "K12": G_k12, "BW16": G_bw16,
        "Leech4a": L4_a, "Leech4b": L4_b, "Leech5": L5_a, "Leech6": L6_a, "K12_s4": K4_a,
        "O2_rk2_bal": O2_2_bal, "O2_rk2_skew": O2_2_skw, "O2_rk3_skew": O2_3_skw,
    }
    nd_single = {k: comp_ndmin(k, v) for k, v in named_lattices.items()}

    pairs = [
        ("D4", "D4"),
        ("D5", "D5"),
        ("E6", "E6"),
        ("E6", "E6*"),
        ("E8", "A3"),
        ("E8", "D4"),
        ("K12", "A2"),
        ("K12", "A3"),
        ("BW16", "A2"),
        ("Leech4a", "Leech4b"),
        ("Leech4a", "K12_s4"),
        ("Leech5", "Leech5"),
        ("Leech6", "Leech6"),
        ("Leech4a", "E8"),
        ("Leech6", "E6"),
        ("Leech6", "E6*"),
        ("O2_rk2_bal", "O2_rk2_bal"),
        ("O2_rk2_skew", "O2_rk2_skew"),
        ("O2_rk2_skew", "O2_rk3_skew"),
        ("O2_rk3_skew", "O2_rk3_skew"),
    ]
    # Also test higher-rank Leech slice x A3 (rk 24, 36):
    L8_a = sample_primitive_slice_gram(G_leech, 8, rng, skew_power=0.8)
    L12_a = sample_primitive_slice_gram(G_leech, 12, rng, skew_power=0.8)
    named_lattices["Leech8"] = L8_a
    named_lattices["Leech12"] = L12_a
    nd_single["Leech8"] = comp_ndmin("Leech8", L8_a)
    nd_single["Leech12"] = comp_ndmin("Leech12", L12_a)
    pairs.extend([("Leech8", "A3"), ("Leech12", "A3")])

    rows = []
    min_ratio = 1e9
    max_ratio = 0.0
    counterexamples = 0

    for u_name, v_name in pairs:
        Gu = named_lattices[u_name]
        Gv = named_lattices[v_name]
        Gt = np.kron(Gu, Gv)
        rk_t = Gt.shape[0]
        bs = 18 if rk_t <= 25 else 14
        nd_t, best_k_t, lam1_t = _bkz_prefix_ndmin(Gt, block_size=min(rk_t, bs))
        prod = nd_single[u_name] * nd_single[v_name]
        ratio = nd_t / prod
        min_ratio = min(min_ratio, ratio)
        max_ratio = max(max_ratio, ratio)
        if ratio < 1.0 - 1e-5:
            counterexamples += 1
        rows.append({
            "pair": f"{u_name} x {v_name}",
            "tensor_rank": rk_t,
            "bkz_block": min(rk_t, bs),
            "ndmin_U": round(nd_single[u_name], 5),
            "ndmin_Up": round(nd_single[v_name], 5),
            "prod": round(prod, 5),
            "observed_ndmin_tensor": round(nd_t, 5),
            "best_sublattice_rk": best_k_t,
            "lam1_tensor": round(lam1_t, 5),
            "ratio_tensor_over_prod": round(ratio, 5),
        })

    # Adversarial Nelder-Mead probe on non-diagonal rank-3 x rank-3 (dim 9) trying to break Bost multiplicativity
    L3_a = np.linalg.cholesky(A3 / (4.0 ** (1.0 / 3.0)))  # det=1 start
    L3_b = np.linalg.cholesky(A3 / (4.0 ** (1.0 / 3.0)))
    idx3 = np.tril_indices(3)
    d3 = len(idx3[0])

    def adv_bost(vec: np.ndarray) -> float:
        Ma = L3_a.copy(); Ma[idx3] += 0.35 * np.tanh(vec[:d3])
        Mb = L3_b.copy(); Mb[idx3] += 0.35 * np.tanh(vec[d3:])
        Ga = Ma @ Ma.T
        Gb = Mb @ Mb.T
        nda = math.exp(-float(stuhler_grayson_exact_z(Ga, max_exact_rk=3)["mu_max"]))
        ndb = math.exp(-float(stuhler_grayson_exact_z(Gb, max_exact_rk=3)["mu_max"]))
        ndt, _, _ = _bkz_prefix_ndmin(np.kron(Ga, Gb), block_size=9)
        return ndt / (nda * ndb)

    opt_bost = minimize(adv_bost, rng.normal(0.0, 0.5, size=2 * d3), method="Nelder-Mead", options={"maxiter": 120})
    adv_min_ratio = float(opt_bost.fun)
    if adv_min_ratio < 1.0 - 1e-5:
        counterexamples += 1

    return {
        "probe": "P2-B",
        "title": "High-Rank Bost Tensor Problem (up to rk 36, Leech/K12/BW16/O_2)",
        "pairs_tested": len(rows),
        "counterexamples_found": counterexamples,
        "min_ratio_observed": round(min_ratio, 6),
        "max_ratio_observed": round(max_ratio, 6),
        "adversarial_rk3x3_min_ratio": round(adv_min_ratio, 6),
        "rows": rows,
    }


# ---------------------------------------------------------------------------
# Probe P2-C (Move 3): Sharpening Paper 1 Prop 3.8 kappa & R Exponents (Part 1 & Part 5)
# ---------------------------------------------------------------------------

def solve_part1_baseline(m: int) -> dict:
    """Paper 1 Part 1 Table 5.1 / Proposition 3.8 baseline copy-count bound."""
    r = m + 1
    R = 145.0 * (m ** 2)
    lam = math.ceil(math.log2(4.0 * r * R))
    d = 16 * (lam ** 2)
    kap = max(7, math.ceil(math.log2(2.0 * d * R)))
    mu = 2 * (r * r + 1) + math.ceil(math.log2(16.0 * kap * (r + 1)))
    w = r * r + 1
    log2_N_total = math.log2(2.0 * mu) + (kap - 2) * math.log2(w)
    return {
        "m": m,
        "lam": lam,
        "d": d,
        "kap": kap,
        "R": R,
        "log2_N_copies": round(log2_N_total, 2),
        "log2_N_half": round(log2_N_total - 1.0, 2),
    }


def solve_part1_tight(m: int, R_override: Optional[float] = None) -> dict:
    """Self-consistent Part 1 solver: tight d*, decoupled Klein a^2, and Subgaussian-Poisson tail."""
    r = m + 1
    R = float(R_override) if R_override is not None else 145.0 * (m ** 2)
    w = r * r + 1
    d = max(40, math.ceil(9.0 + 4.0 * math.log(r)))
    kap = 30
    a_sq_req = 16.0
    kap_tail = 7
    kap_proj = 7
    for _ in range(25):
        nu = 4 * r * d
        mu = 2 * (r * r + 1) + math.ceil(math.log2(16.0 * max(kap, 7) * (r + 1)))
        log2_N = math.log2(2.0 * mu) + max(kap - 2, 0) * math.log2(w)
        ln_N = log2_N * math.log(2.0)
        d_req_rank = 9.0 + 4.0 * math.log(r)
        d_req_err = 2.0 * ln_N + math.log(3.0 * (nu + r + r * nu)) + math.log(256.0)
        d_new = math.ceil(max(d_req_rank, d_req_err))
        a_sq_req = max(
            4.0 * (7.0 + math.log(r)) / math.pi,
            (2.0 * ln_N + math.log(160.0 * r * max(4 * r * d_new, 1))) / math.pi,
        )
        B_subgauss = R * math.sqrt(a_sq_req * (d_new + math.log(2.0)) / math.pi)
        kap_tail = math.ceil(math.log2(2.0 * B_subgauss))
        kap_proj = math.floor(math.log2(R)) + 3  # Theorem 5.2 Step 1: R < 2^{kap - 2}
        kap_new = max(7, kap_tail, kap_proj)
        if d_new == d and kap_new == kap:
            break
        d, kap = d_new, kap_new
    mu = 2 * (r * r + 1) + math.ceil(math.log2(16.0 * kap * (r + 1)))
    log2_N = math.log2(2.0 * mu) + max(kap - 2, 0) * math.log2(w)
    return {
        "m": m,
        "R": round(R, 1),
        "d_fixed_pt": d,
        "a_sq_klein": round(a_sq_req, 1),
        "kap": kap,
        "kap_tail_only": kap_tail,
        "kap_thm52_R_floor": kap_proj,
        "log2_N_copies": round(log2_N, 2),
        "log2_N_half": round(log2_N - 1.0, 2),
    }


def _part5_prep_counts(c: int, b: int, d: int, kap: int) -> Tuple[float, float]:
    """Exact prepCount2 and sz2 from formal-math/lattices/proof/QL/P01/Four/System/Numbers.lean."""
    w_W = 6 * c + 2 * (b ** 2) + (2 * d + 4) * b + 6 * d
    D_tot = c + b
    mu_bar2 = D_tot + math.ceil(math.log2(16 * (kap - 1) * (1 + (kap - 1) * D_tot)))

    def log2_pair_count(h_idx: int) -> float:
        if h_idx == 0:
            return math.log2(2.0) + 2.0 * math.log2(c + 1)
        if h_idx == 1:
            return math.log2(2.0) + 3.0 * math.log2(c + 1) + math.log2(b + 1)
        q_pow, rem = divmod(h_idx, 2)
        base_l2 = math.log2(2.0) + (2 if rem == 0 else 3) * math.log2(c + 1) + (0 if rem == 0 else math.log2(b + 1))
        return base_l2 + q_pow * math.log2(w_W)

    log2_terms = []
    for j in range(kap - 1):
        jj = j + 2
        pref = math.log2(mu_bar2) + math.log2(1 + j * D_tot)
        if kap - 3 <= jj:
            sc = (kap - jj) * math.log2(D_tot + 1)
        else:
            extra = math.log2(D_tot + 1) if jj == 2 else 0.0
            sc = extra + 2.0 * math.log2(b + 1) + math.log2(c + 1) + log2_pair_count(kap - 2 - max(jj, 3))
        log2_terms.append(pref + sc)
    max_t = max(log2_terms)
    log2_prep2 = max_t + math.log2(sum(2.0 ** (t - max_t) for t in log2_terms))

    depth = max((kap - 5) // 2, 0)
    log2_hh = 1.0 + 8.0 * math.log2(D_tot + 1) + depth * math.log2(w_W)
    log2_sz2 = math.log2(mu_bar2) + math.log2(kap - 1) + math.log2(1 + (kap - 1) * D_tot) + log2_hh
    return log2_prep2, log2_sz2


def solve_part5_exact(m: int, tight: bool = False, R_override: Optional[float] = None) -> dict:
    """Exact Part 5 Theorem 37.13 & SharpFirst.lean copies_1024 solver."""
    r = m + 1
    k_prime = 2  # SharpFirst.lean line 200
    b_gen = 2 * k_prime * r  # mu_b = 4r
    D_sym = (r * (r + 1)) // 2
    c_gen = max(D_sym - b_gen, 1)
    R = float(R_override) if R_override is not None else 145.0 * (m ** 2)
    lam = math.ceil(math.log2(4.0 * r * R))
    kap = max(7, math.ceil(math.log2(8.0 * R)))
    if not tight:
        d = 512 * (lam ** 2)
    else:
        d = 120
        for _ in range(20):
            _, log2_sz2_cur = _part5_prep_counts(c_gen, b_gen, d, kap)
            d_new = max(40, math.ceil(2.0 * (log2_sz2_cur + 6.0)))
            if d_new == d:
                break
            d = d_new
    log2_prep2, log2_sz2 = _part5_prep_counts(c_gen, b_gen, d, kap)
    return {
        "m": m,
        "R": round(R, 1),
        "lam": lam,
        "kap": kap,
        "d": d,
        "log2_prep2_exact": round(log2_prep2, 2),
        "log2_sz2_bound": round(log2_sz2, 2),
    }


def probe_p2_c_kappa_R_tightening(rng: np.random.Generator) -> dict:
    """Empirically verify Subgaussian-Poisson inner-product bound and solve tightest Part 1 & Part 5 exponents."""
    # 1) Monte Carlo discrete Gaussian check on r = 4, 8, 12, 16 comparing:
    #    - Prop 3.8 bound: d * R
    #    - Our Subgaussian-Poisson bound (decoupled a^2 vs d): a * R * sqrt((d + ln 2) / pi)
    tail_rows = []
    from mala.common import sample_1d_discrete_gaussian
    for r in [4, 8, 12, 16]:
        Q_rot, _ = np.linalg.qr(rng.normal(0.0, 1.0, size=(r, r)))
        c_lat = np.zeros(r, dtype=np.float64); c_lat[0] = 2.0; c_lat[1] = 1.0
        R_val = float(c_lat @ c_lat)  # = 5.0
        chi = c_lat @ Q_rot
        d = 12
        a_sq_dec = 4.0
        n_samp = 4000
        for mode, s_width, eff_a in [("coupled_s2_dR", math.sqrt(d * R_val), float(d)), ("decoupled_a2_4R", math.sqrt(a_sq_dec * R_val), a_sq_dec)]:
            Z_draw = np.array([[sample_1d_discrete_gaussian(s_width, 0.0, rng) for _ in range(r)] for _ in range(n_samp)], dtype=np.float64)
            y_draw = Z_draw @ Q_rot
            ips = np.abs(y_draw @ chi)
            max_ip = float(np.max(ips))
            p99_ip = float(np.percentile(ips, 99.0))
            bound_prop38 = d * R_val if mode == "coupled_s2_dR" else math.sqrt(eff_a * d) * R_val
            bound_subgauss = math.sqrt(eff_a * (d + math.log(2.0)) / math.pi) * R_val
            tail_rows.append({
                "r": r,
                "mode": mode,
                "d": d,
                "a_sq": eff_a,
                "R": R_val,
                "emp_p99_abs_ip": round(p99_ip, 3),
                "emp_max_4000_abs_ip": round(max_ip, 3),
                "subgauss_poisson_bound_e_minus_d": round(bound_subgauss, 3),
                "prop38_dr_bound": round(d * R_val, 3),
                "subgauss_over_prop38_ratio": round(bound_subgauss / (d * R_val), 4),
            })

    ladder = []
    for m in [64, 128, 256, 512, 1024, 2048, 4096, 8192]:
        p1_base = solve_part1_baseline(m)
        p1_tight_R145 = solve_part1_tight(m)
        p1_tight_Rm2 = solve_part1_tight(m, R_override=float(m ** 2))
        p1_tight_R2m = solve_part1_tight(m, R_override=2.0 * m)
        p5_base = solve_part5_exact(m, tight=False)
        p5_tight_R145 = solve_part5_exact(m, tight=True)
        p5_tight_Rm2 = solve_part5_exact(m, tight=True, R_override=float(m ** 2))
        p5_tight_R2m = solve_part5_exact(m, tight=True, R_override=2.0 * m)
        ladder.append({
            "m": m,
            "classical_qram_01235m": round(0.1235 * m, 1),
            "classical_std_0146m": round(0.146 * m, 1),
            "part1_base_kap": p1_base["kap"],
            "part1_base_log2_N_half": p1_base["log2_N_half"],
            "part1_tightR145_kap": p1_tight_R145["kap"],
            "part1_tightR145_log2_N_half": p1_tight_R145["log2_N_half"],
            "part1_tightRm2_kap": p1_tight_Rm2["kap"],
            "part1_tightRm2_log2_N_half": p1_tight_Rm2["log2_N_half"],
            "part1_tightR2m_kap": p1_tight_R2m["kap"],
            "part1_tightR2m_log2_N_half": p1_tight_R2m["log2_N_half"],
            "part5_base_kap": p5_base["kap"],
            "part5_base_log2_prep": p5_base["log2_prep2_exact"],
            "part5_base_log2_sz2": p5_base["log2_sz2_bound"],
            "part5_tightR145_kap": p5_tight_R145["kap"],
            "part5_tightR145_d": p5_tight_R145["d"],
            "part5_tightR145_log2_prep": p5_tight_R145["log2_prep2_exact"],
            "part5_tightRm2_kap": p5_tight_Rm2["kap"],
            "part5_tightRm2_d": p5_tight_Rm2["d"],
            "part5_tightRm2_log2_prep": p5_tight_Rm2["log2_prep2_exact"],
            "part5_tightR2m_kap": p5_tight_R2m["kap"],
            "part5_tightR2m_d": p5_tight_R2m["d"],
            "part5_tightR2m_log2_prep": p5_tight_R2m["log2_prep2_exact"],
            "part5_tightR2m_log2_sz2": p5_tight_R2m["log2_sz2_bound"],
        })

    cross_base_p1 = next(m for m in range(100, 15000, 100) if solve_part1_baseline(m)["log2_N_half"] < 0.146 * m)
    cross_tight_R145_p1 = next(m for m in range(100, 15000, 100) if solve_part1_tight(m)["log2_N_half"] < 0.146 * m)
    cross_tight_Rm2_p1 = next(m for m in range(100, 15000, 100) if solve_part1_tight(m, float(m ** 2))["log2_N_half"] < 0.146 * m)
    cross_tight_R2m_p1 = next(m for m in range(100, 15000, 50) if solve_part1_tight(m, 2.0 * m)["log2_N_half"] < 0.146 * m)

    cross_base_p5 = next(m for m in range(100, 15000, 100) if solve_part5_exact(m, False)["log2_prep2_exact"] < 0.146 * m)
    cross_tight_R145_p5 = next(m for m in range(100, 15000, 100) if solve_part5_exact(m, True)["log2_prep2_exact"] < 0.146 * m)
    cross_tight_Rm2_p5 = next(m for m in range(100, 15000, 100) if solve_part5_exact(m, True, float(m ** 2))["log2_prep2_exact"] < 0.146 * m)
    cross_tight_R2m_p5 = next(m for m in range(100, 15000, 50) if solve_part5_exact(m, True, 2.0 * m)["log2_prep2_exact"] < 0.146 * m)

    m1024 = [r for r in ladder if r["m"] == 1024][0]
    return {
        "probe": "P2-C",
        "title": "Sharpening Paper 1 Prop 3.8 kappa, R & Theorem 37.13 Part 5 Exponents",
        "empirical_subgauss_tails": tail_rows,
        "m1024_decomposition": m1024,
        "quantum_beats_classical_0146m_crossovers": {
            "part1_baseline_m": cross_base_p1,
            "part1_tight_R145_m": cross_tight_R145_p1,
            "part1_tight_Rm2_zero_bkz_m": cross_tight_Rm2_p1,
            "part1_tight_R2m_bkz_quantum_only_m": cross_tight_R2m_p1,
            "part5_baseline_prep_m": cross_base_p5,
            "part5_tight_R145_prep_m": cross_tight_R145_p5,
            "part5_tight_Rm2_zero_bkz_prep_m": cross_tight_Rm2_p5,
            "part5_tight_R2m_bkz_quantum_only_m": cross_tight_R2m_p5,
        },
        "m_ladder": ladder,
    }


# ---------------------------------------------------------------------------
# Probe P2-D (Move 1B): Paper 4 [LRR26] Numerical Curves & Lean 4 Check
# ---------------------------------------------------------------------------

def probe_p2_d_lrr26_lean() -> dict:
    """Compile Bead109 & Bead110 Lean 4 proofs and compute exact [LRR26] savings across n."""
    lean_telemetry = []
    for fname in ["Bead109_LRR26_GapSVP.lean", "Bead110_Prop38_TightKappa.lean"]:
        path = LEAN_DIR / fname
        lines = [l for l in path.read_text().splitlines() if l.strip()]
        has_sorry = any("sorry" in l.split("--")[0] for l in lines if not l.strip().startswith("/-"))
        t0 = time.perf_counter()
        proc = subprocess.run(["/usr/bin/time", "-l", "lean", str(path)], capture_output=True, text=True, timeout=30)
        dt = time.perf_counter() - t0
        rss = None
        for ln in proc.stderr.splitlines():
            if "maximum resident set size" in ln:
                pts = ln.strip().split()
                if pts and pts[0].isdigit():
                    rss = round(int(pts[0]) / (1024.0 * 1024.0), 1)
        assert proc.returncode == 0 and not has_sorry
        assert rss is None or rss < 2048.0
        lean_telemetry.append({"file": fname, "lines": len(lines), "exit": 0, "sorry": 0, "sec": round(dt, 3), "rss_mb": rss})

    curve = []
    for n in [128, 256, 512, 1024, 4096, 65536, 1 << 20]:
        ln_n = math.log(n)
        regev = n ** 1.5
        k3_rsd = (n ** (4.0 / 3.0)) * (ln_n ** (5.0 / 3.0))
        k3_lrr = (n ** (4.0 / 3.0)) * (math.sqrt(ln_n) ** (5.0 / 3.0))
        k4_rsd = (n ** 1.25) * (ln_n ** 1.5)
        k4_lrr = (n ** 1.25) * (math.sqrt(ln_n) ** 1.5)
        curve.append({
            "n": n,
            "regev_n1.5": round(regev, 1),
            "k3_rsd17": round(k3_rsd, 1),
            "k3_lrr26": round(k3_lrr, 1),
            "k3_lrr_beats_regev": k3_lrr < regev,
            "k4_rsd17": round(k4_rsd, 1),
            "k4_lrr26": round(k4_lrr, 1),
            "k4_lrr_beats_regev": k4_lrr < regev,
            "cor14a_k4_gain_factor": round(math.sqrt(ln_n) ** 1.5, 3),
        })

    return {
        "probe": "P2-D",
        "title": "Paper 4 [LRR26] Substitution Numerical Curves & Standalone Lean 4 Telemetry",
        "lean_proofs": lean_telemetry,
        "crossover_curve": curve,
    }


# ---------------------------------------------------------------------------
# Probe P2-E (Move 3 Addendum): Classical BKZ-beta Preprocessing Cost Audit
# ---------------------------------------------------------------------------

def _chen2013_delta(beta: int) -> float:
    """Chen (2013) GSA root Hermite factor delta_beta for BKZ-beta (beta >= 50)."""
    return ((beta / (2.0 * math.pi * math.e)) * ((math.pi * beta) ** (1.0 / beta))) ** (
        1.0 / (2.0 * (beta - 1.0))
    )


def _min_beta_for_target_R(m: int, target_R: float, size_reduced_factor: float = 1.0) -> int:
    """Smallest beta >= 50 achieving size_reduced_factor * delta_beta^{2m} <= target_R."""
    lo, hi = 50, max(3 * m, 100)
    while lo < hi:
        mid = (lo + hi) // 2
        if size_reduced_factor * (_chen2013_delta(mid) ** (2 * m)) <= target_R:
            hi = mid
        else:
            lo = mid + 1
    return lo


def _pareto_hybrid_bkz(m: int, size_reduced_factor: float, solve_fn) -> dict:
    """Find integer beta >= 50 minimizing max(0.292*beta, solver(m, R(beta)))."""
    max_b = min(m, int(math.ceil(0.65 * m)) + 50)
    step = max(4, (max_b - 50) // 60)

    def eval_b(b: int) -> Tuple[float, float, float, int]:
        R_raw = size_reduced_factor * (_chen2013_delta(b) ** (2 * m))
        R_eff = max(2.0 * m, R_raw)
        res = solve_fn(R_eff)
        q_exp = res["log2_prep2_exact"] if "log2_prep2_exact" in res else res["log2_N_half"]
        c_exp = 0.292 * b
        return max(c_exp, q_exp), c_exp, q_exp, res["kap"]

    best_b = 50
    best_eval = eval_b(50)
    for b in range(50, max_b + 1, step):
        ev = eval_b(b)
        if ev[0] < best_eval[0]:
            best_b, best_eval = b, ev
    # Local integer refinement around coarse minimizer:
    for b in range(max(50, best_b - step), min(max_b, best_b + step) + 1):
        ev = eval_b(b)
        if ev[0] < best_eval[0]:
            best_b, best_eval = b, ev
    return {
        "beta_star": best_b,
        "classical_bkz_0292_beta": round(best_eval[1], 2),
        "quantum_log2_cost": round(best_eval[2], 2),
        "hybrid_max_log2": round(best_eval[0], 2),
        "kap_at_beta_star": best_eval[3],
        "beats_0146m": best_eval[0] < 0.146 * m,
    }


def probe_p2_e_hybrid_bkz_audit() -> dict:
    """Audit classical BDGL16 BKZ-beta cost required for R = 2m vs zero-BKZ regimes & Pareto frontier."""
    m_points = [1024, 1500, 1900, 2300, 3000, 3200, 3400, 4700]
    rows = []
    for m in m_points:
        p1_tight_r145 = solve_part1_tight(m)
        p1_tight_rm2 = solve_part1_tight(m, R_override=float(m ** 2))
        p1_tight_r2m = solve_part1_tight(m, R_override=2.0 * m)
        p5_base = solve_part5_exact(m, tight=False)
        p5_tight_r145 = solve_part5_exact(m, tight=True)
        p5_tight_rm2 = solve_part5_exact(m, tight=True, R_override=float(m ** 2))
        p5_tight_r2m = solve_part5_exact(m, tight=True, R_override=2.0 * m)

        beta_opt_2m = _min_beta_for_target_R(m, 2.0 * m, size_reduced_factor=1.0)
        beta_sr_2m = _min_beta_for_target_R(m, 2.0 * m, size_reduced_factor=float(m))

        pareto_p5_opt = _pareto_hybrid_bkz(m, 1.0, lambda R_val, _m=m: solve_part5_exact(_m, tight=True, R_override=R_val))
        pareto_p5_sr = _pareto_hybrid_bkz(m, float(m), lambda R_val, _m=m: solve_part5_exact(_m, tight=True, R_override=R_val))
        pareto_p1_opt = _pareto_hybrid_bkz(m, 1.0, lambda R_val, _m=m: solve_part1_tight(_m, R_override=R_val))

        rows.append({
            "m": m,
            "classical_threshold_0146m": round(0.146 * m, 2),
            "regime1_pure_tight_R145m2": {
                "part1_log2_N_half": p1_tight_r145["log2_N_half"],
                "part5_log2_prep": p5_tight_r145["log2_prep2_exact"],
                "part5_base_log2_prep": p5_base["log2_prep2_exact"],
            },
            "regime2_zero_bkz_Rm2": {
                "part1_kap": p1_tight_rm2["kap"],
                "part1_log2_N_half": p1_tight_rm2["log2_N_half"],
                "part5_kap": p5_tight_rm2["kap"],
                "part5_log2_prep": p5_tight_rm2["log2_prep2_exact"],
            },
            "regime3_bkz_R2m_cost_audit": {
                "part1_quantum_log2_N_half": p1_tight_r2m["log2_N_half"],
                "part5_quantum_log2_prep": p5_tight_r2m["log2_prep2_exact"],
                "opt_gsa_beta_for_2m": beta_opt_2m,
                "opt_gsa_classical_bkz_0292_beta": round(0.292 * beta_opt_2m, 2),
                "opt_gsa_bkz_lt_0146m": (0.292 * beta_opt_2m) < (0.146 * m),
                "sr_gsa_beta_for_2m": beta_sr_2m,
                "sr_gsa_classical_bkz_0292_beta": round(0.292 * beta_sr_2m, 2),
                "sr_gsa_bkz_lt_0146m": (0.292 * beta_sr_2m) < (0.146 * m),
            },
            "pareto_hybrid_part5_opt": pareto_p5_opt,
            "pareto_hybrid_part5_sr": pareto_p5_sr,
            "pareto_hybrid_part1_opt": pareto_p1_opt,
        })

    # Find exact Pareto crossover m where optimal hybrid max(0.292*beta, log2 Prep2) < 0.146*m
    pareto_cross_p5_opt = next(
        m for m in range(1000, 6000, 50)
        if _pareto_hybrid_bkz(m, 1.0, lambda R_val, _m=m: solve_part5_exact(_m, tight=True, R_override=R_val))["beats_0146m"]
    )
    pareto_cross_p5_sr = next(
        m for m in range(1000, 6000, 50)
        if _pareto_hybrid_bkz(m, float(m), lambda R_val, _m=m: solve_part5_exact(_m, tight=True, R_override=R_val))["beats_0146m"]
    )
    return {
        "probe": "P2-E",
        "title": "Classical BKZ-beta Preprocessing Cost & Hybrid Pareto Audit for Paper 1",
        "pareto_hybrid_part5_opt_crossover_m": pareto_cross_p5_opt,
        "pareto_hybrid_part5_sr_crossover_m": pareto_cross_p5_sr,
        "m_audit": rows,
    }


def main() -> None:
    rng = np.random.default_rng(20261202)
    t_start = time.perf_counter()

    res_a = probe_p2_a_andre_extremal(rng)
    print(f"[P2-A] {res_a['title']}: {res_a['num_cases']} cases, violations={res_a['violations_found']}, max_gap_exact={res_a['max_excess_exact_delta_le_6']}, max_gap_semistable={res_a['max_excess_extremal_semistable']}, adv_nm_gap={res_a['adversarial_o2_rk3_nelder_mead_max_gap']}", flush=True)

    res_b = probe_p2_b_bost_extremal(rng)
    print(f"[P2-B] {res_b['title']}: {res_b['pairs_tested']} pairs up to rk 36, counterexamples={res_b['counterexamples_found']}, ratio=[{res_b['min_ratio_observed']}, {res_b['max_ratio_observed']}], adv_3x3={res_b['adversarial_rk3x3_min_ratio']}", flush=True)

    res_c = probe_p2_c_kappa_R_tightening(rng)
    m1024 = res_c["m1024_decomposition"]
    print(f"[P2-C] {res_c['title']}: m=1024 Part1 log2(N/2) {m1024['part1_base_log2_N_half']} (kap={m1024['part1_base_kap']}) -> {m1024['part1_tightR145_log2_N_half']} (tight d,kap={m1024['part1_tightR145_kap']}) -> {m1024['part1_tightRm2_log2_N_half']} (R=m^2, kap={m1024['part1_tightRm2_kap']}) -> {m1024['part1_tightR2m_log2_N_half']} (R=2m, kap={m1024['part1_tightR2m_kap']}); Part5 log2_prep {m1024['part5_base_log2_prep']} (sz2={m1024['part5_base_log2_sz2']}) -> R=145m^2 {m1024['part5_tightR145_log2_prep']} -> R=m^2 {m1024['part5_tightRm2_log2_prep']} -> R=2m {m1024['part5_tightR2m_log2_prep']}", flush=True)

    res_d = probe_p2_d_lrr26_lean()
    print(f"[P2-D] {res_d['title']}: Lean {res_d['lean_proofs']}", flush=True)

    res_e = probe_p2_e_hybrid_bkz_audit()
    m1900_e = [r for r in res_e["m_audit"] if r["m"] == 1900][0]
    print(f"[P2-E] {res_e['title']}: Pareto crossovers Part5 opt={res_e['pareto_hybrid_part5_opt_crossover_m']}, sr={res_e['pareto_hybrid_part5_sr_crossover_m']}; m=1900 R=2m opt_beta={m1900_e['regime3_bkz_R2m_cost_audit']['opt_gsa_beta_for_2m']} (0.292b={m1900_e['regime3_bkz_R2m_cost_audit']['opt_gsa_classical_bkz_0292_beta']} vs 0.146m={m1900_e['classical_threshold_0146m']})", flush=True)

    payload = {
        "elapsed_sec": round(time.perf_counter() - t_start, 2),
        "P2_A_andre_extremal": res_a,
        "P2_B_bost_extremal": res_b,
        "P2_C_kappa_R_tightening": res_c,
        "P2_D_lrr26_lean": res_d,
        "P2_E_hybrid_bkz_audit": res_e,
    }
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.write_text(json.dumps(payload, indent=2))
    print(f"Saved Phase II results -> {RESULTS_PATH} in {payload['elapsed_sec']}s", flush=True)


if __name__ == "__main__":
    main()
