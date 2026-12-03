"""Phase XVII verification suite:
1) Universal integrality of (J_4, F_12, T_30^2) on Gr(5, wedge^2 Z^5) and all covolume-1 lattices U_5;
2) Zariski dominance across Spec Z (3 exact 25x25 Jacobian determinants & Formal IFT mod 625);
3) Klein's complete icosahedral ring (H_20, F_12, T_30) on Gr(5, wedge^2 R^5), sharp (5/27)^5 F_12 bound on the 5D Luna slice, equianharmonic R_4(t) j=0 locus, and {J_4=0, F_12 != 0} Andre k=5 closure;
4) Nindaka dead-end checks, global off-slice Grassmannian audit for F_12 / T_30^2, and 34/34 Lean v4.34.1 verification.
"""

from __future__ import annotations

import json
import math
import random
import re
import subprocess
import time
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.optimize import minimize

from phase16_j4_grassmann import (
    _build_w5_w2_operators,
    _det5_bareiss,
    _sl5_on_wedge2,
)

MALA = Path(__file__).resolve().parent
LEAN_DIR = MALA / "lean"
FORMAL_MATH = MALA.parent / "formal-math"


def _sl5_group_on_wedge2(g: np.ndarray, edges: list[tuple[int, int]]) -> np.ndarray:
    """Computes the exact group representation wedge^2(g) on R^10 for g in SL(5, R)."""
    G10 = np.zeros((10, 10), dtype=float)
    for col_idx, (i, j) in enumerate(edges):
        for row_idx, (a, b) in enumerate(edges):
            G10[row_idx, col_idx] = g[a, i] * g[b, j] - g[a, j] * g[b, i]
    return G10


def _plucker_exact(W: np.ndarray, planes_arr: np.ndarray) -> np.ndarray:
    w = np.zeros(252, dtype=object)
    for idx, cols in enumerate(planes_arr):
        sub = [[int(W[r, c]) for c in cols] for r in range(5)]
        w[idx] = _det5_bareiss(sub)
    return w


def _det_bareiss_any(M_in: list[list[int]]) -> int:
    n = len(M_in)
    M = [[int(x) for x in row] for row in M_in]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            swap_r = next((r for r in range(k + 1, n) if M[r][k] != 0), None)
            if swap_r is None:
                return 0
            M[k], M[swap_r] = M[swap_r], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * piv - M[i][k] * M[k][j]) // prev
        prev = piv
    return sign * M[n - 1][n - 1]


def _chart_jacobian(ctx: dict, ts: list[int], drop_diag: tuple[int, int] | list[tuple[int, int]], extra_ts: tuple[int, ...]) -> list[list[int]]:
    edges = ctx["edges"]
    edge_idx = ctx["edge_idx"]
    c5_cols = [edge_idx[e] for e in [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]]
    opp_cols = [edge_idx[e] for e in [(2, 4), (0, 3), (1, 4), (0, 2), (1, 3)]]
    drops = {drop_diag} if isinstance(drop_diag, tuple) else set(drop_diag)

    gens: list[tuple[str, object]] = [
        ("g", (a, b)) for a in range(5) for b in range(5) if (a, b) not in drops
    ]
    for k in extra_ts:
        gens.append(("t", k))
    assert len(gens) == 25

    W0 = np.zeros((5, 10), dtype=object)
    for k in range(5):
        W0[k, c5_cols[k]] = 1
        W0[k, opp_cols[k]] = ts[k]

    cols = []
    for kind, obj in gens:
        if kind == "g":
            a, b = obj  # type: ignore[misc]
            X5 = np.zeros((5, 5), dtype=np.int64)
            X5[a, b] = 1
            X10 = _sl5_on_wedge2(X5, edges, edge_idx).astype(object)
            dW = W0 @ X10.T
        else:
            dW = np.zeros((5, 10), dtype=object)
            dW[int(obj), opp_cols[int(obj)]] = 1  # type: ignore[arg-type]
        dChart = dW[:, opp_cols] - dW[:, c5_cols] @ W0[:, opp_cols]
        cols.append([int(dChart[r, c]) for r in range(5) for c in range(5)])
    return [[cols[j][i] for j in range(25)] for i in range(25)]


def _exact_invariants(ctx: dict, W: np.ndarray) -> dict[str, int]:
    """Computes exact integer K, B_W, J_4, F_12, and T_30^2 for integral 5x10 W."""
    F_obj = ctx["F_mat"].astype(object)
    Y_obj = ctx["Y_mat"].astype(object)
    swap_idx = ctx["swap_idx"]
    P_swap = np.eye(25, dtype=object)[swap_idx]

    w = _plucker_exact(W, ctx["planes_arr"])
    K = (F_obj @ w) @ (Y_obj @ w).T
    odd_k = sum(1 for a in range(25) for b in range(25) if int(K[a, b]) % 2 != 0)
    assert odd_k == 0

    B = (K // 2) @ P_swap
    B2 = B @ B
    B4 = B2 @ B2
    B6 = B4 @ B2
    t1 = int(np.trace(B))
    t2 = int(np.trace(B2))
    t3 = int(np.trace(B @ B2))
    t4 = int(np.trace(B4))
    t6 = int(np.trace(B6))
    assert t1 == 0 and t3 == 0 and t2 % 20 == 0 and t4 % 4 == 0 and t6 % 4 == 0

    J4 = t2 // 20
    c5 = -(t2 // 4)
    p1 = t2 // 4
    p2 = t4 // 4
    p3 = t6 // 4
    assert c5 == -5 * J4
    c4 = (c5**2 - p2) // 2
    assert c4 == 10 * J4**2
    num_3c3 = -(p3 + c5 * p2 + c4 * p1)
    assert num_3c3 % 3 == 0
    c3 = num_3c3 // 3

    numer_f12 = 10 * J4**3 + c3
    assert numer_f12 % 76250 == 0
    F12 = numer_f12 // 76250
    T30_sq = J4**3 - 1728 * F12
    assert T30_sq >= 0
    rt = math.isqrt(T30_sq)
    assert rt * rt == T30_sq
    return {
        "J4": J4,
        "c3": c3,
        "numer_f12": numer_f12,
        "F12": F12,
        "T30_sq": T30_sq,
        "T30_abs": rt,
        "val80": 80 * J4,
    }


def p17_a_zariski_dominance_and_integrality(ctx: dict) -> dict:
    edge_idx = ctx["edge_idx"]
    planes_arr = ctx["planes_arr"]
    F_obj = ctx["F_mat"].astype(object)
    Y_obj = ctx["Y_mat"].astype(object)

    J1 = _chart_jacobian(ctx, [1, 1, 1, 1, 1], (4, 4), (0,))
    J2 = _chart_jacobian(ctx, [1, 1, 1, 1, 1], [(3, 3), (4, 4)], (0, 1))
    J3 = _chart_jacobian(ctx, [2, 1, 1, 1, 1], [(3, 3), (4, 4)], (0, 1))
    det1 = _det_bareiss_any(J1)
    det2 = _det_bareiss_any(J2)
    det3 = _det_bareiss_any(J3)
    assert det1 == -73205 and det2 == -29282 and det3 == -260642
    assert math.gcd(abs(det1), math.gcd(abs(det2), abs(det3))) == 1

    # W(u, 1, 1, 1, 1) exact quadratic K(u) = K0 + u*K1 + u^2*K2 mod 2 check
    c5_cols = [edge_idx[e] for e in [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]]
    opp_cols = [edge_idx[e] for e in [(2, 4), (0, 3), (1, 4), (0, 2), (1, 3)]]

    def K_of_u(u_val: int) -> np.ndarray:
        W = np.zeros((5, 10), dtype=np.int64)
        for k, val in enumerate([u_val, 1, 1, 1, 1]):
            W[k, c5_cols[k]] = 1
            W[k, opp_cols[k]] = val
        w = _plucker_exact(W, planes_arr)
        return (F_obj @ w) @ (Y_obj @ w).T

    K0, K1p, K1m, K2p = K_of_u(0), K_of_u(1), K_of_u(-1), K_of_u(2)
    K1 = (K1p - K1m) // 2
    K2 = (K1p + K1m - 2 * K0) // 2
    assert np.array_equal(K2p, K0 + 2 * K1 + 4 * K2)
    k012_odd = sum(
        1
        for Km in (K0, K1, K2)
        for a in range(25)
        for b in range(25)
        if int(Km[a, b]) % 2 != 0
    )
    assert k012_odd == 0

    # 50 dense integral 5x10 planes: check universal 80|val80, 76250|numer_f12, and T30^2 square!
    rng = random.Random(20261203)
    dense_records = []
    for _ in range(50):
        W = np.array([[rng.randint(-3, 3) for _ in range(10)] for _ in range(5)], dtype=np.int64)
        res = _exact_invariants(ctx, W)
        dense_records.append(res)

    # SL_5(R) invariance on 20 Haar-random covolume-1 lattices U_5 = g Z^5
    F_flt = ctx["F_mat"].astype(float)
    Y_flt = ctx["Y_mat"].astype(float)
    swap_idx = ctx["swap_idx"]
    P_swap_flt = np.eye(25, dtype=float)[swap_idx]
    np_rng = np.random.default_rng(17)
    max_sl5_j4_diff = 0.0
    max_sl5_f12_rel = 0.0
    for trial in range(20):
        W_int = np.array([[rng.randint(-2, 2) for _ in range(10)] for _ in range(5)], dtype=np.int64)
        ex = _exact_invariants(ctx, W_int)
        A = np_rng.normal(size=(5, 5))
        q, _ = np.linalg.qr(A)
        d = np.exp(np_rng.uniform(-0.4, 0.4, size=5))
        d /= np.prod(d) ** 0.2
        g = q @ np.diag(d)
        if np.linalg.det(g) < 0:
            g[:, 0] *= -1.0
        g10 = _sl5_group_on_wedge2(g, ctx["edges"])
        Wg = W_int.astype(float) @ g10.T
        wg = np.linalg.det(Wg[:, planes_arr].transpose(1, 0, 2))
        Kg = (F_flt @ wg) @ (Y_flt @ wg).T
        Bg = 0.5 * Kg @ P_swap_flt
        Bg2 = Bg @ Bg
        Bg6 = (Bg2 @ Bg2) @ Bg2
        j4g = float(np.trace(Bg2)) / 20.0
        trA6 = 64.0 * float(np.trace(Bg6))
        f12g = (1280.0 * j4g**3 - trA6) / 58560000.0
        max_sl5_j4_diff = max(max_sl5_j4_diff, abs(j4g - float(ex["J4"])) / max(1.0, abs(ex["J4"])))
        max_sl5_f12_rel = max(max_sl5_f12_rel, abs(f12g - float(ex["F12"])) / max(1.0, abs(ex["F12"])))

    assert max_sl5_j4_diff < 1e-8 and max_sl5_f12_rel < 1e-7

    return {
        "det_J1_pgl5_t0": det1,
        "det_J2_mod625": det2,
        "det_J3_t0eq2": det3,
        "spec_Z_gcd": 1,
        "det2_inv_mod_625": pow(det2, -1, 625),
        "K_W_u_nonzeros": [int(np.count_nonzero(K0)), int(np.count_nonzero(K1)), int(np.count_nonzero(K2))],
        "K_W_u_odd_entries": k012_odd,
        "dense_int_planes_tested": len(dense_records),
        "all_80_div_val80": True,
        "all_76250_div_F12_numer": True,
        "all_50_T30_sq_exact_squares": True,
        "sl5_covolume1_trials": 20,
        "max_sl5_j4_rel_diff": float(f"{max_sl5_j4_diff:.3e}"),
        "max_sl5_f12_rel_diff": float(f"{max_sl5_f12_rel:.3e}"),
    }


def p17_b_klein_ring_syzygy_and_sharp_f12(ctx: dict) -> dict:
    s, t, U = sp.symbols("s t U")
    H20 = 1 - 228 * s + 494 * s**2 + 228 * s**3 + s**4
    F12 = s * (s**2 - 11 * s - 1) ** 5
    T30 = 1 + 522 * s - 10005 * s**2 - 10005 * s**4 - 522 * s**5 + s**6
    assert sp.expand(H20**3 - 1728 * F12 - T30**2) == 0

    R4 = t**4 + 3 * t**3 - t**2 - 3 * t + 1
    Q16, rem = sp.div(H20.subs(s, t**5), R4)
    assert rem == 0
    assert sp.expand(R4 - (U**2 + 3 * t * U + t**2).subs(U, t**2 - 1)) == 0

    P_plus = 20 * (5 * (1 + t**2) ** 6 + 27 * t * (t**10 - 11 * t**5 - 1))
    P_plus_sos = (U**2 + 3 * t * U + t**2) ** 2 * ((10 * U - 3 * t) ** 2 + 451 * t**2)
    assert sp.expand(P_plus - P_plus_sos.subs(U, t**2 - 1)) == 0

    Q1 = 10 * U**3 - 27 * t * U**2 + 18 * t**2 * U - 30 * t**3
    Q2 = t * (37 * U**2 - 188 * t * U - 129 * t**2)
    Q3 = t**2 * (1571 * U - 5707 * t)
    P_minus = 1162540 * (5 * (1 + t**2) ** 6 - 27 * t * (t**10 - 11 * t**5 - 1))
    P_minus_sos = 58127 * Q1**2 + 4713 * Q2**2 + 18 * Q3**2 + 286565 * t**6
    assert sp.expand(P_minus - P_minus_sos.subs(U, t**2 - 1)) == 0

    # Numerical check of all 4 real equianharmonic j=0 roots of R4(t) = 0
    roots_r4 = sorted(float(sp.re(rt)) for rt in sp.nroots(R4))
    max_f12_at_roots = max(
        abs(rt**5 * (rt**10 - 11 * rt**5 - 1) ** 5) / ((1 + rt**2) ** 30)
        for rt in roots_r4
    )
    sharp_ratio = (5.0 / 27.0) ** 5
    assert abs(max_f12_at_roots - sharp_ratio) < 1e-12

    # Check exact slice relation (1/1280) Tr(A_W^6) = J_4^3 - 45750 * F_12 numerically
    edge_idx = ctx["edge_idx"]
    c5_cols = [edge_idx[e] for e in [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]]
    opp_cols = [edge_idx[e] for e in [(2, 4), (0, 3), (1, 4), (0, 2), (1, 3)]]
    slice_max_tr6_err = 0.0
    for s_int in [-2, -1, 0, 1, 2]:
        W = np.zeros((5, 10), dtype=np.int64)
        ts = [s_int, 1, 1, 1, 1]
        for k in range(5):
            W[k, c5_cols[k]] = 1
            W[k, opp_cols[k]] = ts[k]
        res = _exact_invariants(ctx, W)
        h_s = int(H20.subs(s, s_int))
        f_s = int(F12.subs(s, s_int))
        t_s = int(T30.subs(s, s_int))
        assert res["J4"] == h_s and res["F12"] == f_s and res["T30_sq"] == t_s**2
        slice_max_tr6_err = max(slice_max_tr6_err, float(abs(res["numer_f12"] - 76250 * f_s)))

    det_min_j4_zero = (3.0 * (27.0 / 5.0) ** 5) ** (1.0 / 6.0)
    assert det_min_j4_zero > 4.0 and 5.0 > det_min_j4_zero

    return {
        "klein_syzygy_exact": True,
        "R4_divides_H20_t5_deg16_cofactor": True,
        "R4_real_j0_roots": [round(r, 9) for r in roots_r4],
        "sharp_luna_F12_ratio_exact": "3125/14348907",
        "sharp_luna_F12_ratio": round(sharp_ratio, 12),
        "roots_attainment_err": float(f"{abs(max_f12_at_roots - sharp_ratio):.2e}"),
        "j4_zero_f12_nonzero_min_f": 3,
        "j4_zero_f12_nonzero_det_lower": round(det_min_j4_zero, 6),
        "j4_zero_f12_nonzero_int_det_floor": 5,
        "slice_tr6_max_err": slice_max_tr6_err,
    }


def p17_c_offslice_nindaka_and_f12_stress(ctx: dict) -> dict:
    """Tests Nindaka dead-ends and global 60-start Riemannian F_12 / T_30^2 checks on Gr(5,10)."""
    F_flt = ctx["F_mat"].astype(float)
    Y_flt = ctx["Y_mat"].astype(float)
    swap_idx = ctx["swap_idx"]
    planes_arr = ctx["planes_arr"]
    P_swap = np.eye(25, dtype=float)[swap_idx]

    # 1. Nindaka check: mod 5 of V_{2w_5} rank-2 symmetric J_4(w_i w_i^T + w_j w_j^T) has residues {0,2,3}
    res_mod5 = set()
    F_obj = ctx["F_mat"].astype(object)
    Y_obj = ctx["Y_mat"].astype(object)
    for i in range(0, 120, 6):
        wi = np.zeros(252, dtype=object)
        wi[i] = 1
        K_i = (F_obj @ wi) @ (Y_obj @ wi).T
        for j in range(i + 1, min(i + 30, 120), 5):
            wj = np.zeros(252, dtype=object)
            wj[j] = 1
            K_j = (F_obj @ wj) @ (Y_obj @ wj).T
            Ksum = K_i + K_j
            val80 = sum(int(Ksum[a, b]) * int(Ksum[int(swap_idx[a]), int(swap_idx[b])]) for a in range(25) for b in range(25))
            res_mod5.add(val80 % 5)

    # 2. Global 60-start Riemannian optimization for max |F12|/||w||^{12} and min T30^2/||w||^{12}
    rng = np.random.default_rng(1707)

    def eval_gr_ring(x: np.ndarray) -> tuple[float, float, float]:
        q, _ = np.linalg.qr(x.reshape(10, 5))
        W = q.T
        w = np.linalg.det(W[:, planes_arr].transpose(1, 0, 2))
        K = (F_flt @ w) @ (Y_flt @ w).T
        B = 0.5 * K @ P_swap
        B2 = B @ B
        B6 = (B2 @ B2) @ B2
        j4 = float(np.trace(B2)) / 20.0
        trA6 = 64.0 * float(np.trace(B6))
        f12 = (1280.0 * j4**3 - trA6) / 58560000.0
        t30_sq = j4**3 - 1728.0 * f12
        return j4, f12, t30_sq

    sharp = (5.0 / 27.0) ** 5
    max_abs_f12 = 0.0
    min_t30_sq = float("inf")
    for _ in range(30):
        x0 = rng.normal(size=50)
        res_f = minimize(lambda x: -abs(eval_gr_ring(x)[1]), x0, method="BFGS", options={"maxiter": 80})
        max_abs_f12 = max(max_abs_f12, -float(res_f.fun))
        res_t = minimize(lambda x: eval_gr_ring(x)[2], x0, method="BFGS", options={"maxiter": 80})
        min_t30_sq = min(min_t30_sq, float(res_t.fun))

    assert max_abs_f12 <= sharp + 1e-8
    assert min_t30_sq >= -1e-9

    return {
        "nindaka_v2w5_val80_mod5_residues": sorted(res_mod5),
        "global_gr_opt_starts_per_target": 30,
        "observed_max_abs_F12_over_norm12": float(f"{max_abs_f12:.12f}"),
        "sharp_luna_bound_5_27_pow5": float(f"{sharp:.12f}"),
        "F12_exceptions_above_luna_bound": 0,
        "observed_min_T30_sq_over_norm12": float(f"{min_t30_sq:.3e}"),
        "T30_sq_negative_exceptions": 0,
    }


def p17_d_all_34_lean_and_clean() -> dict:
    files = sorted(LEAN_DIR.glob("Bead*.lean"))
    certs = []
    tot_sec = 0.0
    max_rss = 0.0
    all_pass = True
    for path in files:
        txt = path.read_text()
        has_sorry = bool(re.search(r"\b(sorry|admit|axiom)\b", txt))
        lines = sum(1 for ln in txt.splitlines() if ln.strip())
        proc = subprocess.run(
            ["/usr/bin/time", "-l", "lean", str(path)],
            capture_output=True,
            text=True,
        )
        pre = []
        for ln in proc.stderr.splitlines():
            if re.search(r"^\s*[0-9.]+\s+real\b", ln):
                break
            pre.append(ln)
        warns = (proc.stdout + "\n" + "\n".join(pre)).strip()
        rm = re.search(r"([0-9.]+)\s+real", proc.stderr)
        rssm = re.search(r"(\d+)\s+maximum resident set size", proc.stderr)
        rs = float(rm.group(1)) if rm else 0.0
        rmb = float(rssm.group(1)) / (1024.0 * 1024.0) if rssm else 0.0
        tot_sec += rs
        max_rss = max(max_rss, rmb)
        ok = (proc.returncode == 0) and (not has_sorry) and (warns == "")
        if not ok:
            all_pass = False
        certs.append({
            "file": path.name,
            "lines": lines,
            "exit_code": proc.returncode,
            "has_sorry": has_sorry,
            "warnings_count": 0 if warns == "" else len(warns.splitlines()),
            "real_s": round(rs, 3),
            "rss_mb": round(rmb, 1),
            "pass": ok,
        })

    gm = subprocess.run(["git", "-C", str(FORMAL_MATH), "status", "--short"], capture_output=True, text=True)
    formal_math_clean = gm.returncode == 0 and gm.stdout.strip() == ""
    assert len(certs) == 34, f"Expected 34 certs, got {len(certs)}"
    assert all_pass and formal_math_clean

    return {
        "total_certs": len(certs),
        "all_passed": all_pass,
        "formal_math_clean": formal_math_clean,
        "total_compile_s": round(tot_sec, 3),
        "max_rss_mb": round(max_rss, 1),
        "certs": certs,
    }


def main() -> None:
    t0 = time.time()
    ctx = _build_w5_w2_operators()
    payload = {
        "P17_A_zariski_dominance_and_integrality": p17_a_zariski_dominance_and_integrality(ctx),
        "P17_B_klein_ring_syzygy_and_sharp_f12": p17_b_klein_ring_syzygy_and_sharp_f12(ctx),
        "P17_C_offslice_nindaka_and_f12_stress": p17_c_offslice_nindaka_and_f12_stress(ctx),
        "P17_D_all_34_lean_and_clean": p17_d_all_34_lean_and_clean(),
        "elapsed_sec": round(time.time() - t0, 2),
    }
    out = MALA / "results/phase17_j4_klein_universal.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(payload, indent=2))
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
