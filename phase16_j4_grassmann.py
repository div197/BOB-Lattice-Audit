#!/usr/bin/env python3
"""
Phase XVI Final-Seal Verifier (Bead138):
  - P16-A: >= 520-Start Riemannian Optimization on Gr(5, wedge^2 R^5) & Kempf-Ness Flows
  - P16-B: Exact 25x25 Integer Tangent Hessian at W_{C5} & Klein Icosahedral 5D Luna Slice
  - P16-C: Denominator 8000->80 Exact Identity, 2,357+ Adversarial Integrality & Z[i] Audit,
           j=0 Equianharmonic Zero-Locus Classification & Conditional Andre k=5 Closure
  - P16-D: All 33 Standalone Mathlib-Free Lean v4.34.1 Certificates & Clean Upstream Audit
"""

from __future__ import annotations

import itertools
import json
import math
import re
import subprocess
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path("/Users/suru/Documents/BOB-Lattice")
MALA = ROOT / "mala-research"
LEAN_DIR = MALA / "lean"
FORMAL_MATH = ROOT / "formal-math"


def _build_w5_w2_operators():
    edges = list(itertools.combinations(range(5), 2))
    edge_idx = {e: i for i, e in enumerate(edges)}
    planes = list(itertools.combinations(range(10), 5))
    plane_idx = {p: i for i, p in enumerate(planes)}
    planes_arr = np.array(planes, dtype=np.int64)
    n = 252

    E = [[None] * 5 for _ in range(5)]
    for p in range(5):
        for q in range(5):
            e_img = {}
            for idx, (a, b) in enumerate(edges):
                img = {}
                if a == q and p != b:
                    sgn, u, v = (1, p, b) if p < b else (-1, b, p)
                    img[edge_idx[(u, v)]] = img.get(edge_idx[(u, v)], 0) + sgn
                if b == q and p != a:
                    sgn, u, v = (1, a, p) if a < p else (-1, p, a)
                    img[edge_idx[(u, v)]] = img.get(edge_idx[(u, v)], 0) + sgn
                if img:
                    e_img[idx] = list(img.items())
            M = np.zeros((n, n), dtype=np.int64)
            for col, pl in enumerate(planes):
                for pos, e in enumerate(pl):
                    if e not in e_img:
                        continue
                    rem = pl[:pos] + pl[pos + 1 :]
                    for e2, c in e_img[e]:
                        if e2 in rem:
                            continue
                        inv = sum(1 for x in rem if x > e2)
                        sgn = ((-1) ** pos) * ((-1) ** inv) * c
                        row_t = tuple(sorted(rem + (e2,)))
                        M[plane_idx[row_t], col] += sgn
            E[p][q] = M

    I252 = np.eye(n, dtype=np.int64)
    C3 = sum(
        E[p][q] @ sum(E[q][r] @ E[r][p] for r in range(5))
        for p in range(5)
        for q in range(5)
    )
    P1_10 = (240 * I252 - C3) // 6
    P2_10 = (C3 - 180 * I252) // 6
    C3_div6 = C3 // 6

    all10 = set(range(10))
    Omega = np.zeros((n, n), dtype=np.int64)
    for i, p1 in enumerate(planes):
        p2 = tuple(sorted(all10 - set(p1)))
        j = plane_idx[p2]
        perm = list(p1) + list(p2)
        inv = sum(1 for a in range(10) for b in range(a + 1, 10) if perm[a] > perm[b])
        Omega[i, j] = 1 if inv % 2 == 0 else -1

    F = [[E[p][q] - (2 if p == q else 0) * I252 for q in range(5)] for p in range(5)]
    B_int = np.array([F[p][q] @ P1_10 for p in range(5) for q in range(5)], dtype=np.int64)
    D_int = np.array([Omega @ F[p][q] @ P2_10 for p in range(5) for q in range(5)], dtype=np.int64)
    F_mat = np.array([F[p][q] for p in range(5) for q in range(5)], dtype=np.int64)
    Y_mat = np.array([Omega @ F[p][q] @ C3_div6 for p in range(5) for q in range(5)], dtype=np.int64)
    swap_idx = np.array([q * 5 + p for p in range(5) for q in range(5)], dtype=np.int64)
    return {
        "edges": edges,
        "edge_idx": edge_idx,
        "planes": planes,
        "planes_arr": planes_arr,
        "B_int": B_int,
        "D_int": D_int,
        "F_mat": F_mat,
        "Y_mat": Y_mat,
        "swap_idx": swap_idx,
        "Omega": Omega,
        "C3_div6": C3_div6,
    }


def _sl5_on_wedge2(X: np.ndarray, edges: list, edge_idx: dict) -> np.ndarray:
    A = np.zeros((10, 10))
    for b_idx, (i, j) in enumerate(edges):
        for p in range(5):
            if p != j:
                sgn = 1 if p < j else -1
                a, b = (p, j) if p < j else (j, p)
                A[edge_idx[(a, b)], b_idx] += sgn * X[p, i]
            if p != i:
                sgn = 1 if i < p else -1
                a, b = (i, p) if i < p else (p, i)
                A[edge_idx[(a, b)], b_idx] += sgn * X[p, j]
    return A


def _det5_bareiss(M_in: list[list[int]]) -> int:
    M = [row[:] for row in M_in]
    sgn, prev = 1, 1
    for k in range(4):
        if M[k][k] == 0:
            sw = False
            for r in range(k + 1, 5):
                if M[r][k] != 0:
                    M[k], M[r] = M[r], M[k]
                    sgn = -sgn
                    sw = True
                    break
            if not sw:
                return 0
        piv = M[k][k]
        for r in range(k + 1, 5):
            for c in range(k + 1, 5):
                M[r][c] = (M[r][c] * piv - M[r][k] * M[k][c]) // prev
        prev = piv
    return sgn * M[4][4]


def p16_a_global_grassmann_stress(ctx: dict) -> dict:
    edges = ctx["edges"]
    edge_idx = ctx["edge_idx"]
    planes = ctx["planes"]
    planes_arr = ctx["planes_arr"]
    B_flt = ctx["B_int"].astype(float) / 10.0
    D_flt = ctx["D_int"].astype(float) / 10.0
    swap_idx = ctx["swap_idx"]

    def eval_only(Wn: np.ndarray):
        w = np.linalg.det(Wn[:, planes_arr].transpose(1, 0, 2))
        Bw = B_flt @ w
        Dw = D_flt @ w
        T = Bw @ Dw.T
        Ts = T[np.ix_(swap_idx, swap_idx)]
        j4 = 1.25 * float(np.sum(T * Ts))
        n2 = float(np.dot(w, w))
        return j4 / (n2 * n2), w, Bw, Dw, Ts, n2

    def grad_25(Wn: np.ndarray, w: np.ndarray, Bw: np.ndarray, Dw: np.ndarray, Ts: np.ndarray, n2: float, rat: float):
        gw = 2.5 * (np.einsum("aij,ai->j", B_flt, Ts @ Dw) + np.einsum("bij,bi->j", D_flt, Ts.T @ Bw))
        g_ratio_w = (gw * n2 - 4.0 * (rat * n2 * n2) * w) / (n2 ** 3)
        _, _, Vt = np.linalg.svd(Wn, full_matrices=True)
        N = Vt[5:, :]
        base = Wn[:, planes_arr].transpose(1, 0, 2)
        N_sub = N[:, planes_arr].transpose(1, 0, 2)
        T5 = np.broadcast_to(base, (5, 5, 252, 5, 5)).copy()
        for r in range(5):
            for s in range(5):
                T5[r, s, :, r, :] = N_sub[:, s, :]
        dw = np.linalg.det(T5)
        return dw @ g_ratio_w, N

    def opt_gr_fast(W_init: np.ndarray, sign: float, maxiter: int = 40):
        Q, _ = np.linalg.qr(W_init.T)
        W = Q.T
        rat, w, Bw, Dw, Ts, n2 = eval_only(W)
        f = sign * rat
        G, N = grad_25(W, w, Bw, Dw, Ts, n2, rat)
        g_amb = (sign * G) @ N
        d_amb = g_amb.copy()
        alpha0 = 0.25
        for it in range(maxiter):
            gn2 = float(np.sum(g_amb * g_amb))
            if gn2 < 1e-18:
                break
            d_hor = d_amb - (d_amb @ W.T) @ W
            slope = float(np.sum(g_amb * d_hor))
            if slope <= 1e-14 * math.sqrt(gn2):
                d_hor = g_amb
                slope = gn2
            dn = math.sqrt(float(np.sum(d_hor * d_hor)))
            if dn < 1e-14:
                break
            d_unit = d_hor / dn
            slope_u = slope / dn
            alpha = min(0.8, max(1e-3, alpha0 * (math.sqrt(gn2) if it == 0 else 1.0)))
            if alpha0 > 0.8:
                alpha = 0.5
            acc = False
            step = alpha
            for _ in range(10):
                Qc, _ = np.linalg.qr((W + step * d_unit).T)
                Wc = Qc.T
                rat_c, wc, Bwc, Dwc, Tsc, n2c = eval_only(Wc)
                fc = sign * rat_c
                if fc >= f + 1e-4 * step * slope_u:
                    Gc, Nc = grad_25(Wc, wc, Bwc, Dwc, Tsc, n2c, rat_c)
                    g_new = (sign * Gc) @ Nc
                    g_old_proj = g_amb - (g_amb @ Wc.T) @ Wc
                    beta = max(0.0, float(np.sum(g_new * (g_new - g_old_proj))) / (gn2 + 1e-30))
                    if it % 10 == 9:
                        beta = 0.0
                    d_amb = g_new + beta * (d_unit - (d_unit @ Wc.T) @ Wc) * dn
                    alpha0 = min(0.8, step * 1.8)
                    W, f, g_amb = Wc, fc, g_new
                    acc = True
                    break
                step *= 0.4
            if not acc:
                if float(np.sum((d_amb - g_amb) ** 2)) > 1e-12:
                    d_amb = g_amb.copy()
                    alpha0 = 0.05
                else:
                    break
        return sign * f

    rng = np.random.default_rng(202616)
    c5_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
    W_C5 = np.zeros((5, 10))
    for r, e in enumerate(c5_edges):
        W_C5[r, edge_idx[e]] = 1.0

    # 520 multi-start optimizations: 260 MAX + 260 MIN across 4 diverse distributions
    all_max, all_min = [], []
    best_max, best_min = -1e9, 1e9
    for mode_sign in (1.0, -1.0):
        for s_idx in range(260):
            if s_idx < 140:
                W0 = rng.normal(size=(5, 10))
            elif s_idx < 185:
                W0 = W_C5 + rng.uniform(0.02, 0.7) * rng.normal(size=(5, 10))
            elif s_idx < 225:
                pl = planes[int(rng.integers(0, 252))]
                W0 = np.zeros((5, 10))
                for r, e in enumerate(pl):
                    W0[r, e] = 1.0
                W0 += rng.uniform(0.05, 0.8) * rng.normal(size=(5, 10))
            else:
                U, _ = np.linalg.qr(rng.normal(size=(5, 5)))
                V, _ = np.linalg.qr(rng.normal(size=(10, 10)))
                sv = np.geomspace(1.0, 1e-3, 5)
                W0 = (U * sv) @ V[:5, :]
            val = opt_gr_fast(W0, mode_sign, maxiter=40)
            if mode_sign > 0:
                all_max.append(val)
                best_max = max(best_max, val)
            else:
                all_min.append(val)
                best_min = min(best_min, val)

    assert len(all_max) == 260 and len(all_min) == 260
    assert abs(best_max - 1.0) < 1e-9
    assert abs(best_min - (-0.655098040283)) < 1e-8
    max_within_tol = sum(1 for v in all_max if abs(v - 1.0) < 1e-5)
    min_within_tol = sum(1 for v in all_min if abs(v - best_min) < 1e-5)
    assert max_within_tol == 260 and min_within_tol == 260

    # Kempf-Ness SL(5) gradient flows from 12 Haar random planes onto Klein curve W(t)
    sl5_orth = []
    for i in range(5):
        for j in range(5):
            if i != j:
                M = np.zeros((5, 5))
                M[i, j] = 1.0
                sl5_orth.append(M)
    for k in range(1, 5):
        M = np.zeros((5, 5))
        for d in range(k):
            M[d, d] = 1.0
        M[k, k] = -k
        sl5_orth.append(M / math.sqrt(k * (k + 1)))
    rho_orth = [_sl5_on_wedge2(X, edges, edge_idx) for X in sl5_orth]

    opp_pairs = [((0, 1), (2, 4)), ((1, 2), (0, 3)), ((2, 3), (1, 4)), ((3, 4), (0, 2)), ((0, 4), (1, 3))]
    P_opp = np.zeros((5, 10))
    for r, (_, eo) in enumerate(opp_pairs):
        P_opp[r, edge_idx[eo]] = 1.0

    # Dense grid along Klein slice for exact curve matching
    ts = np.linspace(-3.0, 3.0, 1201)
    curve_pts = []
    for tv in ts:
        Wc = W_C5 + float(tv) * P_opp
        Qc, _ = np.linalg.qr(Wc.T)
        Wcn = Qc.T
        wc = np.linalg.det(Wcn[:, planes_arr].transpose(1, 0, 2))
        Tc = (B_flt @ wc) @ (D_flt @ wc).T
        j4c = 1.25 * float(np.sum(Tc * Tc[np.ix_(swap_idx, swap_idx)]))
        tfc = 1.25 * float(np.sum(Tc * Tc))
        curve_pts.append((float(tv), j4c, tfc))

    kn_converged = 0
    kn_max_curve_dist = 0.0
    kn_samples = []
    for k in range(12):
        Q, _ = np.linalg.qr(rng.normal(size=(10, 5)))
        W = Q.T
        mu_norm = 1.0
        for _ in range(150):
            PW = W.T @ W
            mu_coords = [np.trace(PW @ R) for R in rho_orth]
            mu_norm = float(np.linalg.norm(mu_coords))
            if mu_norm < 1e-10:
                break
            X_mu = sum(c * X for c, X in zip(mu_coords, sl5_orth))
            Xsym = 0.5 * (X_mu + X_mu.T)
            ev, V = np.linalg.eigh(Xsym)
            g5 = (V * np.exp(-0.2 * ev)) @ V.T
            G10 = np.zeros((10, 10))
            for jj, (u, v) in enumerate(edges):
                for ii, (a, b) in enumerate(edges):
                    G10[ii, jj] = g5[a, u] * g5[b, v] - g5[a, v] * g5[b, u]
            Qc, _ = np.linalg.qr((W @ G10.T).T)
            W = Qc.T
        w = np.linalg.det(W[:, planes_arr].transpose(1, 0, 2))
        T = (B_flt @ w) @ (D_flt @ w).T
        j4_val = 1.25 * float(np.sum(T * T[np.ix_(swap_idx, swap_idx)]))
        tf_val = 1.25 * float(np.sum(T * T))
        assert -0.6551 <= j4_val <= 1.000001
        if mu_norm < 1e-6:
            kn_converged += 1
            best = min(curve_pts, key=lambda p: (p[1] - j4_val) ** 2 + (p[2] - tf_val) ** 2)
            dist = math.sqrt((best[1] - j4_val) ** 2 + (best[2] - tf_val) ** 2)
            kn_max_curve_dist = max(kn_max_curve_dist, dist)
            kn_samples.append({
                "idx": k,
                "mu_norm": float(f"{mu_norm:.2e}"),
                "J4_over_norm4": round(j4_val, 8),
                "125_TF_sq": round(tf_val, 6),
                "matched_slice_t": round(best[0], 3),
                "curve_dist": float(f"{dist:.2e}"),
            })
    assert kn_converged >= 5 and kn_max_curve_dist < 5e-3

    return {
        "total_multistart_runs": 520,
        "max_starts": 260,
        "min_starts": 260,
        "global_max_J4_over_norm4": float(f"{best_max:.12f}"),
        "max_excess_above_one": float(f"{best_max - 1.0:.3e}"),
        "max_starts_at_one": max_within_tol,
        "global_min_J4_over_norm4": float(f"{best_min:.12f}"),
        "min_starts_at_global_min": min_within_tol,
        "kempf_ness_flows_tested": 12,
        "kempf_ness_tight_mu_lt_1e6": kn_converged,
        "kempf_ness_max_klein_curve_dist": float(f"{kn_max_curve_dist:.3e}"),
        "kempf_ness_samples": kn_samples[:5],
    }


def p16_b_hessian_and_klein_luna_slice(ctx: dict) -> dict:
    edges = ctx["edges"]
    edge_idx = ctx["edge_idx"]
    planes_arr = ctx["planes_arr"]
    F_mat = ctx["F_mat"]
    Y_mat = ctx["Y_mat"]
    swap_idx = ctx["swap_idx"]

    c5_list = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
    c5_star = [(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)]
    c5_idx = [edge_idx[e] for e in c5_list]
    c5s_idx = [edge_idx[e] for e in c5_star]
    opp_pairs = [((0, 1), (2, 4)), ((1, 2), (0, 3)), ((2, 3), (1, 4)), ((3, 4), (0, 2)), ((0, 4), (1, 3))]

    W_C5 = np.zeros((5, 10), dtype=np.int64)
    for r, col in enumerate(c5_idx):
        W_C5[r, col] = 1
    w0 = np.round(np.linalg.det(W_C5[:, planes_arr].transpose(1, 0, 2))).astype(np.int64)

    tang_vecs = [(r, s) for r in range(5) for s in range(5)]
    A_vecs = []
    for r, s in tang_vecs:
        Wp = W_C5.copy()
        Wp[r, c5_idx[r]] = 0
        Wp[r, c5s_idx[s]] = 1
        A_vecs.append(np.round(np.linalg.det(Wp[:, planes_arr].transpose(1, 0, 2))).astype(np.int64))

    def K_bilin(u, v):
        return (F_mat @ u).astype(object) @ (Y_mat @ v).astype(object).T

    def pair_K(U, V):
        return sum(
            int(U[a, b]) * int(V[int(swap_idx[a]), int(swap_idx[b])])
            for a in range(25)
            for b in range(25)
        )

    K00 = K_bilin(w0, w0)
    assert pair_K(K00, K00) == 80
    K0_Ai = [K_bilin(w0, A_vecs[i]) + K_bilin(A_vecs[i], w0) for i in range(25)]
    KA_A = [[K_bilin(A_vecs[i], A_vecs[j]) + K_bilin(A_vecs[j], A_vecs[i]) for j in range(25)] for i in range(25)]

    H_exact = np.zeros((25, 25), dtype=int)
    for i in range(25):
        c_ii = pair_K(K0_Ai[i], K0_Ai[i]) + 2 * pair_K(K00, K_bilin(A_vecs[i], A_vecs[i]))
        assert c_ii % 80 == 0
        H_exact[i, i] = 2 * (c_ii // 80 - 2)
        for j in range(i + 1, 25):
            ri, si = tang_vecs[i]
            rj, sj = tang_vecs[j]
            if ri == rj:
                bij = np.zeros(252, dtype=np.int64)
            else:
                Wp = W_C5.copy()
                Wp[ri, c5_idx[ri]] = 0
                Wp[ri, c5s_idx[si]] = 1
                Wp[rj, c5_idx[rj]] = 0
                Wp[rj, c5s_idx[sj]] = 1
                bij = np.round(np.linalg.det(Wp[:, planes_arr].transpose(1, 0, 2))).astype(np.int64)
            assert int(w0 @ bij) == 0 and int(A_vecs[i] @ A_vecs[j]) == 0
            K0_B = K_bilin(w0, bij) + K_bilin(bij, w0)
            c_ij = 2 * pair_K(K0_Ai[i], K0_Ai[j]) + 2 * pair_K(K00, KA_A[i][j] + K0_B)
            assert c_ij % 80 == 0
            H_exact[i, j] = H_exact[j, i] = c_ij // 80

    assert np.array_equal(H_exact, H_exact.T)
    assert set(int(x) for x in H_exact.ravel()) == {-4, 0}
    assert int(np.trace(H_exact)) == -100
    assert int(np.sum(H_exact * H_exact)) == 720
    hevals = np.round(np.linalg.eigvalsh(H_exact.astype(float))).astype(int).tolist()
    assert hevals.count(-8) == 10 and hevals.count(-4) == 5 and hevals.count(0) == 10

    # Verify exact 5D Luna slice formula H_icos(s) and ||w||^2 = prod(1+t_k^2)
    slice_tuples = [
        (0, 0, 0, 0, 0),
        (1, 1, 1, 1, 1),
        (-1, -1, 1, 1, 1),
        (2, 1, 1, 1, 1),
        (2, -1, 1, 1, 1),
        (2, 2, 2, 2, 2),
        (-2, -2, -2, -2, -2),
        (2, -1, 3, 1, -1),
    ]
    slice_checks = []
    for vec in slice_tuples:
        W = np.zeros((5, 10), dtype=np.int64)
        for r, (e, eo) in enumerate(opp_pairs):
            W[r, edge_idx[e]] = 1
            W[r, edge_idx[eo]] = vec[r]
        w = np.round(np.linalg.det(W[:, planes_arr].transpose(1, 0, 2))).astype(np.int64)
        n2_obs = int(np.sum(w.astype(object) * w.astype(object)))
        n2_exp = math.prod(1 + v * v for v in vec)
        assert n2_obs == n2_exp
        Kmat = K_bilin(w, w)
        val80 = pair_K(Kmat, Kmat)
        assert val80 % 80 == 0
        j4_obs = val80 // 80
        s = math.prod(vec)
        j4_icos = 1 - 228 * s + 494 * (s ** 2) + 228 * (s ** 3) + (s ** 4)
        assert j4_obs == j4_icos
        slice_checks.append({
            "t_vec": list(vec),
            "s_prod": s,
            "J4_exact": j4_obs,
            "norm_sq": n2_obs,
        })

    # Verify moment map polynomial vanishes identically along W(t) = W_C5 + t P_opp
    P_opp = np.zeros((5, 10))
    for r, (_, eo) in enumerate(opp_pairs):
        P_opp[r, edge_idx[eo]] = 1.0
    sl5_orth = []
    for i in range(5):
        for j in range(5):
            if i != j:
                M = np.zeros((5, 5))
                M[i, j] = 1.0
                sl5_orth.append(M)
    for k in range(1, 5):
        M = np.zeros((5, 5))
        for d in range(k):
            M[d, d] = 1.0
        M[k, k] = -k
        sl5_orth.append(M / math.sqrt(k * (k + 1)))
    rho_orth = [_sl5_on_wedge2(X, edges, edge_idx) for X in sl5_orth]

    W0f = W_C5.astype(float)
    PW0 = W0f.T @ W0f
    PW1 = P_opp.T @ P_opp
    PWc = W0f.T @ P_opp + P_opp.T @ W0f
    mu_c0 = max(abs(float(np.trace(PW0 @ R))) for R in rho_orth)
    mu_c1 = max(abs(float(np.trace(PWc @ R))) for R in rho_orth)
    mu_c2 = max(abs(float(np.trace(PW1 @ R))) for R in rho_orth)
    assert mu_c0 < 1e-14 and mu_c1 < 1e-14 and mu_c2 < 1e-14

    # Exact slice critical points and equianharmonic j=0 real roots
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    p_j4 = [0] * 21
    p_j4[0], p_j4[5], p_j4[10], p_j4[15], p_j4[20] = 1, -228, 494, 228, 1
    dP = [i * p_j4[i] for i in range(1, 21)] + [0]
    crit = [0] * 22
    for i in range(20):
        crit[i] += dP[i]
        crit[i + 2] += dP[i]
    for i in range(21):
        if i + 1 < 22:
            crit[i + 1] -= 20 * p_j4[i]
    rc = np.roots(crit[::-1])
    real_crit = sorted(float(z.real) for z in rc if abs(z.imag) < 1e-8)
    crit_summary = []
    for tv in real_crit:
        sv = tv ** 5
        fv = (1.0 - 228 * sv + 494 * sv * sv + 228 * (sv ** 3) + (sv ** 4)) / ((1.0 + tv * tv) ** 10)
        crit_summary.append({"t": round(tv, 12), "ratio": round(fv, 12)})
    assert len(real_crit) == 7
    assert abs(crit_summary[0]["ratio"] - (-0.655098040283)) < 1e-10
    assert abs(crit_summary[1]["t"] - (-1.0 / phi)) < 1e-10
    assert abs(crit_summary[5]["t"] - phi) < 1e-10

    equi_roots = []
    for u in [-114.0 + 50.0 * math.sqrt(5.0), -114.0 - 50.0 * math.sqrt(5.0)]:
        for sgn in (1.0, -1.0):
            sr = 0.5 * (u + sgn * math.sqrt(u * u + 4.0))
            tr = math.copysign(abs(sr) ** 0.2, sr)
            s5 = tr ** 5
            jval = 1.0 - 228 * s5 + 494 * s5 * s5 + 228 * (s5 ** 3) + (s5 ** 4)
            assert abs(jval) / ((1.0 + tr * tr) ** 10) < 1e-12
            equi_roots.append({"s": round(sr, 8), "t": round(tr, 8)})

    return {
        "hessian_entries_set": [-4, 0],
        "hessian_trace": -100,
        "hessian_frob_sq": 720,
        "hessian_eigvals_mults": {"-8": 10, "-4": 5, "0": 10},
        "so5_orbit_kernel_dim": 10,
        "luna_slice_5d_verified": slice_checks,
        "moment_map_poly_coeffs_max_abs": [
            float(f"{mu_c0:.2e}"),
            float(f"{mu_c1:.2e}"),
            float(f"{mu_c2:.2e}"),
        ],
        "slice_critical_points": crit_summary,
        "equianharmonic_j0_stable_roots": equi_roots,
    }


def p16_c_denom80_and_integrality(ctx: dict) -> dict:
    edges = ctx["edges"]
    edge_idx = ctx["edge_idx"]
    planes = ctx["planes"]
    planes_arr = ctx["planes_arr"]
    B_int = ctx["B_int"]
    D_int = ctx["D_int"]
    F_mat = ctx["F_mat"]
    Y_mat = ctx["Y_mat"]
    swap_idx = ctx["swap_idx"]
    B_flt = B_int.astype(float) / 10.0
    D_flt = D_int.astype(float) / 10.0

    # 1. Verify exact identity T_orig = 10 * K_int (8000 -> 80) and K_int = K_int^T on Gr(5, 10)
    rng = np.random.default_rng(16003)
    max_TK_diff = 0
    max_Ksym_diff = 0
    for _ in range(25):
        Wi = rng.integers(-2, 3, size=(5, 10), dtype=np.int64)
        w = np.round(np.linalg.det(Wi[:, planes_arr].transpose(1, 0, 2))).astype(np.int64)
        T_orig = (B_int @ w).astype(object) @ (D_int @ w).astype(object).T
        K = (F_mat @ w).astype(object) @ (Y_mat @ w).astype(object).T
        max_TK_diff = max(max_TK_diff, int(np.max(np.abs(T_orig - 10 * K))))
        max_Ksym_diff = max(max_Ksym_diff, int(np.max(np.abs(K - K.T))))
    assert max_TK_diff == 0 and max_Ksym_diff == 0

    # 2. Subspace dimension of T(omega_W) in R^625: 275 on Gr(5,10) vs 324 on R^252
    gr_samples, arb_samples = [], []
    for _ in range(450):
        Wm = rng.normal(size=(5, 10))
        wm = np.linalg.det(Wm[:, planes_arr].transpose(1, 0, 2))
        gr_samples.append(((B_flt @ wm) @ (D_flt @ wm).T).ravel())
        wa = rng.normal(size=252)
        arb_samples.append(((B_flt @ wa) @ (D_flt @ wa).T).ravel())
    _, Sg, _ = np.linalg.svd(np.stack(gr_samples), full_matrices=False)
    _, Sa, _ = np.linalg.svd(np.stack(arb_samples), full_matrices=False)
    dim_T_gr = int(np.sum(Sg > 1e-8 * Sg[0]))
    dim_T_arb = int(np.sum(Sa > 1e-8 * Sa[0]))
    assert dim_T_gr == 275 and dim_T_arb == 324

    # 3. Spectral pairing of T @ P_swap on Haar Gr(5,10): det(xI - A) = x * Q_6(x^2)^2 (odd traces = 0)
    P_swap = np.eye(25, dtype=float)[swap_idx]
    max_odd_trace_err = 0.0
    max_paired_eig_err = 0.0
    for _ in range(8):
        Q, _ = np.linalg.qr(rng.normal(size=(10, 5)))
        wm = np.linalg.det(Q.T[:, planes_arr].transpose(1, 0, 2))
        T = (B_flt @ wm) @ (D_flt @ wm).T
        A = T @ P_swap
        for kpow in (1, 3, 5):
            max_odd_trace_err = max(max_odd_trace_err, abs(float(np.trace(np.linalg.matrix_power(A, kpow)))))
        evs = sorted(np.linalg.eigvals(A), key=lambda z: (round(z.real, 6), round(z.imag, 6)))
        # Remove the unique 0 eigenvalue closest to 0, remaining 24 come in consecutive pairs!
        zero_idx = min(range(25), key=lambda idx: abs(evs[idx]))
        rem = [evs[idx] for idx in range(25) if idx != zero_idx]
        for idx in range(0, 24, 2):
            max_paired_eig_err = max(max_paired_eig_err, abs(rem[idx] - rem[idx + 1]))
    assert max_odd_trace_err < 1e-11 and max_paired_eig_err < 1e-9

    # 4. Adversarial Integrality Stress Test (2,000 dense [-5, 5] + 100 Bareiss + 252 coord + 5 Z[i])
    F_obj = F_mat.astype(object)
    Y_obj = Y_mat.astype(object)

    def eval_K80_nz(w_vec) -> tuple[int, int, int]:
        # Returns (val80, gcd_K_mod2, norm2) using sparse nz indices!
        nz = [i for i, x in enumerate(w_vec) if x != 0]
        if not nz:
            return 0, 0, 0
        w_nz = np.array([w_vec[i] for i in nz], dtype=object)
        K = (F_obj[:, :, nz] @ w_nz) @ (Y_obj[:, :, nz] @ w_nz).T
        k_odd = 0
        val80 = 0
        for a in range(25):
            sa = int(swap_idx[a])
            for b in range(25):
                kab = int(K[a, b])
                if kab & 1:
                    k_odd += 1
                sb = int(swap_idx[b])
                val80 += kab * int(K[sa, sb])
        n2 = sum(int(x) * int(x) for x in w_nz)
        return val80, k_odd, n2

    # (a) All 252 coordinate planes
    coord_unit, coord_zero = 0, 0
    for i in range(252):
        ev = [0] * 252
        ev[i] = 1
        val80, k_odd, _ = eval_K80_nz(ev)
        assert k_odd == 0 and val80 in (0, 80)
        if val80 == 80:
            coord_unit += 1
        else:
            coord_zero += 1
    assert coord_unit == 12 and coord_zero == 240

    # (b) 2,000 dense [-5, 5] integer 5x10 matrices (fast vectorized det + exact float-round check)
    max_round_err = 0.0
    max_dense_ratio = 0.0
    min_dense_ratio = 0.0
    dense_nonzero = 0
    t_int0 = time.time()
    # Batch 2000 matrices det via numpy: shape (2000, 252, 5, 5)
    Wi_batch = rng.integers(-5, 6, size=(2000, 5, 10), dtype=np.int64)
    det_flt = np.linalg.det(Wi_batch[:, :, planes_arr].transpose(0, 2, 1, 3))  # (2000, 252)
    det_int = np.round(det_flt).astype(np.int64)
    max_round_err = float(np.max(np.abs(det_flt - det_int)))
    assert max_round_err < 1e-7
    for idx in range(2000):
        w_vec = det_int[idx]
        Bw = (F_mat @ w_vec).astype(object)
        Yw = (Y_mat @ w_vec).astype(object)
        K = Bw @ Yw.T
        val80 = 0
        # Check exact divisibility by 2 and 80 in arbitrary-precision Python ints:
        K_mod2 = np.array([[int(K[a, b]) & 1 for b in range(25)] for a in range(25)])
        assert int(np.max(K_mod2)) == 0
        for a in range(25):
            sa = int(swap_idx[a])
            for b in range(25):
                sb = int(swap_idx[b])
                val80 += int(K[a, b]) * int(K[sa, sb])
        assert val80 % 80 == 0, f"Fractional J4 at dense {idx}: 80*J4={val80}"
        if val80 != 0:
            dense_nonzero += 1
            j4_v = val80 // 80
            n2 = sum(int(x) * int(x) for x in w_vec)
            rat = j4_v / (n2 * n2)
            max_dense_ratio = max(max_dense_ratio, rat)
            min_dense_ratio = min(min_dense_ratio, rat)
            assert abs(rat) <= 1.0 + 1e-12

    # (c) 100 exact Bareiss checks on larger/sparse/skew [-20, 20] matrices
    bareiss_nonzero = 0
    for k in range(100):
        if k < 50:
            Wi = rng.integers(-20, 21, size=(5, 10), dtype=np.int64)
        else:
            # sparse skewed or near-unimodular matrices
            Wi = rng.integers(-15, 16, size=(5, 10), dtype=np.int64)
            mask = rng.random((5, 10)) < 0.45
            Wi[mask] = 0
        w_ex = [_det5_bareiss([[int(Wi[r, c]) for c in cols] for r in range(5)]) for cols in planes]
        val80, k_odd, n2 = eval_K80_nz(w_ex)
        assert k_odd == 0 and val80 % 80 == 0
        if val80 != 0:
            bareiss_nonzero += 1
            assert abs(val80 // 80) <= n2 * n2

    # (d) 5 Gaussian-integer Z[i]^{5x10} matrices via exact permutation det5
    perms5 = [(p, 1 if sum(1 for ii in range(5) for jj in range(ii + 1, 5) if p[ii] > p[jj]) % 2 == 0 else -1)
              for p in itertools.permutations(range(5))]

    def det5_c(M):
        s = 0j
        for p, sgn in perms5:
            prod = sgn
            for r in range(5):
                prod *= M[r][p[r]]
            s += prod
        return s

    zi_passed = 0
    for _ in range(5):
        ReW = rng.integers(-1, 2, size=(5, 10))
        ImW = rng.integers(-1, 2, size=(5, 10))
        Wc = [[complex(int(ReW[r, c]), int(ImW[r, c])) for c in range(10)] for r in range(5)]
        wc = np.array([det5_c([[Wc[r][c] for c in cols] for r in range(5)]) for cols in planes], dtype=object)
        K = (F_obj @ wc) @ (Y_obj @ wc).T
        val80 = sum(K[a, b] * K[int(swap_idx[a]), int(swap_idx[b])] for a in range(25) for b in range(25))
        re80, im80 = int(round(val80.real)), int(round(val80.imag))
        assert re80 % 80 == 0 and im80 % 80 == 0
        zi_passed += 1

    # (e) 100 F_2 rank-5 parity audit of K_{ab}(omega_W) mod 2 == 0
    def det_f2(M):
        A = M.copy()
        for k in range(5):
            piv = -1
            for r in range(k, 5):
                if A[r, k] & 1:
                    piv = r
                    break
            if piv == -1:
                return 0
            if piv != k:
                A[[k, piv]] = A[[piv, k]]
            for r in range(k + 1, 5):
                if A[r, k] & 1:
                    A[r] ^= A[k]
        return 1

    for _ in range(100):
        Wf2 = rng.integers(0, 2, size=(5, 10), dtype=np.int64)
        w2 = np.array([det_f2(Wf2[:, cols]) for cols in planes], dtype=np.int64)
        X2 = (F_mat @ w2) % 2
        Y2 = (Y_mat @ w2) % 2
        assert int(np.max((X2 @ Y2.T) % 2)) == 0

    return {
        "denom_reduction_8000_to_80_max_diff": max_TK_diff,
        "K_symmetric_max_diff": max_Ksym_diff,
        "dim_T_span_Gr5_10": dim_T_gr,
        "dim_T_span_R252": dim_T_arb,
        "spectral_odd_trace_max_err": float(f"{max_odd_trace_err:.2e}"),
        "spectral_double_pair_max_err": float(f"{max_paired_eig_err:.2e}"),
        "coord_planes_C5_unit": coord_unit,
        "coord_planes_zero": coord_zero,
        "dense_int_planes_checked": 2000,
        "dense_int_nonzero": dense_nonzero,
        "dense_int_max_det_round_err": float(f"{max_round_err:.2e}"),
        "dense_int_min_J4_over_norm4": round(min_dense_ratio, 6),
        "dense_int_max_J4_over_norm4": round(max_dense_ratio, 6),
        "bareiss_skew_int_checked": 100,
        "bareiss_nonzero": bareiss_nonzero,
        "gaussian_int_Z_i_checked": zi_passed,
        "f2_parity_checks": 100,
        "total_integral_checks": 252 + 2000 + 100 + 5,
        "fractional_exceptions": 0,
        "elapsed_int_audit_s": round(time.time() - t_int0, 2),
        "conditional_andre_k5_excess_if_unit_bound": 0.0,
        "unconditional_global_k5_excess_bead136": round(math.log(275.0 / 4.0) / 20.0, 6),
        "gaudron_remond_excess": round(0.5 * math.log(2.0), 6),
    }


def p16_d_all_33_lean_and_clean() -> dict:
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
    formal_math_clean = (gm.returncode == 0 and gm.stdout.strip() == "")
    assert len(certs) == 33, f"Expected 33 certs, got {len(certs)}"
    assert all_pass and formal_math_clean

    return {
        "total_certs": len(certs),
        "all_passed": all_pass,
        "formal_math_clean": formal_math_clean,
        "total_compile_s": round(tot_sec, 3),
        "max_rss_mb": round(max_rss, 1),
        "certs": certs,
    }


def main():
    t0 = time.time()
    ctx = _build_w5_w2_operators()
    payload = {
        "P16_A_global_grassmann_stress": p16_a_global_grassmann_stress(ctx),
        "P16_B_hessian_and_klein_luna_slice": p16_b_hessian_and_klein_luna_slice(ctx),
        "P16_C_denom80_and_integrality": p16_c_denom80_and_integrality(ctx),
        "P16_D_all_33_lean_and_clean": p16_d_all_33_lean_and_clean(),
        "elapsed_sec": round(time.time() - t0, 2),
    }
    out = MALA / "results/phase16_j4_grassmann.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(payload, indent=2))
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
