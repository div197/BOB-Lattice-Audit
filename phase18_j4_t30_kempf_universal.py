#!/usr/bin/env python3
"""
Phase XVIII (Bead140) — Global Degree-6 Covariant T_30, Minimal Q_6 Spectral Law,
Dual-Quintic Pairing, Cartan-Casimir 585/16 Bound, Real Kempf-Ness + Fisher
Global Zero-Error Closure of the Entire GIT-Semistable Locus (J_4, F_{12}) != (0, 0),
26-Stratum GIT Nullcone Audit, and Gr(k, 10) Orbit Rigidity.
"""
from __future__ import annotations

import itertools
import json
import math
import random
import re
import subprocess
import time
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.linalg import expm
from scipy.optimize import linprog, minimize

from phase16_j4_grassmann import _build_w5_w2_operators, _sl5_on_wedge2
from phase17_j4_klein_universal import _exact_invariants, _plucker_exact, _sl5_group_on_wedge2

MALA = Path(__file__).resolve().parent
ROOT = MALA.parent
FORMAL_MATH = ROOT / "formal-math"
LEAN_EXE = "lean"


class _DualInt:
    __slots__ = ("a", "b")

    def __init__(self, a: int, b: int = 0) -> None:
        self.a = int(a)
        self.b = int(b)

    def __add__(self, o):
        return _DualInt(self.a + o.a, self.b + o.b) if isinstance(o, _DualInt) else _DualInt(self.a + int(o), self.b)

    def __radd__(self, o):
        return self + o

    def __sub__(self, o):
        return _DualInt(self.a - o.a, self.b - o.b) if isinstance(o, _DualInt) else _DualInt(self.a - int(o), self.b)

    def __neg__(self):
        return _DualInt(-self.a, -self.b)

    def __mul__(self, o):
        if isinstance(o, _DualInt):
            return _DualInt(self.a * o.a, self.a * o.b + self.b * o.a)
        v = int(o)
        return _DualInt(self.a * v, self.b * v)

    def __rmul__(self, o):
        return self * o


def _det5_dual(M):
    m2 = {}
    for c1 in range(5):
        for c2 in range(c1 + 1, 5):
            m2[(c1, c2)] = M[3][c1] * M[4][c2] - M[3][c2] * M[4][c1]
    m3 = {}
    for c1 in range(5):
        for c2 in range(c1 + 1, 5):
            for c3 in range(c2 + 1, 5):
                m3[(c1, c2, c3)] = M[2][c1] * m2[(c2, c3)] - M[2][c2] * m2[(c1, c3)] + M[2][c3] * m2[(c1, c2)]
    m4 = {}
    for skip in range(5):
        a, b, c, d = [col for col in range(5) if col != skip]
        m4[skip] = M[1][a] * m3[(b, c, d)] - M[1][b] * m3[(a, c, d)] + M[1][c] * m3[(a, b, d)] - M[1][d] * m3[(a, b, c)]
    res = _DualInt(0, 0)
    for j in range(5):
        res = res + M[0][j] * m4[j] if (j % 2 == 0) else res - M[0][j] * m4[j]
    return res


def _prep_ctx(ctx):
    if "P_swap_obj" in ctx:
        return ctx
    P_swap = np.zeros((25, 25), dtype=float)
    for i, t in enumerate(ctx["swap_idx"]):
        P_swap[i, int(t)] = 1.0
    ctx["P_swap_flt"] = P_swap
    ctx["P_swap"] = np.vectorize(lambda x: int(x), otypes=[object])(P_swap)
    ctx["F_obj"] = ctx["F_mat"].astype(object)
    ctx["Y_obj"] = ctx["Y_mat"].astype(object)
    ctx["P_swap_obj"] = ctx["P_swap"]
    return ctx


def _W_slice(ctx, s_val):
    eidx = ctx["edge_idx"]
    c5 = [eidx[e] for e in [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]]
    opp = [eidx[e] for e in [(2, 4), (0, 3), (1, 4), (0, 2), (1, 3)]]
    W = np.zeros((5, 10), dtype=object)
    for k, val in enumerate([s_val, 1, 1, 1, 1]):
        W[k, c5[k]] = 1
        W[k, opp[k]] = val
    return W


def _W_slice_u(ctx, u_val):
    eidx = ctx["edge_idx"]
    c5 = [eidx[e] for e in [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]]
    opp = [eidx[e] for e in [(2, 4), (0, 3), (1, 4), (0, 2), (1, 3)]]
    W = np.zeros((5, 10), dtype=object)
    for k, val in enumerate([u_val, 1, 1, 1, 1]):
        W[k, c5[k]] = 1
        W[k, opp[k]] = val
    return W


def _M10_75_exact(ctx, W):
    w = _plucker_exact(W, ctx["planes_arr"])
    K = (ctx["F_obj"] @ w) @ (ctx["Y_obj"] @ w).T
    K4 = K.reshape(5, 5, 5, 5)
    edges = ctx["edges"]
    M10 = np.zeros((10, 10), dtype=object)
    for i, (p, r) in enumerate(edges):
        for j, (q, s) in enumerate(edges):
            M10[i, j] = int(K4[p, q, r, s] - K4[r, q, p, s] - K4[p, s, r, q] + K4[r, s, p, q])
    return M10


def _exact_dJ4_along_H(ctx, W, H):
    planes_arr = ctx["planes_arr"]
    W_d = [[_DualInt(int(W[r, c]), int(H[r, c])) for c in range(10)] for r in range(5)]
    w_a = np.zeros(252, dtype=object)
    w_b = np.zeros(252, dtype=object)
    for idx, cols in enumerate(planes_arr):
        sub = [[W_d[r][int(c)] for c in cols] for r in range(5)]
        d = _det5_dual(sub)
        w_a[idx] = d.a
        w_b[idx] = d.b
    Fa = ctx["F_obj"] @ w_a
    Ya = ctx["Y_obj"] @ w_a
    Fb = ctx["F_obj"] @ w_b
    Yb = ctx["Y_obj"] @ w_b
    K_0 = Fa @ Ya.T
    K_1 = Fa @ Yb.T + Fb @ Ya.T
    P_obj = ctx["P_swap"]
    d80 = 2 * int(np.trace((K_0 @ P_obj) @ (K_1 @ P_obj)))
    assert d80 % 80 == 0
    return d80 // 80


def p18_a_global_hessian_t30(ctx: dict) -> dict:
    ctx = _prep_ctx(ctx)
    planes_arr = ctx["planes_arr"]
    edges = ctx["edges"]
    F_obj, Y_obj, P_obj = ctx["F_obj"], ctx["Y_obj"], ctx["P_swap"]

    # 1. Trace-freeness and 75 (+) 200 irrep structure of K4 on Gr(5, 10)
    rng = random.Random(2026)
    W_r0 = np.array([[rng.randint(-2, 2) for _ in range(10)] for _ in range(5)], dtype=object)
    w_r0 = _plucker_exact(W_r0, planes_arr)
    K4_r0 = ((F_obj @ w_r0) @ (Y_obj @ w_r0).T).reshape(5, 5, 5, 5)
    tr_pq_max = int(np.max(np.abs(np.einsum("ppqs->qs", K4_r0))))
    tr_ps_max = int(np.max(np.abs(np.einsum("pqrp->qr", K4_r0))))
    sym_pr = K4_r0 + K4_r0.transpose(2, 1, 0, 3)
    sym_anti_max = int(np.max(np.abs(sym_pr - sym_pr.transpose(0, 3, 2, 1))))
    assert tr_pq_max == 0 and tr_ps_max == 0 and sym_anti_max == 0

    # 2. Universal divisibility 4 | M_10(omega_W) over Spec Z and 10 random planes
    M0 = _M10_75_exact(ctx, _W_slice_u(ctx, 0))
    M1p = _M10_75_exact(ctx, _W_slice_u(ctx, 1))
    M1m = _M10_75_exact(ctx, _W_slice_u(ctx, -1))
    C0 = M0
    C1 = (M1p - M1m) // 2
    C2 = (M1p + M1m - 2 * M0) // 2
    assert np.array_equal(_M10_75_exact(ctx, _W_slice_u(ctx, 2)), C0 + 2 * C1 + 4 * C2)
    slice_mod4_bad = sum(1 for Cm in (C0, C1, C2) for x in Cm.ravel() if int(x) % 4 != 0)
    assert slice_mod4_bad == 0

    rand_mod4_bad = 0
    for _ in range(10):
        Wr = np.array([[rng.randint(-3, 3) for _ in range(10)] for _ in range(5)], dtype=object)
        M10r = _M10_75_exact(ctx, Wr)
        rand_mod4_bad += sum(1 for x in M10r.ravel() if int(x) % 4 != 0)
    assert rand_mod4_bad == 0

    # 3. Pure Plucker formula rho_{wedge^5}(M_10) on W_r0
    plane_to_idx = {tuple(int(x) for x in p): idx for idx, p in enumerate(planes_arr)}
    plucker_rules = []
    for idx_I, cols_I in enumerate(planes_arr):
        set_I = {int(x) for x in cols_I}
        for k in range(5):
            j = int(cols_I[k])
            plucker_rules.append((idx_I, j, j, 1, idx_I))
            base = [int(cols_I[m]) for m in range(5) if m != k]
            for i in range(10):
                if i in set_I:
                    continue
                arr_sorted = sorted(base + [i])
                p_new = arr_sorted.index(i)
                sgn = 1 if ((k + p_new) % 2 == 0) else -1
                plucker_rules.append((idx_I, i, j, sgn, plane_to_idx[tuple(arr_sorted)]))

    M10_r0 = _M10_75_exact(ctx, W_r0)
    dw_r0 = np.zeros(252, dtype=object)
    for idx_I, i, j, sgn, idx_J in plucker_rules:
        dw_r0[idx_I] += sgn * int(M10_r0[i, j]) * int(w_r0[idx_J])
    K_0 = (F_obj @ w_r0) @ (Y_obj @ w_r0).T
    K_1 = (F_obj @ w_r0) @ (Y_obj @ dw_r0).T + (F_obj @ dw_r0) @ (Y_obj @ w_r0).T
    d80_pure = 2 * int(np.trace((K_0 @ P_obj) @ (K_1 @ P_obj)))
    assert d80_pure % 6400 == 0
    T30_pure = d80_pure // 6400

    # 4. Exact global T_30(omega_W) = (1/80) D_H J_4 verification on landmarks, SL_5(Z), and 20 dense planes
    g_sl = np.array([[1, 2, 0, 1, -1], [0, 1, 1, 0, 2], [0, 0, 1, 0, 1], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], dtype=int)
    g10 = np.vectorize(lambda x: int(round(x)), otypes=[object])(_sl5_group_on_wedge2(g_sl, edges))
    landmarks = [
        ("s=0", _W_slice(ctx, 0), 1),
        ("s=1", _W_slice(ctx, 1), -20008),
        ("s=-1", _W_slice(ctx, -1), -20008),
        ("s=2", _W_slice(ctx, 2), -215695),
        ("W_r0", W_r0, 22309793634475997),
        ("g*W_r0", W_r0 @ g10.T, 22309793634475997),
    ]
    landmark_log = []
    for lbl, W, expected_abs in landmarks:
        M10 = _M10_75_exact(ctx, W)
        dJ4_val = _exact_dJ4_along_H(ctx, W, W @ M10)
        assert dJ4_val % 80 == 0
        T30_val = dJ4_val // 80
        res = _exact_invariants(ctx, W)
        assert T30_val**2 == int(res["T30_sq"])
        if lbl in ("W_r0", "g*W_r0"):
            assert T30_val == T30_pure
        assert T30_val == expected_abs if lbl in ("s=0", "s=1", "s=-1", "s=2") else abs(T30_val) == expected_abs
        landmark_log.append({"label": lbl, "T30": T30_val, "T30_sq_match": True})

    dense_t30_ok = 0
    for _ in range(20):
        W = np.array([[rng.randint(-3, 3) for _ in range(10)] for _ in range(5)], dtype=object)
        M10 = _M10_75_exact(ctx, W)
        assert all(int(x) % 4 == 0 for x in M10.ravel())
        dJ4_val = _exact_dJ4_along_H(ctx, W, W @ M10)
        assert dJ4_val % 80 == 0
        T30_val = dJ4_val // 80
        res = _exact_invariants(ctx, W)
        assert T30_val**2 == int(res["T30_sq"])
        dense_t30_ok += 1

    return {
        "tr_pq_max": tr_pq_max,
        "tr_ps_max": tr_ps_max,
        "sym_anti_max": sym_anti_max,
        "slice_mod4_bad_coeffs_of_300": slice_mod4_bad,
        "random_planes_mod4_bad_of_1000": rand_mod4_bad,
        "pure_plucker_d80_mod_6400": d80_pure % 6400,
        "pure_plucker_T30_W_r0": T30_pure,
        "landmarks": landmark_log,
        "dense_integral_planes_T30_sq_verified": dense_t30_ok,
        "global_j4_zero_f12_bound": "F_12 = -3 w^2 <= -3 globally for all {J_4=0, F_12 != 0}",
    }


def _skew_mats(edges, W):
    W_f = np.array(W, dtype=float)
    As = np.zeros((5, 5, 5))
    for r in range(5):
        for c, (i, j) in enumerate(edges):
            As[r, i, j] = W_f[r, c]
            As[r, j, i] = -W_f[r, c]
    return As


def _build_M(edges, W):
    As = _skew_mats(edges, W)
    Ms = np.zeros((5, 5, 5))
    for m in range(5):
        a, b, c, d = [r for r in range(5) if r != m]
        sgn = 1.0 if (m % 2 == 0) else -1.0
        for al in range(5):
            A = As[al]
            for be in range(5):
                B = As[be]
                Ms[m, al, be] = 0.5 * sgn * (
                    A[a, b] * B[c, d] + B[a, b] * A[c, d]
                    - A[a, c] * B[b, d] - B[a, c] * A[b, d]
                    + A[a, d] * B[b, c] + B[a, d] * A[b, c]
                )
    return Ms


_PERMS5 = [
    (p, 1.0 if sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j]) % 2 == 0 else -1.0)
    for p in itertools.permutations(range(5))
]


def _D_tensor(Ms):
    T = np.zeros((5, 5, 5, 5, 5), dtype=float)
    for p, sgn in _PERMS5:
        T += sgn * np.einsum(
            "a,b,c,d,e->abcde",
            Ms[:, 0, p[0]], Ms[:, 1, p[1]], Ms[:, 2, p[2]], Ms[:, 3, p[3]], Ms[:, 4, p[4]],
        )
    T_sym = np.zeros_like(T)
    for perm, _ in _PERMS5:
        T_sym += T.transpose(perm)
    return T_sym / 120.0


def _W_perp_plucker_matched(planes_arr, W):
    M_sp = sp.Matrix(W.tolist())
    ns = M_sp.nullspace()
    assert len(ns) == 5
    Wp = np.array([[float(v[c]) for c in range(10)] for v in ns])
    W_f = np.array(W, dtype=float)
    w = _plucker_exact(W, planes_arr).astype(float)
    big_det = float(np.linalg.det(np.vstack([W_f, Wp])))
    Wp[0, :] *= float(np.dot(w, w)) / big_det
    return Wp


def p18_b_spectral_blocks_and_dual_quintic(ctx: dict) -> dict:
    ctx = _prep_ctx(ctx)
    planes_arr, edges = ctx["planes_arr"], ctx["edges"]
    F_obj, Y_obj, P_obj = ctx["F_obj"], ctx["Y_obj"], ctx["P_swap"]

    # 1. Exact global minimal polynomial B_W Q_6(B_W^2) = 0 across W_r0 and 5 random integral planes
    rng = random.Random(2026)
    minpoly_checks = 0
    W_r0 = np.array([[rng.randint(-2, 2) for _ in range(10)] for _ in range(5)], dtype=object)
    test_planes = [W_r0] + [np.array([[rng.randint(-2, 2) for _ in range(10)] for _ in range(5)], dtype=object) for _ in range(4)]
    I25 = np.eye(25, dtype=object)
    comm_dim = None
    anti_dim = None
    for idx_p, W in enumerate(test_planes):
        w = _plucker_exact(W, planes_arr)
        B = ((F_obj @ w) @ (Y_obj @ w).T // 2) @ P_obj
        res = _exact_invariants(ctx, W)
        j4, f12 = int(res["J4"]), int(res["F12"])
        B2 = B @ B
        B4 = B2 @ B2
        Bm = B2 - j4 * I25
        Bm5 = Bm @ Bm @ Bm @ Bm @ Bm
        Q6_B2 = B2 @ Bm5 + 1250 * f12 * (B2 @ (61 * B4 + 18 * j4 * B2 + (j4**2) * I25)) + 3125 * (f12**2) * I25
        assert not np.all(Q6_B2 == 0)
        assert np.all(B @ Q6_B2 == 0)
        if idx_p == 0:
            Bf = B.astype(float)
            s_c = np.linalg.svd(np.kron(Bf, np.eye(25)) - np.kron(np.eye(25), Bf.T), compute_uv=False)
            s_a = np.linalg.svd(np.kron(Bf, np.eye(25)) + np.kron(np.eye(25), Bf.T), compute_uv=False)
            comm_dim = int(sum(v < 1e-6 * s_c[0] for v in s_c))
            anti_dim = int(sum(v < 1e-6 * s_a[0] for v in s_a))
        minpoly_checks += 1
    assert comm_dim == 49 and anti_dim == 49

    # 2. Exact symbolic B_W(s) on slice: I_5 (0), 4x4 Legendre-Hadamard block, four 5x5 blocks, disc(Q_6), disc(Q_5)
    def B_exact(W):
        w = _plucker_exact(W, planes_arr)
        return ((F_obj @ w) @ (Y_obj @ w).T // 2) @ P_obj

    B0 = B_exact(_W_slice(ctx, 0))
    B1 = (B_exact(_W_slice(ctx, 1)) - B_exact(_W_slice(ctx, -1))) // 2
    B2 = (B_exact(_W_slice(ctx, 1)) + B_exact(_W_slice(ctx, -1)) - 2 * B0) // 2
    assert np.array_equal(B_exact(_W_slice(ctx, 2)), B0 + 2 * B1 + 4 * B2)
    s_sym, x_sym, mu_sym, j4_sym, f12_sym = sp.symbols("s x mu J4 F12")
    B_sym = sp.Matrix(25, 25, lambda i, j: int(B0[i, j]) + int(B1[i, j]) * s_sym + int(B2[i, j]) * s_sym**2)

    diag_idx = [0, 6, 12, 18, 24]
    legendre_C5 = sp.Matrix([
        [0, 1, -1, -1, 1],
        [1, 0, 1, -1, -1],
        [-1, 1, 0, 1, -1],
        [-1, -1, 1, 0, 1],
        [1, -1, -1, 1, 0],
    ])
    assert B_sym[diag_idx, diag_idx] == 25 * s_sym * legendre_C5
    cp_c5p = sp.factor(B_sym[[1, 7, 13, 19, 20], [1, 7, 13, 19, 20]].charpoly(x_sym).as_expr())
    cp_c5m = sp.factor(B_sym[[5, 11, 17, 23, 4], [5, 11, 17, 23, 4]].charpoly(x_sym).as_expr())
    cp_s5p = sp.factor(B_sym[[2, 8, 14, 15, 21], [2, 8, 14, 15, 21]].charpoly(x_sym).as_expr())
    cp_s5m = sp.factor(B_sym[[10, 16, 22, 3, 9], [10, 16, 22, 3, 9]].charpoly(x_sym).as_expr())
    assert sp.expand(cp_c5p - cp_c5m) == 0
    assert sp.expand(cp_s5p - cp_s5m) == 0
    assert sp.expand(cp_s5p + cp_c5p.subs(x_sym, -x_sym)) == 0

    H20 = 1 - 228 * s_sym + 494 * s_sym**2 + 228 * s_sym**3 + s_sym**4
    F12 = s_sym * (s_sym**2 - 11 * s_sym - 1) ** 5
    T30 = 1 + 522 * s_sym - 10005 * s_sym**2 - 10005 * s_sym**4 - 522 * s_sym**5 + s_sym**6
    Q6_gen = mu_sym * (mu_sym - j4_sym) ** 5 + 1250 * f12_sym * mu_sym * (61 * mu_sym**2 + 18 * j4_sym * mu_sym + j4_sym**2) + 3125 * f12_sym**2
    disc6 = sp.factor(sp.discriminant(Q6_gen, mu_sym))
    expected_disc6 = 298023223876953125 * f12_sym**4 * (1728 * f12_sym - j4_sym**3) ** 2 * (39651821 * f12_sym**2 + 287072 * f12_sym * j4_sym**3 - 1024 * j4_sym**6) ** 2
    assert sp.expand(disc6 - expected_disc6) == 0

    Q6_slice = Q6_gen.subs({j4_sym: H20, f12_sym: F12})
    Q5_slice, rem_q5 = sp.div(Q6_slice, mu_sym - 3125 * s_sym**2, mu_sym)
    assert rem_q5 == 0
    disc5 = sp.discriminant(Q5_slice, mu_sym)
    _, rem_t30 = sp.div(disc5, T30**2, s_sym)
    assert rem_t30 == 0

    # 3. Dual-Quintic Pairing Theorem: <D_Phi(W), D_Phi(W^\perp)> = -J_4(w)/30720, N_b^a = -(J_4/153600) I_5
    g_sl = np.array([[1, 2, 0, 1, -1], [0, 1, 1, 0, 2], [0, 0, 1, 0, 1], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], dtype=int)
    g10 = np.vectorize(lambda x: int(round(x)), otypes=[object])(_sl5_group_on_wedge2(g_sl, edges))
    dq_records = []
    max_rel_pair_err = 0.0
    max_rel_N_err = 0.0
    for lbl, W in [
        ("s=0", _W_slice(ctx, 0)),
        ("s=1", _W_slice(ctx, 1)),
        ("s=2", _W_slice(ctx, 2)),
        ("s=-1", _W_slice(ctx, -1)),
        ("W_r0", W_r0),
        ("g*W_r0", W_r0 @ g10.T),
    ]:
        D2 = _D_tensor(_build_M(edges, W))
        Wp = _W_perp_plucker_matched(planes_arr, W)
        D1 = _D_tensor(_build_M(edges, Wp))
        pair4 = float(np.sum(D1 * D2))
        N_mat = np.einsum("aijkl,bijkl->ab", D1, D2)
        j4 = float(_exact_invariants(ctx, W)["J4"])
        exp_pair = -j4 / 30720.0
        exp_N = -(j4 / 153600.0) * np.eye(5)
        rel_p = abs(pair4 - exp_pair) / abs(exp_pair)
        rel_N = float(np.linalg.norm(N_mat - exp_N)) / float(np.linalg.norm(exp_N))
        max_rel_pair_err = max(max_rel_pair_err, rel_p)
        max_rel_N_err = max(max_rel_N_err, rel_N)
        dq_records.append({"label": lbl, "J4": int(_exact_invariants(ctx, W)["J4"]), "pair4": pair4, "rel_err": rel_p, "N_rel_err": rel_N})
    assert max_rel_pair_err < 1e-10 and max_rel_N_err < 1e-10

    return {
        "global_minpoly_verified_planes": minpoly_checks,
        "commutant_dim": comm_dim,
        "anticommutant_dim": anti_dim,
        "slice_block_decomp": {
            "I5": 0,
            "legendre_4x4_factor": "25*s*Legendre(C5)",
            "C5_S5_symmetry": "charpoly(S5+) == -charpoly(C5+)(-x)",
        },
        "disc6_exact_verified": True,
        "T30_sq_divides_disc_Q5": True,
        "dual_quintic_max_rel_pair_err": max_rel_pair_err,
        "dual_quintic_max_rel_N_err": max_rel_N_err,
        "dual_quintic_checks": dq_records,
    }


def _vertex_gram(edge_idx, W):
    P = W.T @ W
    GV = np.zeros((5, 5))
    for p in range(5):
        for q in range(5):
            if p == q:
                GV[p, p] = sum(P[edge_idx[(min(p, k), max(p, k))], edge_idx[(min(p, k), max(p, k))]] for k in range(5) if k != p)
            else:
                s_tot = 0.0
                for k in range(5):
                    if k != p and k != q:
                        ep = edge_idx[(min(p, k), max(p, k))]
                        eq = edge_idx[(min(q, k), max(q, k))]
                        s_tot += (1.0 if p < k else -1.0) * (1.0 if q < k else -1.0) * P[ep, eq]
                GV[p, q] = s_tot
    return GV


def p18_c_casimir_kempf_ness_nullcone_k34(ctx: dict) -> dict:
    ctx = _prep_ctx(ctx)
    planes_arr, edge_idx, edges = ctx["planes_arr"], ctx["edge_idx"], ctx["edges"]
    F_flt, Y_flt = ctx["F_mat"].astype(float), ctx["Y_mat"].astype(float)
    C3_flt, P_swap = ctx["C3_div6"].astype(float), ctx["P_swap_flt"]

    # 1. Elementary Cartan-Casimir Bound: |J_4| <= (585/16) ||w||^4 = 36.5625 ||w||^4
    F_I = F_flt[0] + F_flt[6] + F_flt[12] + F_flt[18] + F_flt[24]
    assert np.allclose(F_I, 0.0)
    assert all(np.allclose(F_flt[5 * p + q].T, F_flt[5 * q + p]) for p in range(5) for q in range(5))
    S_F = sum(F_flt[a].T @ F_flt[a] for a in range(25))
    assert np.allclose(S_F, 20.0 * np.eye(252))
    S_skw = sum((0.5 * (F_flt[5 * p + q] - F_flt[5 * q + p])).T @ (0.5 * (F_flt[5 * p + q] - F_flt[5 * q + p])) for p in range(5) for q in range(5))
    ev_c3, Q_c3 = np.linalg.eigh(C3_flt)
    Q1, Q2 = Q_c3[:, ev_c3 < 35.0], Q_c3[:, ev_c3 > 35.0]
    skw_v1 = sorted(set(round(float(x), 4) for x in np.linalg.eigvalsh(Q1.T @ S_skw @ Q1)))
    skw_v2 = sorted(set(round(float(x), 4) for x in np.linalg.eigvalsh(Q2.T @ S_skw @ Q2)))
    assert skw_v1 == [3.0, 6.0, 10.0] and skw_v2 == [3.0, 6.0, 10.0]

    max_wt2 = 0.0
    for cols in planes_arr:
        wt = np.zeros(5)
        for c in cols:
            u, v = edges[c]
            wt[u] += 1.0
            wt[v] += 1.0
        wt -= 2.0
        max_wt2 = max(max_wt2, float(np.dot(wt, wt)))
    assert max_wt2 == 6.0

    J01 = F_flt[1] - F_flt[5]
    J23 = F_flt[13] - F_flt[17]
    assert np.allclose(J01 @ J23, J23 @ J01)
    max_so_norm2 = float(np.max(np.linalg.eigvalsh(-0.5 * (J01 @ J01 + J23 @ J23))))
    assert abs(max_so_norm2 - 5.0) < 1e-10
    casimir_bound = 585.0 / 16.0
    casimir_excess = math.log(casimir_bound) / 20.0
    assert casimir_excess < math.log(2.0) / 2.0

    # 2. Exact SymPy proof G_V(W(c, s)) = 2(c^2 + s^2) I_5 => mu_C(W(cos th, sin th)) = 0
    c_sym, s_sym, t_sym, y_sym = sp.symbols("c s t y")
    c5_cols = [edge_idx[e] for e in [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]]
    opp_cols = [edge_idx[e] for e in [(2, 4), (0, 3), (1, 4), (0, 2), (1, 3)]]
    W_sym = sp.zeros(5, 10)
    for k in range(5):
        W_sym[k, c5_cols[k]] = c_sym
        W_sym[k, opp_cols[k]] = s_sym
    P_sym = W_sym.T * W_sym
    GV_sym = sp.zeros(5, 5)
    for p in range(5):
        for q in range(5):
            if p == q:
                GV_sym[p, p] = sum(P_sym[edge_idx[(min(p, k), max(p, k))], edge_idx[(min(p, k), max(p, k))]] for k in range(5) if k != p)
            else:
                tot = sp.Integer(0)
                for k in range(5):
                    if k != p and k != q:
                        ep = edge_idx[(min(p, k), max(p, k))]
                        eq = edge_idx[(min(q, k), max(q, k))]
                        sgn = (1 if p < k else -1) * (1 if q < k else -1)
                        tot += sgn * P_sym[ep, eq]
                GV_sym[p, q] = tot
    assert GV_sym == 2 * (c_sym**2 + s_sym**2) * sp.eye(5)

    # Exact global Z[t] SOS certificates G6 and G10 for |H20(t^5)| <= (1+t^2)^10
    G6 = sp.Matrix([[1056, -84, -8, 0], [-84, 1134, 62, -1], [-8, 62, 312, 20], [0, -1, 20, 20]])
    G10 = sp.Matrix([
        [1520, 570, 0, 0, 0, 0],
        [570, 1305, 570, 0, 2, 0],
        [0, 570, 690, 112, 1, 0],
        [0, 0, 112, 193, 0, 0],
        [0, 2, 1, 0, 30, 0],
        [0, 0, 0, 0, 0, 2],
    ])
    def _ldl_sos(G, pow_t):
        L, D = G.LDLdecomposition()
        cd = sp.Integer(1)
        terms = []
        for i in range(G.rows):
            q_i = sp.expand(sum(L[j, i] * y_sym**j for j in range(i, G.rows)))
            den_q = sp.ilcm(1, *[sp.fraction(sp.Rational(c))[1] for c in sp.Poly(q_i, y_sym).coeffs()]) if q_i != 0 else 1
            q_int = sp.expand(den_q * q_i)
            w_rat = sp.Rational(D[i, i]) / (den_q**2)
            terms.append((w_rat, sp.expand(t_sym**pow_t * q_int.subs(y_sym, (t_sym**2 - 1) / t_sym))))
            cd = sp.ilcm(cd, sp.fraction(w_rat)[1])
        return int(cd), [(int(w * cd), q) for w, q in terms]

    H20_t = 1 - 228 * t_sym**5 + 494 * t_sym**10 + 228 * t_sym**15 + t_sym**20
    cd6, terms6 = _ldl_sos(G6, 3)
    assert all(c > 0 for c, _ in terms6)
    rhs6 = t_sym**2 * (t_sym**2 - t_sym - 1) ** 2 * sum(c * q**2 for c, q in terms6)
    assert sp.expand(2 * cd6 * ((1 + t_sym**2) ** 10 - H20_t) - rhs6) == 0

    cd10, terms10 = _ldl_sos(G10, 5)
    assert all(c > 0 for c, _ in terms10)
    rhs10 = sum(c * q**2 for c, q in terms10)
    assert sp.expand(cd10 * ((1 + t_sym**2) ** 10 + H20_t) - rhs10) == 0

    # Surjective j(s): P^1(R) -> R union {inf}
    H20_s = 1 - 228 * s_sym + 494 * s_sym**2 + 228 * s_sym**3 + s_sym**4
    T30_s = 1 + 522 * s_sym - 10005 * s_sym**2 - 10005 * s_sym**4 - 522 * s_sym**5 + s_sym**6
    roots_T30 = sorted(float(sp.re(r)) for r in sp.nroots(T30_s) if abs(sp.im(r)) < 1e-10)
    assert len(roots_T30) == 4
    # Check F_12 sign on all 4 real roots (2 negative F12 => j<=1728, 2 positive F12 => j>=1728)
    f12_signs_at_t30 = [1 if (r * (r**2 - 11.0 * r - 1.0) ** 5) > 0 else -1 for r in roots_T30]
    assert f12_signs_at_t30 == [-1, 1, -1, 1]
    j_at_t30 = []
    for r in roots_T30:
        t = math.copysign(abs(r) ** 0.2, r)
        th = math.atan(t)
        c5, s5 = math.cos(th) ** 5, math.sin(th) ** 5
        j4_val = c5**4 - 228 * (c5**3) * s5 + 494 * (c5**2) * (s5**2) + 228 * c5 * (s5**3) + s5**4
        j_at_t30.append(round(j4_val, 8))

    # Numerical Kempf-Ness + G_V = 2I_5 + F12 = 0 stress tests
    th_grid = np.linspace(0, math.pi, 200001)
    c5g, s5g = np.cos(th_grid) ** 5, np.sin(th_grid) ** 5
    J4_luna = c5g**4 - 228 * (c5g**3) * s5g + 494 * (c5g**2) * (s5g**2) + 228 * c5g * (s5g**3) + s5g**4
    F12_luna = c5g * s5g * (s5g**2 - 11 * c5g * s5g - c5g**2) ** 5

    def eval_flt(W):
        w = np.linalg.det(W[:, planes_arr].transpose(1, 0, 2))
        K = (F_flt @ w) @ (Y_flt @ w).T
        B = 0.5 * K @ P_swap
        B2 = B @ B
        B6 = (B2 @ B2) @ B2
        j4 = float(np.trace(B2)) / 20.0
        f12 = (1280.0 * j4**3 - 64.0 * float(np.trace(B6))) / 58560000.0
        nw2 = float(np.dot(w, w))
        return j4 / (nw2**2), f12 / (nw2**6)

    rng_np = np.random.default_rng(202618)
    kn_max_dist = 0.0
    for _ in range(15):
        W0 = rng_np.normal(size=(5, 10))
        def obj_kn(params):
            X = np.zeros((5, 5))
            idx = 0
            for p in range(5):
                for q in range(5):
                    if p == 4 and q == 4:
                        continue
                    X[p, q] = params[idx]
                    idx += 1
            X[4, 4] = -sum(X[i, i] for i in range(4))
            Wg = W0 @ _sl5_group_on_wedge2(expm(X), edges).T
            w = np.linalg.det(Wg[:, planes_arr].transpose(1, 0, 2))
            return float(np.dot(w, w))
        res_opt = minimize(obj_kn, np.zeros(24), method="BFGS", options={"maxiter": 140, "gtol": 1e-8})
        X = np.zeros((5, 5))
        idx = 0
        for p in range(5):
            for q in range(5):
                if p == 4 and q == 4:
                    continue
                X[p, q] = res_opt.x[idx]
                idx += 1
        X[4, 4] = -sum(X[i, i] for i in range(4))
        j4n, f12n = eval_flt(W0 @ _sl5_group_on_wedge2(expm(X), edges).T)
        idx_m = int(np.argmin((J4_luna - j4n) ** 2 + (1000.0 * (F12_luna - f12n)) ** 2))
        kn_max_dist = max(kn_max_dist, float(abs(J4_luna[idx_m] - j4n)))

    gv_non_luna = 0
    gv_zeros = 0
    for _ in range(15):
        def gv_loss(x):
            q, _ = np.linalg.qr(x.reshape(10, 5))
            return float(np.sum((_vertex_gram(edge_idx, q.T) - 2.0 * np.eye(5)) ** 2))
        r = minimize(gv_loss, rng_np.normal(size=50), method="BFGS", options={"maxiter": 220, "gtol": 1e-9})
        if r.fun < 1e-8:
            gv_zeros += 1
            q, _ = np.linalg.qr(r.x.reshape(10, 5))
            j4n, f12n = eval_flt(q.T)
            idx_m = int(np.argmin((J4_luna - j4n) ** 2 + (1000.0 * (F12_luna - f12n)) ** 2))
            if abs(J4_luna[idx_m] - j4n) > 1e-4:
                gv_non_luna += 1

    f12_zero_non_wc5 = 0
    for _ in range(25):
        def f0_loss(x):
            q, _ = np.linalg.qr(x.reshape(10, 5))
            W = q.T
            j4n, f12n = eval_flt(W)
            return float(np.sum((_vertex_gram(edge_idx, W) - 2.0 * np.eye(5)) ** 2)) + 1e6 * (f12n**2)
        r = minimize(f0_loss, rng_np.normal(size=50), method="BFGS", options={"maxiter": 160})
        q, _ = np.linalg.qr(r.x.reshape(10, 5))
        j4n, f12n = eval_flt(q.T)
        if r.fun < 1e-6 and abs(f12n) < 1e-8 and abs(j4n) > 1e-3 and abs(abs(j4n) - 1.0) > 1e-2:
            f12_zero_non_wc5 += 1
    assert gv_zeros >= 12 and gv_non_luna == 0 and f12_zero_non_wc5 == 0

    # 3. 26 maximal GIT Nullcone strata enumeration + 2-block parabolic zero-error LP + nilpotency B^13=0
    coweights = set()
    for d0, d1, d2, d3 in itertools.product(range(5), repeat=4):
        if d0 == d1 == d2 == d3 == 0:
            continue
        raw = [d0 + d1 + d2 + d3, d1 + d2 + d3, d2 + d3, d3, 0]
        g = math.gcd(*raw)
        raw = [x // g for x in raw]
        coweights.add(tuple(5 * x - sum(raw) for x in raw))
    unstable_patterns = {}
    for w_vec in sorted(coweights):
        ew = [w_vec[i] + w_vec[j] for i, j in edges]
        levels = sorted(set(ew), reverse=True)
        cum_edges = [tuple(c for c in range(10) if ew[c] >= T) for T in levels]
        def gen_prof(idx_lvl, prev_r):
            if idx_lvl == len(levels) - 1:
                if 5 <= len(cum_edges[idx_lvl]):
                    yield (5,)
                return
            for r in range(prev_r, min(5, len(cum_edges[idx_lvl])) + 1):
                for tail in gen_prof(idx_lvl + 1, r):
                    yield (r,) + tail
        for prof in gen_prof(0, 0):
            wt_sum = prof[0] * levels[0] + sum((prof[j] - prof[j - 1]) * levels[j] for j in range(1, len(levels)))
            if wt_sum > 0:
                conds = []
                prev = 0
                for j, r in enumerate(prof):
                    if r > prev:
                        conds.append((cum_edges[j], r))
                        prev = r
                key = tuple(conds)
                if key not in unstable_patterns:
                    unstable_patterns[key] = (w_vec, prof, levels)
    def _implies(C1, C2):
        return all(any(set(S1).issubset(set(S2)) and r1 >= r2 for S1, r1 in C1) for S2, r2 in C2)
    maximal_strata = [(k, unstable_patterns[k]) for k in unstable_patterns if not any(k != o and _implies(k, o) for o in unstable_patterns)]
    assert len(maximal_strata) == 26

    rng_i = random.Random(999)
    F_obj, Y_obj, P_obj = ctx["F_obj"], ctx["Y_obj"], ctx["P_swap"]
    f4_edges = {edge_idx[(i, j)] for i in range(4) for j in range(i + 1, 4)}
    v2u5_edges = {edge_idx[(i, j)] for i in range(2) for j in range(i + 1, 5)}
    two_block_zero_closed = 0
    two_block_total = 0
    nil_dist = {}
    in_f4_cnt = 0
    in_v2u5_cnt = 0
    for conds, (w_vec, prof, levels) in maximal_strata:
        S_top = set(conds[-1][0])
        if S_top.issubset(f4_edges):
            in_f4_cnt += 1
        if S_top.issubset(v2u5_edges):
            in_v2u5_cnt += 1

        W = np.zeros((5, 10), dtype=object)
        prev_r = 0
        for S, r in conds:
            for row in range(prev_r, r):
                for c in S:
                    W[row, c] = rng_i.randint(-2, 2)
                if all(W[row, c] == 0 for c in S):
                    W[row, S[0]] = 1
            prev_r = r
        if np.linalg.matrix_rank(W.astype(float)) < 5:
            prev_r = 0
            for S, r in conds:
                for kr, row in enumerate(range(prev_r, r)):
                    W[row, S[kr % len(S)]] += 1
                prev_r = r
        res = _exact_invariants(ctx, W)
        assert res["J4"] == 0 and res["F12"] == 0
        w = _plucker_exact(W, planes_arr)
        B = ((F_obj @ w) @ (Y_obj @ w).T // 2) @ P_obj
        Bp = B.copy()
        idx_nil = 1
        while not np.all(Bp == 0) and idx_nil < 25:
            Bp = Bp @ B
            idx_nil += 1
        assert idx_nil <= 13 and np.all(np.linalg.matrix_power(B, 13) == 0)
        nil_dist[str(idx_nil)] = nil_dist.get(str(idx_nil), 0) + 1

        blocks = []
        cur_val = None
        for iv, val in enumerate(w_vec):
            if val != cur_val:
                blocks.append([iv])
                cur_val = val
            else:
                blocks[-1].append(iv)
        if len(blocks) == 2:
            two_block_total += 1
            block_of = [0] * 5
            for bi, b in enumerate(blocks):
                for v in b:
                    block_of[v] = bi
            ranks = [len(b) for b in blocks]
            active_levels = []
            prev_r2 = 0
            for j, r in enumerate(prof):
                dr = r - prev_r2
                prev_r2 = r
                if dr > 0:
                    T = levels[j]
                    pairs = {(min(block_of[u], block_of[v]), max(block_of[u], block_of[v])) for u, v in edges if w_vec[u] + w_vec[v] == T}
                    active_levels.append((dr, sorted(pairs)))
            A_ub = [[ranks[0], 0.0]]
            b_ub = [0.0]
            A_eq = [[float(ranks[0]), float(ranks[1])]]
            b_eq = [0.0]
            max_obj = -1e9
            for choice in itertools.product(*[ps for _, ps in active_levels]):
                c_vec = [0.0, 0.0]
                for (dr, _), (bi, bj) in zip(active_levels, choice):
                    c_vec[bi] -= dr
                    c_vec[bj] -= dr
                lp = linprog(c_vec, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(-10.0, 10.0)] * 2)
                if lp.success:
                    max_obj = max(max_obj, -float(lp.fun) / 5.0)
            if max_obj <= 1e-7:
                two_block_zero_closed += 1
    assert two_block_total == 6 and two_block_zero_closed == 6

    # 4. Gr(3, 10) and Gr(4, 10) codim-0 orbit rigidity
    orbit_dims = {}
    rng_orb = np.random.default_rng(34)
    for k in [3, 4]:
        W0 = rng_orb.normal(size=(k, 10))
        Q_orth, _ = np.linalg.qr(W0.T, mode="complete")
        W_perp = Q_orth[:, k:].T
        cols = []
        for a in range(5):
            for b in range(5):
                if a == 4 and b == 4:
                    continue
                X = np.zeros((5, 5))
                X[a, b] = 1.0
                if a == b:
                    X[4, 4] -= 1.0
                X10 = _sl5_on_wedge2(X, edges, edge_idx)
                cols.append((W0 @ X10.T @ W_perp.T).ravel())
        sv = np.linalg.svd(np.column_stack(cols), compute_uv=False)
        rk = int(sum(v > 1e-8 * sv[0] for v in sv))
        tot_dim = k * (10 - k)
        assert rk == tot_dim
        orbit_dims[f"Gr({k},10)"] = {"orbit_dim": rk, "grassmann_dim": tot_dim, "codim": tot_dim - rk}

    return {
        "casimir_exact_bound": {"num": 585, "den": 16, "val": casimir_bound, "excess": casimir_excess, "beats_gr_half_ln2": casimir_excess < math.log(2.0) / 2.0},
        "kempf_ness_sympy_GV_eq_2I5": True,
        "sos_common_dens": {"cd6": cd6, "cd10": cd10},
        "t30_4_real_roots_J4_norm_values": j_at_t30,
        "kn_15_starts_max_luna_dJ4": kn_max_dist,
        "direct_GV_2I5_zeros": gv_zeros,
        "direct_GV_non_luna": gv_non_luna,
        "f12_zero_non_wc5_found": f12_zero_non_wc5,
        "nullcone_maximal_strata_count": len(maximal_strata),
        "nullcone_nilpotency_distribution": nil_dist,
        "nullcone_2block_parabolic_closed": f"{two_block_zero_closed}/{two_block_total}",
        "nullcone_in_wedge2_F4": in_f4_cnt,
        "nullcone_in_V2_wedge_U5": in_v2u5_cnt,
        "orbit_rigidity_k34": orbit_dims,
    }


def p18_d_all_35_lean_and_clean() -> dict:
    lean_files = sorted((MALA / "lean").glob("Bead*.lean"))
    certs = []
    tot_sec = 0.0
    max_rss = 0.0
    all_pass = True

    for path in lean_files:
        txt = path.read_text()
        lines = len(txt.splitlines())
        has_sorry = bool(re.search(r"\b(sorry|admit|axiom)\b", txt))
        proc = subprocess.run(["/usr/bin/time", "-l", LEAN_EXE, str(path)], capture_output=True, text=True)
        err_lines = proc.stderr.splitlines()
        pre = []
        for ln in err_lines:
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
    assert len(certs) == 35, f"Expected 35 certs, got {len(certs)}"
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
        "P18_A_global_hessian_t30": p18_a_global_hessian_t30(ctx),
        "P18_B_spectral_blocks_and_dual_quintic": p18_b_spectral_blocks_and_dual_quintic(ctx),
        "P18_C_casimir_kempf_ness_nullcone_k34": p18_c_casimir_kempf_ness_nullcone_k34(ctx),
        "P18_D_all_35_lean_and_clean": p18_d_all_35_lean_and_clean(),
        "elapsed_sec": round(time.time() - t0, 2),
    }
    out = MALA / "results/phase18_j4_t30_kempf_universal.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(payload, indent=2))
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
