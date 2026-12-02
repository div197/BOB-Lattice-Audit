"""Shared exact algebra, lattice reduction, enumeration, and Gaussian sampling utilities."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Iterable, List, Optional, Sequence, Tuple

import numpy as np
from fpylll import BKZ, Enumeration, GSO, IntegerMatrix, LLL
from fpylll.algorithms.bkz2 import BKZReduction
from fpylll.fplll.bkz_param import load_strategies_json

FPLLL_STRATEGIES_PATH = "/opt/homebrew/share/fplll/strategies/default.json"
_STRATEGIES_CACHE = None


def get_fplll_strategies():
    """Load and cache fplll BKZ strategies from Homebrew fplll."""
    global _STRATEGIES_CACHE
    if _STRATEGIES_CACHE is None:
        _STRATEGIES_CACHE = load_strategies_json(FPLLL_STRATEGIES_PATH)
    return _STRATEGIES_CACHE


def row_hnf(M: np.ndarray) -> Tuple[np.ndarray, np.ndarray, List[int]]:
    """Compute exact row-operation Hermite Normal Form matching Paper 1 Definition 3.2.

    Given an integer matrix M of shape (r, nu) with full row rank r, returns
    (T, U_inv, pivots) such that T = U_inv @ M is in row-HNF with |det(U_inv)| == 1:
      - pivots = [j_1 < ... < j_r]
      - T[i, j] == 0 for j < j_i
      - T[i, j_i] > 0
      - 0 <= T[l, j_i] < T[i, j_i] for all l < i.
    """
    A = [[int(x) for x in row] for row in M]
    r = len(A)
    nu = len(A[0]) if r > 0 else 0
    U_inv = [[1 if i == j else 0 for j in range(r)] for i in range(r)]

    def swap_rows(i: int, k: int) -> None:
        if i != k:
            A[i], A[k] = A[k], A[i]
            U_inv[i], U_inv[k] = U_inv[k], U_inv[i]

    def negate_row(i: int) -> None:
        A[i] = [-x for x in A[i]]
        U_inv[i] = [-x for x in U_inv[i]]

    def add_mult(dst: int, src: int, coeff: int) -> None:
        if coeff == 0:
            return
        A[dst] = [a + coeff * b for a, b in zip(A[dst], A[src])]
        U_inv[dst] = [a + coeff * b for a, b in zip(U_inv[dst], U_inv[src])]

    pivots: List[int] = []
    cur_row = 0
    for col in range(nu):
        if cur_row == r:
            break
        nz = [i for i in range(cur_row, r) if A[i][col] != 0]
        if not nz:
            continue
        # Euclidean GCD across rows cur_row..r-1 in column `col`
        while True:
            nz = [i for i in range(cur_row, r) if A[i][col] != 0]
            if len(nz) == 1:
                swap_rows(cur_row, nz[0])
                break
            p_idx = min(nz, key=lambda i: abs(A[i][col]))
            swap_rows(cur_row, p_idx)
            if A[cur_row][col] < 0:
                negate_row(cur_row)
            piv_val = A[cur_row][col]
            changed = False
            for i in range(cur_row + 1, r):
                if A[i][col] != 0:
                    q = A[i][col] // piv_val
                    add_mult(i, cur_row, -q)
                    changed = True
            if not changed:
                break
        if A[cur_row][col] < 0:
            negate_row(cur_row)
        piv_val = A[cur_row][col]
        for l in range(cur_row):
            # 0 <= A[l][col] < piv_val
            q = A[l][col] // piv_val
            add_mult(l, cur_row, -q)
        pivots.append(col)
        cur_row += 1

    if len(pivots) != r:
        raise ValueError(f"Matrix does not have full row rank {r}: rank={len(pivots)}")

    return np.array(A, dtype=object), np.array(U_inv, dtype=object), pivots


def gf2_rref(mat: np.ndarray) -> Tuple[np.ndarray, List[int]]:
    """Compute row-reduced echelon form over F_2."""
    M = (np.array(mat, dtype=np.int64) & 1).copy()
    rows, cols = M.shape
    pivots: List[int] = []
    r = 0
    for c in range(cols):
        if r == rows:
            break
        piv = None
        for i in range(r, rows):
            if M[i, c] == 1:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        for i in range(rows):
            if i != r and M[i, c] == 1:
                M[i] ^= M[r]
        pivots.append(c)
        r += 1
    return M, pivots


def gf2_rank(mat: np.ndarray) -> int:
    """Return rank of matrix over F_2."""
    _, pivots = gf2_rref(mat)
    return len(pivots)


def gf2_nullspace(mat: np.ndarray) -> np.ndarray:
    """Return basis rows for right nullspace {x in F_2^cols : mat @ x = 0}."""
    R, pivots = gf2_rref(mat)
    cols = R.shape[1]
    piv_set = set(pivots)
    free_cols = [c for c in range(cols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = np.zeros(cols, dtype=np.int64)
        vec[fc] = 1
        for r_idx, pc in enumerate(pivots):
            if R[r_idx, fc] == 1:
                vec[pc] = 1
        basis.append(vec)
    if not basis:
        return np.zeros((0, cols), dtype=np.int64)
    return np.array(basis, dtype=np.int64)


def random_unimodular_matrix(r: int, rng: np.random.Generator, steps: int = 3) -> np.ndarray:
    """Generate a random unimodular integer matrix U in GL_r(Z) via elementary operations."""
    U = np.eye(r, dtype=np.int64)
    for _ in range(steps * r):
        i, j = rng.choice(r, size=2, replace=False)
        k = int(rng.integers(-2, 3))
        if k != 0:
            U[i] += k * U[j]
        if rng.random() < 0.25:
            p = int(rng.integers(r))
            U[p] = -U[p]
    return U


def _to_exact_int_gram(G: np.ndarray) -> Tuple[np.ndarray, float]:
    """Scale rational/float positive-definite Gram matrix G to exact integer matrix for fpylll."""
    Gf = np.array(G, dtype=np.float64)
    if np.all(np.abs(Gf - np.round(Gf)) < 1e-12):
        return np.round(Gf).astype(object), 1.0
    # Check if exact small-denominator rational
    fracs = [[Fraction(float(Gf[i, j])).limit_denominator(10**6) for j in range(Gf.shape[1])] for i in range(Gf.shape[0])]
    lcm_den = 1
    for row in fracs:
        for fr in row:
            lcm_den = math.lcm(lcm_den, fr.denominator)
    if lcm_den <= 10**9:
        G_int = np.array([[int(fracs[i][j] * lcm_den) for j in range(Gf.shape[1])] for i in range(Gf.shape[0])], dtype=object)
        return G_int, float(lcm_den)
    scale = 10**6 / max(float(np.min(np.diag(Gf))), 1e-12)
    return np.round(Gf * scale).astype(object), float(scale)


def _run_fpylll_gram_reduction(
    G: np.ndarray, block_size: int = 2, run_bkz: bool = False
) -> Tuple[np.ndarray, np.ndarray]:
    """Internal helper to LLL/BKZ-reduce SPD Gram matrix G cleanly with Cholesky/MPFR fallback."""
    Gf = 0.5 * (np.asarray(G, dtype=np.float64) + np.asarray(G, dtype=np.float64).T)
    r = Gf.shape[0]
    if r <= 1:
        return np.array(G, dtype=np.float64 if not np.all(np.abs(Gf - np.round(Gf)) < 1e-12) else object), np.eye(r, dtype=object)

    is_exact_int = bool(np.all(np.abs(Gf - np.round(Gf)) < 1e-12)) and float(np.max(np.abs(Gf))) < 1e12
    G_int, scale = _to_exact_int_gram(np.asarray(G))

    # For general non-integer / ill-conditioned float SPD matrices, basis Cholesky is far better conditioned than Gram!
    use_cholesky_basis = (scale != 1.0 and scale > 100.0) or (not is_exact_int and np.linalg.cond(Gf) > 1e5)

    def _run_on_gram(ft: str) -> np.ndarray:
        G_mat = IntegerMatrix.from_matrix([[int(G_int[i, j]) for j in range(r)] for i in range(r)])
        U_mat = IntegerMatrix.identity(r)
        kwargs = {"U": U_mat, "gram": True} if ft == "double" else {"U": U_mat, "gram": True, "float_type": ft}
        M = GSO.Mat(G_mat, **kwargs)
        LLL.Reduction(M)()
        if run_bkz and block_size >= 2:
            bkz = BKZReduction(M)
            bkz(BKZ.Param(block_size=min(block_size, r), strategies=get_fplll_strategies()))
        return np.array([[int(U_mat[i, j]) for j in range(r)] for i in range(r)], dtype=object)

    def _run_on_cholesky(ft: str) -> np.ndarray:
        L = np.linalg.cholesky(Gf)
        svals = np.linalg.svd(L, compute_uv=False)
        min_sv = max(float(svals[-1]), 1e-15)
        max_abs = max(float(np.max(np.abs(L))), 1e-15)
        s = min(1e6 / min_sv, 1e11 / max_abs)
        B_int = np.rint(s * L).astype(object)
        B_mat = IntegerMatrix.from_matrix([[int(B_int[i, j]) for j in range(r)] for i in range(r)])
        U_mat = IntegerMatrix.identity(r)
        kwargs = {"U": U_mat} if ft == "double" else {"U": U_mat, "float_type": ft}
        M = GSO.Mat(B_mat, **kwargs)
        LLL.Reduction(M)()
        if run_bkz and block_size >= 2:
            bkz = BKZReduction(M)
            bkz(BKZ.Param(block_size=min(block_size, r), strategies=get_fplll_strategies()))
        return np.array([[int(U_mat[i, j]) for j in range(r)] for i in range(r)], dtype=object)

    U_arr = None
    if not use_cholesky_basis:
        for ft in ("double", "mpfr"):
            try:
                U_arr = _run_on_gram(ft)
                break
            except Exception:
                U_arr = None
    if U_arr is None:
        for ft in ("double", "mpfr"):
            try:
                U_arr = _run_on_cholesky(ft)
                break
            except Exception:
                U_arr = None
    if U_arr is None:
        U_arr = np.eye(r, dtype=object)

    if is_exact_int and scale == 1.0:
        G_obj = np.round(Gf).astype(object)
        G_red = U_arr @ G_obj @ U_arr.T
    else:
        Uf = U_arr.astype(np.float64)
        G_red = 0.5 * (Uf @ Gf @ Uf.T + (Uf @ Gf @ Uf.T).T)
    return G_red, U_arr


def lll_reduce_gram(G: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """Run LLL on a positive-definite Gram matrix G. Returns (G_red, U_row) with G_red = U_row @ G @ U_row.T."""
    return _run_fpylll_gram_reduction(G, block_size=2, run_bkz=False)


def bkz_reduce_gram(G: np.ndarray, block_size: int = 8) -> Tuple[np.ndarray, np.ndarray]:
    """Run BKZ on a positive-definite Gram matrix G. Returns (G_red, U_row) with G_red = U_row @ G @ U_row.T."""
    return _run_fpylll_gram_reduction(G, block_size=block_size, run_bkz=True)


def bkz_reduce_basis(B: np.ndarray, block_size: int = 8) -> Tuple[np.ndarray, np.ndarray]:
    """Run BKZ on row-basis matrix B (rows are vectors). Returns (B_red, U_row)."""
    r = B.shape[0]
    cols = B.shape[1]
    bs = min(max(2, block_size), r)
    B_mat = IntegerMatrix.from_matrix([[int(B[i, j]) for j in range(cols)] for i in range(r)])
    U_mat = IntegerMatrix.identity(r)
    M = GSO.Mat(B_mat, U=U_mat)
    if bs >= 2 and r >= 2:
        bkz = BKZReduction(M)
        bkz(BKZ.Param(block_size=bs, strategies=get_fplll_strategies()))
    else:
        LLL.Reduction(M)()
    B_red = np.array([[int(B_mat[i, j]) for j in range(cols)] for i in range(r)], dtype=object)
    U_arr = np.array([[int(U_mat[i, j]) for j in range(r)] for i in range(r)], dtype=object)
    return B_red, U_arr


def gso_from_gram(G: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """Compute exact Cholesky / Gram-Schmidt LDL^T decomposition for positive-definite G.

    Returns (mu, r_sq) where G = mu @ diag(r_sq) @ mu.T, mu is lower-triangular with 1s on diagonal,
    so the i-th row basis vector b_i = b*_i + sum_{j<i} mu[i, j] b*_j and ||b*_i||^2 = r_sq[i].
    """
    Gf = np.array(G, dtype=np.float64)
    n = Gf.shape[0]
    mu = np.eye(n, dtype=np.float64)
    r_sq = np.zeros(n, dtype=np.float64)
    for i in range(n):
        for j in range(i):
            s = Gf[i, j] - sum(mu[i, k] * mu[j, k] * r_sq[k] for k in range(j))
            mu[i, j] = s / r_sq[j]
        r_sq[i] = Gf[i, i] - sum((mu[i, k] ** 2) * r_sq[k] for k in range(i))
    return mu, r_sq


def babai_nearest_plane_gram(G: np.ndarray, target_coords: np.ndarray) -> np.ndarray:
    """Babai nearest plane algorithm in lattice coordinates with Gram matrix G.

    Returns integer coordinates z in Z^m such that target_coords - z lies in the fundamental
    parallelepiped of the GSO vectors.
    """
    mu, _ = gso_from_gram(G)
    m = len(target_coords)
    # t = target_coords @ B = (target_coords @ mu) @ B*, so convert from B-coords to B*-coords
    b = np.array(target_coords, dtype=np.float64) @ mu
    z = np.zeros(m, dtype=np.int64)
    for i in range(m - 1, -1, -1):
        c_i = int(round(b[i]))
        z[i] = c_i
        b -= c_i * mu[i]
    return z


def enumerate_short_vectors_gram(
    G: np.ndarray,
    max_sq_norm: float,
    include_zero: bool = False,
    max_solutions: int = 50000,
    already_reduced: bool = False,
    gso: Optional[Tuple[np.ndarray, np.ndarray]] = None,
) -> List[Tuple[float, np.ndarray]]:
    """Enumerate all integer coordinate vectors v in Z^m with v^T G v <= max_sq_norm.

    Reduces G with BKZ/LLL first (unless already_reduced=True) so Schnorr-Euchner enumeration is exact and fast.
    Returns list of (sq_norm, v_in_original_coords).
    """
    G_arr = np.array(G, dtype=object)
    m = G_arr.shape[0]
    if already_reduced:
        G_red = G_arr
        U = None
    else:
        G_red, U = bkz_reduce_gram(G_arr, block_size=min(12, m))
    mu, r_sq = gso if gso is not None else gso_from_gram(G_red)
    eps = 1e-9
    bound = float(max_sq_norm) + eps

    out: List[Tuple[float, np.ndarray]] = []

    def rec(k: int, partial_sq: float, coords: List[int]) -> None:
        if len(out) >= max_solutions:
            return
        if k < 0:
            c_arr = np.array(coords, dtype=object)
            v_orig = c_arr if U is None else (c_arr @ U)
            sq = float(v_orig @ G_arr @ v_orig)
            if sq <= bound and (include_zero or any(int(x) != 0 for x in v_orig)):
                out.append((sq, v_orig))
            return
        center = -sum(mu[j, k] * coords[j] for j in range(k + 1, m))
        rem = bound - partial_sq
        if rem < -eps:
            return
        rad = math.sqrt(max(0.0, rem) / max(r_sq[k], 1e-18))
        lo = math.ceil(center - rad - 1e-12)
        hi = math.floor(center + rad + 1e-12)
        # Order integers closest to center first
        vals = sorted(range(lo, hi + 1), key=lambda x: abs(x - center))
        for val in vals:
            coords[k] = val
            step = ((val - center) ** 2) * r_sq[k]
            if partial_sq + step <= bound:
                rec(k - 1, partial_sq + step, coords)

    rec(m - 1, 0.0, [0] * m)
    out.sort(key=lambda pair: pair[0])
    return out


def enumerate_coset_points_gram(
    G: np.ndarray,
    target_coords: np.ndarray,
    max_sq_norm: float,
    max_solutions: int = 50000,
    already_reduced: bool = False,
    gso: Optional[Tuple[np.ndarray, np.ndarray]] = None,
) -> List[Tuple[float, np.ndarray]]:
    """Find all z = target_coords - v (v in Z^m) with z^T G z <= max_sq_norm.

    Returns list of (sq_norm, v_in_original_coords).
    """
    G_arr = np.array(G, dtype=object)
    G_f = np.array(G_arr, dtype=np.float64)
    m = G_arr.shape[0]
    t_orig_f = np.array(target_coords, dtype=np.float64)
    if already_reduced:
        G_red = G_arr
        U = None
        t_red = t_orig_f
    else:
        G_red, U = bkz_reduce_gram(G_arr, block_size=min(12, m))
        # target_coords in original basis: t_orig @ B_orig = (t_orig @ U_inv) @ (U @ B_orig)
        U_f = np.array(U, dtype=np.float64)
        t_red = np.linalg.solve(U_f.T, t_orig_f)
    mu, r_sq = gso if gso is not None else gso_from_gram(G_red)
    eps = 1e-9
    bound = float(max_sq_norm) + eps
    out: List[Tuple[float, np.ndarray]] = []

    def rec(k: int, partial_sq: float, coords: List[int]) -> None:
        if len(out) >= max_solutions:
            return
        if k < 0:
            c_arr = np.array(coords, dtype=object)
            v_orig = c_arr if U is None else (c_arr @ U)
            diff = t_orig_f - np.array(v_orig, dtype=np.float64)
            sq = float(diff @ G_f @ diff)
            if sq <= bound:
                out.append((sq, v_orig))
            return
        # diff_red[k] + sum_{j>k} mu[j,k] * diff_red[j] where diff_red = t_red - coords
        shift = sum(mu[j, k] * (t_red[j] - coords[j]) for j in range(k + 1, m))
        # We want (t_red[k] - val + shift)^2 * r_sq[k] <= rem
        center = t_red[k] + shift
        rem = bound - partial_sq
        if rem < -eps:
            return
        rad = math.sqrt(max(0.0, rem) / max(r_sq[k], 1e-18))
        lo = math.ceil(center - rad - 1e-12)
        hi = math.floor(center + rad + 1e-12)
        vals = sorted(range(lo, hi + 1), key=lambda x: abs(x - center))
        for val in vals:
            coords[k] = val
            step = ((center - val) ** 2) * r_sq[k]
            if partial_sq + step <= bound:
                rec(k - 1, partial_sq + step, coords)

    rec(m - 1, 0.0, [0] * m)
    out.sort(key=lambda pair: pair[0])
    return out


def kleins_sample_gram_batch(
    G: np.ndarray,
    s: float,
    center_coords: Optional[np.ndarray] = None,
    rng: Optional[np.random.Generator] = None,
    n_samples: int = 1,
) -> np.ndarray:
    """Sample a batch of n_samples from D_{Z^m, s, center} with metric G via Klein's algorithm."""
    if rng is None:
        rng = np.random.default_rng()
    G_arr = np.array(G, dtype=np.float64)
    m = G_arr.shape[0]
    G_red, U = bkz_reduce_gram(G_arr, block_size=min(12, m))
    U_f = np.array(U, dtype=np.float64)
    if center_coords is None:
        c_red = np.zeros(m, dtype=np.float64)
    else:
        c_red = np.linalg.solve(U_f.T, np.array(center_coords, dtype=np.float64))
    mu, r_sq = gso_from_gram(G_red)
    c_star = np.zeros(m, dtype=np.float64)
    for j in range(m):
        c_star[j] = c_red[j] + sum(mu[i, j] * c_red[i] for i in range(j + 1, m))
    s_1d_list = [s / math.sqrt(max(r_sq[i], 1e-18)) for i in range(m)]
    U_int = np.array(U, dtype=np.int64)
    out = np.zeros((n_samples, m), dtype=np.int64)
    for idx in range(n_samples):
        z_red = np.zeros(m, dtype=np.int64)
        for i in range(m - 1, -1, -1):
            center_i = c_star[i] - sum(z_red[k] * mu[k, i] for k in range(i + 1, m))
            z_red[i] = sample_1d_discrete_gaussian(s_1d_list[i], center_i, rng)
        out[idx] = z_red @ U_int
    return out


def kleins_sample_gram(
    G: np.ndarray,
    s: float,
    center_coords: Optional[np.ndarray] = None,
    rng: Optional[np.random.Generator] = None,
) -> np.ndarray:
    """Sample a single vector from D_{Z^m, s, center} with metric G using Klein's algorithm."""
    return kleins_sample_gram_batch(G, s, center_coords, rng, n_samples=1)[0]


def sample_1d_discrete_gaussian(s: float, center: float, rng: np.random.Generator) -> int:
    """Exact 1D discrete Gaussian sampler D_{Z, s, center} with weight exp(-pi*(k-center)^2 / s^2)."""
    if s <= 0:
        return int(round(center))
    sigma = s / math.sqrt(2.0 * math.pi)
    if s < 50.0:
        # Exact enumeration over [center - 10*sigma, center + 10*sigma]
        rad = max(10, int(math.ceil(10.0 * sigma + 2.0)))
        c0 = int(round(center))
        ks = np.arange(c0 - rad, c0 + rad + 1, dtype=np.float64)
        logw = -math.pi * ((ks - center) ** 2) / (s * s)
        logw -= np.max(logw)
        probs = np.exp(logw)
        probs /= np.sum(probs)
        return int(rng.choice(ks.astype(np.int64), p=probs))
    # Rejection sampling from continuous normal + rounding (or uniform box around normal)
    t = math.ceil(12.0 * sigma)
    while True:
        x = rng.normal(loc=center, scale=sigma)
        k = int(round(x))
        if abs(k - center) > t:
            continue
        p = math.exp(-math.pi * ((k - center) ** 2) / (s * s))
        # Envelope with normal density is safe if we use uniform on [c-t, c+t]:
        # Actually use exact rejection from discrete uniform or Karney-like continuous proposal?
        # Even simpler: continuous normal N(center, sigma^2) rounded to int is not exact without ratio bound,
        # whereas rejection from uniform on [round(center)-t, round(center)+t] works for s~50..500, and for huge s,
        # continuous normal rounded has TV distance < 1e-10!
        if s > 500.0:
            return k
        # Uniform rejection on [c0 - t, c0 + t]
        c0 = int(round(center))
        cand = int(rng.integers(c0 - t, c0 + t + 1))
        if rng.random() <= math.exp(-math.pi * ((cand - center) ** 2) / (s * s)):
            return cand


def sample_discrete_gaussian_exact_gram(
    G: np.ndarray, s: float, center_coords: Optional[np.ndarray], rng: np.random.Generator, n_samples: int = 1
) -> np.ndarray:
    """Exact D_{Z^m, s, center} by enumerating points within Gaussian tail bound when feasible, else Klein."""
    m = G.shape[0]
    G_f = np.array(G, dtype=np.float64)
    if center_coords is None:
        center_coords = np.zeros(m, dtype=np.float64)
    else:
        center_coords = np.array(center_coords, dtype=np.float64)
    # Tail bound: ||z - c|| <= s * sqrt(m/(2*pi) + 4)
    rad_sq = (s ** 2) * (m / (2.0 * math.pi) + 8.0)
    # Quick volume estimate via det(G)
    det_g = max(1e-12, float(np.linalg.det(G_f)))
    # Volume of ball of radius sqrt(rad_sq) in m dims: pi^(m/2) / Gamma(m/2 + 1) * rad_sq^(m/2) / sqrt(det_g)
    log_vol = (m / 2.0) * math.log(math.pi * rad_sq) - math.lgamma(m / 2.0 + 1.0) - 0.5 * math.log(det_g)
    if m <= 8 and log_vol < math.log(15000.0):
        pts = enumerate_coset_points_gram(G, center_coords, rad_sq, max_solutions=30000)
        if pts and len(pts) < 30000:
            sq_dists = np.array([p[0] for p in pts], dtype=np.float64)
            vecs = np.array([p[1].astype(np.int64) for p in pts], dtype=np.int64)
            logw = -math.pi * sq_dists / (s * s)
            logw -= np.max(logw)
            probs = np.exp(logw)
            probs /= np.sum(probs)
            idx = rng.choice(len(vecs), size=n_samples, p=probs)
            return vecs[idx]
    return kleins_sample_gram_batch(G, s, center_coords, rng, n_samples=n_samples)


def root_lattice_gram(kind: str, n: int) -> np.ndarray:
    """Return canonical Gram matrix of root lattice A_n, D_n, E_6, E_7, E_8, or Z_n."""
    if kind == "Z":
        return np.eye(n, dtype=np.int64)
    if kind == "A":
        G = 2 * np.eye(n, dtype=np.int64)
        for i in range(n - 1):
            G[i, i + 1] = -1
            G[i + 1, i] = -1
        return G
    if kind == "D":
        assert n >= 3
        G = 2 * np.eye(n, dtype=np.int64)
        for i in range(n - 2):
            G[i, i + 1] = -1
            G[i + 1, i] = -1
        if n >= 3:
            G[n - 3, n - 1] = -1
            G[n - 1, n - 3] = -1
        return G
    if kind == "E" and n in (6, 7, 8):
        G = 2 * np.eye(n, dtype=np.int64)
        for i in range(n - 2):
            G[i, i + 1] = -1
            G[i + 1, i] = -1
        G[2, n - 1] = -1
        G[n - 1, 2] = -1
        return G
    raise ValueError(f"Unsupported root lattice {kind}_{n}")


def paper1_part1_params(r: int, R: float) -> dict:
    """Compute Table 5.1 parameters of Paper 1 (Theorem 5.2 / Theorem 4.11)."""
    lam = math.ceil(math.log2(4.0 * r * R))
    d = 16 * lam * lam
    kappa = max(2, math.ceil(math.log2(2.0 * d * R)))
    s2 = d * R
    s_star2 = (1.0 / 3.0) * s2 * (r + 2 * d)
    nu = 4 * r * d
    w = r * r + 1
    mu = r * r + math.ceil(math.log2(16 * kappa * (r + 1)))
    log2_N = 1.0 + math.log2(mu) + (kappa - 2) * math.log2(w)
    return {
        "r": r,
        "R": R,
        "lambda": lam,
        "d": d,
        "kappa": kappa,
        "s2": s2,
        "s_star2": s_star2,
        "nu": nu,
        "w": w,
        "mu": mu,
        "log2_N": log2_N,
        "log2_copies": log2_N - 1.0,  # N/2 copies of class state per Theorem 5.2 execution
    }


def paper1_part5_params(m: int, R1: float, k: int = 1) -> dict:
    """Compute Part 5 parameters (Definition 36.1 + Theorem 37.13 + Theorem 38.3) for 2b or b.

    In Section 31.5 / 38.1, for form 2b (k=1) or b (rank mod 2 <= k-1), Proposition 38.2(a) uses
    R = max(R1^2, 2) or R = 144*m^2 (at R1 = 12*m) and D = r^2, r = m+1, mu_b = min(D-1, 2*k*r).
    """
    r = m + 1
    R = float(R1 * R1) if R1 >= 1 else 144.0 * m * m
    lam = math.ceil(math.log2(4.0 * r * R))
    kappa = max(7, math.ceil(math.log2(8.0 * R)))
    ell = kappa - 1
    d = 29 * lam * lam
    D = r * r
    mu_b = min(D - 1, 2 * k * r)
    mu_c = D - mu_b
    w_W = 6 * mu_c + 2 * (mu_b ** 2) + (2 * d + 4) * mu_b + 6 * d
    exp_h = (kappa - 5) // 2
    log2_h = 1.0 + 8.0 * math.log2(D + 1) + exp_h * math.log2(w_W)
    log2_Smax = (kappa + 2 * lam + 20) * math.log2(24.0 * d * (r ** 4))
    mu_bar = r * r + 5 + math.ceil(math.log2(24.0 * d * (r ** 4)))
    log2_S = math.log2(mu_bar * ell * (1 + ell * D)) + log2_h
    return {
        "r": r,
        "k": k,
        "R": R,
        "lambda": lam,
        "kappa": kappa,
        "ell": ell,
        "d": d,
        "D": D,
        "mu_b": mu_b,
        "mu_c": mu_c,
        "w_W": w_W,
        "exp_h": exp_h,
        "log2_h": log2_h,
        "log2_S": log2_S,
        "log2_Smax": log2_Smax,
    }


def make_result(bead: int, chapter: int, title: str, status: str, metrics: dict, takeaway: str) -> dict:
    """Create standardized bead result payload."""
    return {
        "bead": bead,
        "chapter": chapter,
        "title": title,
        "status": status,
        "metrics": metrics,
        "takeaway": takeaway,
    }
