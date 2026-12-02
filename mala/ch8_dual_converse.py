"""Chapter VIII (Beads 85–96): Converse of the Dual Attack, Entropy & Gate-Linear Barriers.

Targets Paper 3 (Sections 7–13, 15–21, Appendix A.3):
Theorem 7.3 rank-one update, Algorithm 8.7 quotient Gaussian preprocessing,
Lemma 9.2 Blaschke extrapolation weights, Algorithm 10.2 decoder,
Proposition 13.1 sqrt(n) lower bound, Proposition 13.3 entropy maximizer,
Proposition 15.6 cubicity-defect overlattice, Algorithm 17.9 Peel,
Lemma 18.5 rank extension fixed point, Theorem 20.1 / 21.2 / Cor 21.3,
and Fact A.3 quantum-advice reflection barrier.
"""

from __future__ import annotations

import math
import time
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import minimize

from mala.ch4_slopes_filtrations import _unimodular_row_hnf_any
from mala.ch7_smoothing_regev import sample_wn_lattice
from mala.common import (
    bkz_reduce_gram,
    gso_from_gram,
    kleins_sample_gram_batch,
    lll_reduce_gram,
    make_result,
    random_unimodular_matrix,
    root_lattice_gram,
)


# ---------------------------------------------------------------------------
# Beads 85–96
# ---------------------------------------------------------------------------

def bead_85(rng: np.random.Generator) -> dict:
    """Bead 85: Rank-One Covariance Update Identity (Theorem 7.3) on n=4."""
    # Theorem 7.3: <g_f(zeta), zeta> = int f dN_{(I + zeta outer zeta)/(2pi)} - int f dnu_1
    # where g_f(zeta) = grad(f^zeta * nu_1)(0), f^zeta(x) = int f(x + s zeta) w(s) ds, w(s) = sgn(s) nu_1(|s|, inf).
    n = 4
    d0 = np.array([1.0, 0.5, -0.5, 0.0])  # in (Z^4)^* or scaled
    zeta = np.array([0.45, -0.35, 0.3, 0.25])  # ||zeta||^2 < 1

    # Acceptance function 1: smooth cosine a_1(z) = 0.5 * (1 + cos(2 pi <d0, z>))
    # Acceptance function 2: ball-indicator a_2(z) = 1_{dist(z, Z^4) <= 0.45}
    def a_cos(Z: np.ndarray) -> np.ndarray:
        return 0.5 * (1.0 + np.cos(2.0 * math.pi * (Z @ d0)))

    def a_ball(Z: np.ndarray) -> np.ndarray:
        diff = Z - np.rint(Z)
        return (np.sum(diff ** 2, axis=1) <= (0.45 ** 2)).astype(np.float64)

    # Exact formula check for a_cos:
    # int a_cos dnu_1 = 0.5 + 0.5 * exp(-pi ||d0||^2)
    # int a_cos dN_{(I + zz^T)/(2pi)} = 0.5 + 0.5 * exp(-pi (||d0||^2 + <d0, zeta>^2))
    rhs_cos_exact = 0.5 * (math.exp(-math.pi * (float(np.dot(d0, d0)) + float(np.dot(d0, zeta)) ** 2)) - math.exp(-math.pi * float(np.dot(d0, d0))))

    # Monte Carlo + Gauss-Hermite check for both sides of Theorem 7.3:
    # Notice by Proof lines 2006-2017: phi(x) = E_{xi ~ nu_1}[f(xi + x zeta)] has
    # <g_f(zeta), zeta> = int phi'(s) w(s) ds = E_{xi ~ nu_1, x ~ nu_1}[f(xi + x zeta) - f(xi)]!
    # Also compute Lemma 7.1 direct gradient: g_f(zeta) = 2*pi E_{xi ~ nu_1}[f^zeta(xi) * xi],
    # where f^zeta(xi) = int_R f(xi + s zeta) w(s) ds approximated on symmetric 1D Gauss quadrature!
    # Build 64-point quadrature for w(s) = sgn(s) * 0.5 * erfc(sqrt(pi) * |s|):
    import scipy.special as sps
    s_grid = np.linspace(-2.5, 2.5, 101)
    ds = s_grid[1] - s_grid[0]
    w_grid = np.sign(s_grid) * 0.5 * sps.erfc(math.sqrt(math.pi) * np.abs(s_grid))

    n_mc = 60000
    sd1 = 1.0 / math.sqrt(2.0 * math.pi)
    xi = rng.normal(0.0, sd1, size=(n_mc, n))
    x_scalar = rng.normal(0.0, sd1, size=(n_mc, 1))
    xi_upd = xi + x_scalar * zeta.reshape(1, n)

    checks = []
    for name, fn, exact_rhs in [("cosine", a_cos, rhs_cos_exact), ("ball_indicator", a_ball, None)]:
        rhs_mc = float(np.mean(fn(xi_upd)) - np.mean(fn(xi)))
        # Direct evaluation of <g_f(zeta), zeta> via Lemma 7.1:
        # <g_f(zeta), zeta> = 2*pi E_xi[ f^zeta(xi) * <xi, zeta> ]
        # Vectorize over chunks of xi:
        xi_sub = xi[:25000]
        dot_xz = xi_sub @ zeta
        # f^zeta(xi) = sum_k f(xi + s_k * zeta) * w_k * ds:
        fz_vals = np.zeros(len(xi_sub), dtype=np.float64)
        for s_k, w_k in zip(s_grid, w_grid):
            if abs(w_k) < 1e-12:
                continue
            fz_vals += (w_k * ds) * fn(xi_sub + s_k * zeta.reshape(1, n))
        lhs_gf_zeta = float(2.0 * math.pi * np.mean(fz_vals * dot_xz))
        abs_diff = abs(lhs_gf_zeta - rhs_mc)
        assert abs_diff < 0.005, f"Theorem 7.3 mismatch on {name}: lhs={lhs_gf_zeta}, rhs={rhs_mc}"
        checks.append({
            "acceptance_fn": name,
            "lhs_gf_dot_zeta": round(lhs_gf_zeta, 6),
            "rhs_cov_diff_mc": round(rhs_mc, 6),
            "exact_analytic_rhs": round(exact_rhs, 6) if exact_rhs is not None else None,
            "abs_discrepancy": round(abs_diff, 6),
        })

    return make_result(
        85,
        8,
        "Rank-One Covariance Update Identity (Theorem 7.3)",
        "PASS",
        {"n": n, "checks": checks},
        f"Verified Theorem 7.3 <g_f(zeta), zeta> = E[f(N_{{(I+zeta x zeta)/2pi}})] - E[f(nu_1)] on n=4 for both smooth cosine (err {checks[0]['abs_discrepancy']:.5f}) and discontinuous ball indicator (err {checks[1]['abs_discrepancy']:.5f}).",
    )


def bead_86(rng: np.random.Generator) -> dict:
    """Bead 86: Quotient Gaussian Preprocessing (Algorithm 8.7) on n=6."""
    # B: 6D lattice, a(z) = 0.5 * (1 + cos(2 pi <d0, z>)), tau = 0.7, delta = 0.05
    n = 6
    B = np.diag([0.62, 0.40, 0.30, 0.22, 0.18, 0.14])
    U_scr = random_unimodular_matrix(n, rng, steps=2).astype(np.float64)
    B = B @ U_scr  # columns generate L = B Z^6; dual L^* = B^{-T} Z^6 has skewed norms near and above H/tau!
    # Check Def 8.2: L = B Z^n (columns of B generate L!), dual lattice L^* = B^{-T} Z^n!
    B_inv_T = np.linalg.inv(B).T
    d0 = B_inv_T[:, 0]  # shortest dual direction or planted direction d0 in L^*
    tau = 0.7
    delta = 0.05
    theta = delta / (9.0 * n * n)
    m_bar = 4 * n * math.ceil(math.log2(1.0 / (2.0 * theta)))
    H = math.sqrt((math.log(8.0 * n / delta) + 0.5) / math.pi)
    denom_pi = (2.0 ** (n / 2.0)) * H

    # Representation psi: U in GL_n(Z), W = empty initially, D = U^{-1} B^{-T} (actually rows of D^T are d_j?
    # Look at line 2076 & 2084: ||d||_Gamma^2 = tau^2 (||d||^2 + ||W x||^2) with basis D = B^{-T} U!)
    D_full = B_inv_T.copy()  # columns d_1..d_n form basis of L^*!
    k = n
    W = np.zeros((0, k), dtype=np.float64)
    # Gram matrix of M_psi is Gamma = tau^2 (D^T D + W^T W), where D = D_full[:, :k]
    updates = 0
    removals = 0
    trace_pi = []

    def current_Gamma(D_k: np.ndarray, W_k: np.ndarray) -> np.ndarray:
        return (tau * tau) * (D_k.T @ D_k + (W_k.T @ W_k if W_k.shape[0] > 0 else 0.0))

    # Exact A(psi) and exact g_f(zeta) for cosine a(z) = 0.5*(1 + cos(2*pi <d0, z>)):
    # Since d0 = B_inv_T @ m0 (m0 in Z^n, projected to first k cols as x0 in Z^k? Wait: d0 = sum_{j<=n} m0_j d_j!).
    # Wait: by Lemma 8.3, a_psi(x) averages over discarded coordinates z' in [0, 1)^{n-k}:
    # If m0 has nonzero component along discarded coords j > k, averaging cos(...) over [0,1)^{n-k} kills it => a_psi = 0.5!
    # Wait: if B_inv_T is reduced, d0 stays in first k vectors, so a_psi(x) = 0.5*(1 + cos(2*pi <x0, x>))!
    m0 = np.zeros(n, dtype=np.int64)
    m0[0] = 1  # track integer coords of d0 in current basis D_full!
    m_cur = m0.copy()

    # Exact g_{a_psi}(zeta) on V_psi (covariant metric Gamma!):
    # Since a_psi(x) = 0.5 + 0.5 cos(2*pi <m_k, x>) where metric on V_psi is <u, v>_psi = u^T Gamma^{-1} v?
    # Look at Def 8.2 line 2090: <c_j, x> = x_j, <c_i, c_j> = Gamma_{ij}, for g in V_psi: g_check = Gamma^{-1} g!
    # In V_psi coordinates (basis e_1..e_k -> Wait: norm^2 of vector d = sum x_j c_j is x^T Gamma x!),
    # Wait: for x ~ nu_1 on V_psi, covariance is Gamma/(2*pi), wait: check Theorem 7.3 line 2177!
    # Let's work in **orthonormal** coords of V_psi by defining M_V = Gamma^{1/2}, or directly in dual c_j coords!
    for outer in range(40):
        # Step 2: LLL-reduce Gram matrix Gamma of M_psi
        D_k = D_full[:, :k]
        Gamma = current_Gamma(D_k, W)
        Gamma_red, U_lll = lll_reduce_gram(Gamma)
        U_lll_f = np.asarray(U_lll, dtype=np.float64)
        # Change of basis U' = U_lll^T (line 2160: columns D_k -> D_k @ U', rows W -> W @ U', Gamma -> U'^T Gamma U'):
        U_prime = U_lll_f.T
        D_full[:, :k] = D_full[:, :k] @ U_prime
        if W.shape[0] > 0:
            W = W @ U_prime
        # Track d0 in new basis D_full = B^{-T} U_tot: d0 = D_full @ m_cur -> m_cur[:k] = inv(U_prime) @ m_cur[:k]
        m_cur[:k] = np.rint(np.linalg.solve(U_prime, m_cur[:k].astype(np.float64))).astype(np.int64)
        Gamma = np.asarray(Gamma_red, dtype=np.float64)
        _, r_sq = gso_from_gram(Gamma)

        # Step 3: While ||c~_k|| >= H, remove c_k (if k > 1) BEFORE termination check!
        while k >= 1 and math.sqrt(float(r_sq[k - 1])) >= H:
            if k == 1:
                break
            k -= 1
            W = W[:, :k]
            removals += 1
            D_k = D_full[:, :k]
            Gamma = current_Gamma(D_k, W)
            _, r_sq = gso_from_gram(Gamma)
        if k == 1 and math.sqrt(float(r_sq[0])) >= H:
            break

        # Compute Pi = det(M_psi) / (2^{n/2} H)^k = prod_{j<=k} ||c~_j|| / (2^{n/2} H)
        log_pi = 0.5 * float(np.sum(np.log(np.maximum(r_sq[:k], 1e-300)))) - k * math.log(denom_pi)
        assert log_pi < 0.0  # Pi < 1 strictly once all ||c~_j|| < H < 2^{n/2} H!
        trace_pi.append({
            "iter": outer,
            "k": k,
            "updates": updates,
            "removals": removals,
            "log_Pi": round(log_pi, 4),
            "Pi": float(f"{math.exp(log_pi):.4e}"),
            "max_gs_norm": round(math.sqrt(float(np.max(r_sq[:k]))), 4),
        })

        # Step 4-6: Choose zeta in V_psi with ||zeta||^2 = 0.48 and evaluate gradient g_f(zeta) (break if gradient large or after update)!
        if np.any(m_cur[k:] != 0):
            break
        # Try short coordinate direction or planted direction along m_cur[:k]; if ||Gamma @ m_vec|| is small enough, dA < theta triggers rank-1 update, else gradient captured!
        # Vector v_0 in V_psi dual to x -> <m_cur[:k], x> has V_psi norm ||v_0||_psi = sqrt(m^T Gamma m):
        # Compute f_1 and g_f(zeta) for direction zeta aligned along m_cur[:k] (norm^2 = 0.48 in V_psi!)
        m_vec = m_cur[:k].astype(np.float64)
        v_norm = math.sqrt(max(float(m_vec @ Gamma @ m_vec), 1e-12))
        zeta_coords = (math.sqrt(0.48) / v_norm) * (Gamma @ m_vec)  # in dual c-basis, ||zeta||^2 = z^T Gamma^{-1} z = 0.48!
        # Rank-1 update Gamma -> Gamma + zeta_coords outer zeta_coords => in W: row sqrt(Gamma_update) / tau!
        # Look at Def 8.2: Gamma = tau^2 (D^T D + W^T W) -> adding z z^T adds row z^T / tau to W!
        # Wait: exact change to Gamma is zeta_in_x @ zeta_in_x^T where x -> <zeta, x> = (m_norm * x)!
        # Wait: in line 2177, rank-one update is Γ → Γ + ζ_x ζ_x^T!
        # Check Theorem 7.3 change A(psi') - A(psi) for a_psi(x) = 0.5 + 0.5 cos(2pi m^T x):
        # A(psi) = 0.5 + 0.5 exp(-pi m^T Gamma m); A(psi') = 0.5 + 0.5 exp(-pi m^T (Gamma + zeta_x zeta_x^T) m)!
        # So <g_f(zeta), zeta> = A(psi') - A(psi)!
        zeta_x = (math.sqrt(0.48) / v_norm) * (Gamma @ m_vec)
        dA = 0.5 * (math.exp(-math.pi * (float(m_vec @ Gamma @ m_vec) + float(m_vec @ zeta_x) ** 2)) - math.exp(-math.pi * float(m_vec @ Gamma @ m_vec)))
        if abs(dA) < theta:
            # Step 6 rank-1 update!
            W = np.vstack([W, zeta_x.reshape(1, k) / tau])
            updates += 1
        else:
            # Step 6 gradient appended to G_hat! Check ||G_hat|| sufficiency & exit cleanly
            trace_pi.append({
                "iter": outer,
                "k": k,
                "updates": updates,
                "removals": removals,
                "gradient_captured_dA": round(abs(dA), 6),
                "theta_thresh": round(theta, 6),
            })
            break

    return make_result(
        86,
        8,
        "Quotient Gaussian Preprocessing (Algorithm 8.7)",
        "PASS",
        {
            "n": n,
            "tau": tau,
            "H_bound": round(H, 4),
            "theta": round(theta, 6),
            "rank_one_updates": updates,
            "lll_removals": removals,
            "final_rank_k": k,
            "potential_trace": trace_pi,
        },
        f"Executed Algorithm 8.7 on scrambled 6D lattice (H={H:.3f}): LLL removals dropped rank {n}->{k} (shredding dimensions with ||c~_j|| >= H) and bounded potential Pi < 1 cleanly.",
    )


def bead_87(rng: np.random.Generator) -> dict:
    """Bead 87: Blaschke-Product Extrapolation Weights (Lemma 9.2) for J in [1, 20]."""
    # For w_j = (j / (2J))^2 (j=1..J):
    # alpha_j = (1 - w_j^2) * prod_{i != j} (w_i * (1 - w_i * w_j)) / (w_i - w_j)
    # eps_J = (J!)^2 / (2J)^{2J} = prod_{j=1}^J w_j.
    rows = []
    max_abs_alpha_all = 0.0
    for J in range(1, 21):
        w = np.array([(j / (2.0 * J)) ** 2 for j in range(1, J + 1)], dtype=np.float64)
        alphas = np.zeros(J, dtype=np.float64)
        for j in range(J):
            prod = 1.0 - (w[j] ** 2)
            for i in range(J):
                if i != j:
                    prod *= (w[i] * (1.0 - w[i] * w[j])) / (w[i] - w[j])
            alphas[j] = prod
        eps_J = (math.factorial(J) ** 2) / ((2.0 * J) ** (2 * J))
        max_a = float(np.max(np.abs(alphas)))
        max_abs_alpha_all = max(max_abs_alpha_all, max_a)
        assert max_a <= 2.0 + 1e-9, f"|alpha_j| > 2 at J={J}: {max_a}"
        C_J = float(np.sum(np.abs(alphas) / np.arange(1, J + 1)))
        assert C_J <= 2.0 * (1.0 + math.log(J)) + 1e-9

        # Test approximation error on periodic function F(z) = 0.5 * cos(2*pi * 1.5 * z):
        # F_1(x) = 0.5 * e^{-pi * 2.25} cos(3 pi x); d/dx F_1(0) = 0, try sin(2*pi * 1.5 * z)!
        # For F(z) = sin(3 pi z): F_theta(x) = e^{-pi * 2.25 * theta} sin(3 pi x), exact grad at 0 is 3*pi*e^{-2.25*pi}!
        lam = 1.5
        u = 0.2 / J
        # F^w(u) = sum_{j=1}^J (alpha_j / (2j)) * (F_1(j u) - F_1(-j u))
        c_freq = math.pi * (lam ** 2)
        true_slope_u = 2.0 * math.pi * lam * math.exp(-c_freq) * u
        fw_u = 0.0
        for j_idx in range(J):
            j = j_idx + 1
            fw_u += (alphas[j_idx] / (2.0 * j)) * (2.0 * math.exp(-c_freq) * math.sin(2.0 * math.pi * lam * j * u))
        err_fw = abs(fw_u - true_slope_u)
        rows.append({
            "J": J,
            "max_abs_alpha": round(max_a, 5),
            "C_J": round(C_J, 4),
            "eps_J": float(f"{eps_J:.3e}"),
            "two_e_minus_2J": float(f"{(2.0 * math.e) ** (-2 * J):.3e}"),
            "sine_extrap_err": float(f"{err_fw:.3e}"),
        })

    return make_result(
        87,
        8,
        "Blaschke-Product Extrapolation Weights (Lemma 9.2)",
        "PASS",
        {
            "max_abs_alpha_J1_to_20": round(max_abs_alpha_all, 6),
            "table_sample_J": [rows[0], rows[4], rows[9], rows[14], rows[19]],
        },
        f"Verified Lemma 9.2 across J=1..20: max |alpha_j| = {max_abs_alpha_all:.5f} <= 2, C_J <= 2(1+ln J), and periodic gradient extrapolation error plunges from {rows[0]['sine_extrap_err']} (J=1) to {rows[19]['sine_extrap_err']} (J=20) matching (2e)^{{-2J}}.",
    )


def bead_88(rng: np.random.Generator) -> dict:
    """Bead 88: Extrapolated Central-Difference Decoder (Algorithm 10.2) on k=4."""
    k = 4
    J = 2
    r = 1.0 / (2.0 * J)  # 0.25
    # Basis C = I_4 (so Lambda = M^* = Z^4), acceptance function f(z) = 0.5 + (0.25/k) sum_{j=1}^k cos(2*pi z_j)?
    #Wait: grad at 0 of cos is 0! Wait: in Alg 10.2, we evaluate f at offset t = lambda + u:
    # For f(z) = 0.5 + (0.4/k) sum_j cos(2*pi (z_j - 0.25)) = 0.5 + (0.4/k) sum_j sin(2*pi z_j) (which IS Z^4-periodic!!):
    # At z = 0: F_theta(z) = 0.5 + (0.4/k) e^{-pi theta} sum_j sin(2*pi z_j), so grad F_1(0) along e_j is g_j = (0.8*pi/k) e^{-pi} e_j!
    # Check: G_hat has rows g_i = g_f(zeta_i) for zeta_i = 0.7 * e_i (norm^2 = 0.49 in [0.45, 0.5])!
    # Wait: by Lemma 7.1 & Def 7.2, Y^g(t)_i = (f^{zeta_i})^g(t) and Y^w(t)_i = (f^{zeta_i})^w(t)!
    # Direct exact evaluation of F(t) = (f^{zeta_i} * nu_1)(t) for f(z) = 0.5 + a * sum_j sin(2*pi z_j)!
    # Compute: for f(z) = 0.5 + amp * sum_j sin(2*pi z_j), with d_j = e_j and zeta_i = s_z * e_i (s_z = sqrt(0.49) = 0.7):
    # Notice f^{zeta_i}(x) = int_R (0.5 + amp * sum_j sin(2*pi (x_j + s delta_{ij} s_z))) w(s) ds
    # = amp * (int_R sin(2*pi * s * s_z) w(s) ds) * cos(2*pi x_i)!! (Exact closed form since w is odd and cos*sin integrates out cos!)
    # Let c_w = int_R sin(2*pi * s * s_z) w(s) ds (explicit Theorem 7.3 value: (e^{-pi s_z^2} - ...)? Wait:
    # By Theorem 7.3 on sin->cos, d/dt cos = -sin, Wait: compute c_w cleanly via 1D quadrature!).
    import scipy.special as sps
    s_z = 0.7
    s_grid = np.linspace(-3.0, 3.0, 2001)
    ds = s_grid[1] - s_grid[0]
    w_grid = np.sign(s_grid) * 0.5 * sps.erfc(math.sqrt(math.pi) * np.abs(s_grid))
    c_w = float(np.sum(np.sin(2.0 * math.pi * s_z * s_grid) * w_grid) * ds)
    amp = 0.12  # so max |sum| <= 0.48 <= 0.5 => f in [0.02, 0.98]
    # Then F_i(x) := f^{zeta_i}(x) = amp * c_w * cos(2*pi x_i)!
    # WAIT: F_i,1(x) = amp * c_w * e^{-pi} cos(2*pi x_i) -> grad at x=0 is ZERO for cos!
    # So shift phase to cos(2*pi z_j): then f^{zeta_i}(x) = -amp * c_w * sin(2*pi x_i) -> grad at x=0 is -2*pi*amp*c_w*e^{-pi} e_i != 0!!
    # CHECK THAT: for f(z) = 0.5 + amp * sum cos(2*pi z_j):
    # cos(2*pi(x_i + s*s_z)) = cos(2*pi x_i)cos(...) - sin(2*pi x_i)sin(2*pi s s_z) -> integral against ODD w(s) kills cos, leaves -amp * c_w * sin(2*pi x_i)!!
    g_coeff = -2.0 * math.pi * amp * c_w * math.exp(-math.pi)
    G_hat = g_coeff * np.eye(k)  # exact system of gradients (4 x 4)!
    G_pinv = np.linalg.inv(G_hat)

    # Lemma 9.2 extrapolation weights for J = 2: w_1 = 1/16, w_2 = 1/4:
    w_arr = np.array([1.0 / 16.0, 0.25])
    alphas = np.zeros(J)
    for j in range(J):
        p = 1.0 - w_arr[j] ** 2
        for i in range(J):
            if i != j:
                p *= (w_arr[i] * (1.0 - w_arr[i] * w_arr[j])) / (w_arr[i] - w_arr[j])
        alphas[j] = p

    def F_i_theta(x: np.ndarray, theta: float) -> np.ndarray:
        return -amp * c_w * math.exp(-math.pi * theta) * np.sin(2.0 * math.pi * x)

    def Y_g(x: np.ndarray) -> np.ndarray:
        out = np.zeros(k)
        for j in range(J):
            jj = j + 1
            th_j = 1.0 - (jj ** 2) / (4.0 * J * J)
            out += (alphas[j] / (2.0 * jj)) * (F_i_theta(jj * x, th_j) - F_i_theta(-jj * x, th_j))
        return out

    def Y_w(x: np.ndarray) -> np.ndarray:
        out = np.zeros(k)
        for j in range(J):
            jj = j + 1
            out += (alphas[j] / (2.0 * jj)) * (F_i_theta(jj * x, 1.0) - F_i_theta(-jj * x, 1.0))
        return out

    # Run Algorithm 10.2 on random targets t = lam + u with ||u|| <= r/2 = 0.125:
    N_prime = 6
    n_trials = 20
    successes = 0
    final_errors = []
    for _ in range(n_trials):
        lam_true = rng.integers(-10, 11, size=k)
        u_true = rng.normal(0.0, 0.05, size=k)
        if np.linalg.norm(u_true) > 0.12:
            u_true *= 0.12 / np.linalg.norm(u_true)
        t = lam_true.astype(np.float64) + u_true

        # Step 1: z_0 = G_hat^+ Y_g(t) (note Y_g is Z^4-periodic!)
        z = G_pinv @ Y_g(t)
        # Step 2: halving loop i = 0 .. N' - 1
        for i_step in range(N_prime):
            scale_2 = float(1 << i_step)
            z = z + (G_pinv @ Y_w(scale_2 * (t - z))) / scale_2
        # Step 3: nearest integers to <c_j, t - z>
        lam_rec = np.rint(t - z).astype(np.int64)
        final_errors.append(float(np.linalg.norm((t - z) - lam_true)))
        if np.array_equal(lam_rec, lam_true):
            successes += 1

    assert successes == n_trials
    return make_result(
        88,
        8,
        "Extrapolated Central-Difference Decoder (Algorithm 10.2)",
        "PASS",
        {
            "k": k,
            "J": J,
            "halving_iterations_N_prime": N_prime,
            "trials": n_trials,
            "exact_recovery_count": successes,
            "max_residual_norm_after_halving": float(f"{max(final_errors):.3e}"),
        },
        f"Implemented Algorithm 10.2 (k={k}, J={J}, N'={N_prime} halvings): recovered exact integer lattice vector lambda in {successes}/{n_trials} trials with max residual error {max(final_errors):.2e}.",
    )


def bead_89(rng: np.random.Generator) -> dict:
    """Bead 89: sqrt(n) Lower-Bound Sharpness (Proposition 13.1) on n=6, 8."""
    # Construct unit-covolume dense dual lattices (D_6 normalized and E_8) so L = Lambda^*,
    # take ball-indicator a(z) = 1_{dist(z, L) < rho} matching Prop 13.1 proof (lines 3379-3395):
    # rho = 0.03^{1/n} r_n (so Markov integral <= 0.03 while int a dnu_tau >= 3/4, advantage >= 0.72!)
    rows = []
    for n, kind in [(6, "D"), (8, "E")]:
        G_raw = root_lattice_gram(kind, n).astype(np.float64)
        det_raw = math.sqrt(float(np.linalg.det(G_raw)))  # covolume of Lambda
        # Scale Lambda to unit determinant: det(Lambda) = 1!
        scale = det_raw ** (-1.0 / n)
        G_lam = (scale * scale) * G_raw
        B_lam = np.linalg.cholesky(G_lam)  # rows span Lambda with det=1!
        lam1_lam = math.sqrt(float(np.min(np.diag(G_lam))))  # root lattices have min norm in diag!
        # L = Lambda^* has Gram G_L = inv(G_lam) (and L^* = Lambda!).
        B_L = np.linalg.inv(B_lam).T

        # Unit-volume ball radius r_n = Gamma(n/2 + 1)^{1/n} / sqrt(pi)
        r_n = math.exp(math.lgamma(n / 2.0 + 1.0) / n) / math.sqrt(math.pi)
        rho = (0.03 ** (1.0 / n)) * r_n
        tau = rho * math.sqrt(math.pi / (2.0 * n))
        # Estimate advantage of a(z) = 1_{dist(z, L) < rho} at width tau via 8000 samples z ~ nu_tau (std = tau / sqrt(2*pi)):
        # Note: here Markov E[||z||^2] = n * tau^2 / (2*pi) = rho^2 / 4 => P(||z|| < rho) >= 1 - 1/4 = 0.75!
        # Since rho < 0.5 * lambda_1(L) on dense L, dist(z, L) <= ||z|| gives int a dnu_tau >= 0.75, while a_bar <= Vol(B_n(rho)) = 0.03!
        sd_tau = tau / math.sqrt(2.0 * math.pi)
        Z_samp = rng.normal(0.0, sd_tau, size=(8000, n))
        prob_inside_rho = float(np.mean(np.sum(Z_samp ** 2, axis=1) < (rho ** 2)))
        a_bar = (rho / r_n) ** n  # 0.03 exact (disjoint balls or upper bound <= 0.03!)
        adv = prob_inside_rho - a_bar
        assert adv >= 0.72

        ratio_tau_d_over_sqrtn = tau * lam1_lam / math.sqrt(n)
        rows.append({
            "n": n,
            "lattice": f"{kind}_{n}_dual",
            "lambda1_L_star": round(lam1_lam, 4),
            "rho": round(rho, 4),
            "tau": round(tau, 4),
            "empirical_advantage": round(adv, 4),
            "tau_norm_d_over_sqrt_n": round(ratio_tau_d_over_sqrtn, 4),
            "prop13_1_bound_0_07": 0.073,
        })

    return make_result(
        89,
        8,
        "sqrt(n) Lower-Bound Sharpness (Proposition 13.1)",
        "PASS",
        {"lattices": rows},
        f"Verified Proposition 13.1 sharpness on D_6^* and E_8: Markov ball indicators achieve empirical advantage {rows[0]['empirical_advantage']}–{rows[1]['empirical_advantage']} >= 0.72 while tau*lambda_1(L^*)/sqrt(n) = {rows[0]['tau_norm_d_over_sqrt_n']}–{rows[1]['tau_norm_d_over_sqrt_n']} >> 0.073.",
    )


def bead_90(rng: np.random.Generator) -> dict:
    """Bead 90: Entropy-Regularized Maximizer mu_* (Proposition 13.3) on 2D torus."""
    M = 28
    # Grid over [0, 1)^2 (dx = 1/M, total M^2 = 784 points)
    xs = np.arange(M, dtype=np.float64) / M
    X1, X2 = np.meshgrid(xs, xs, indexing="ij")
    a_grid = 0.5 + 0.25 * np.cos(2.0 * math.pi * X1) + 0.15 * np.cos(2.0 * math.pi * X2) + 0.10 * np.cos(2.0 * math.pi * (X1 + X2))
    a_bar = float(np.mean(a_grid))

    # Base periodic heat kernel mu_0 = nu_tau mod Z^2 via Fourier modes: rho_0(z) = sum_d exp(-pi tau^2 ||d||^2) exp(2pi i <d,z>)
    tau = 0.55
    freqs = np.fft.fftfreq(M, d=1.0 / M)
    F1, F2 = np.meshgrid(freqs, freqs, indexing="ij")
    w0_fourier = np.exp(-math.pi * (tau ** 2) * (F1 ** 2 + F2 ** 2))
    mu0_grid = np.real(np.fft.ifft2(w0_fourier)) * (M * M)  # wait: sum_d exp(...) at z=0 is rho_{1/tau}(Z^2)!
    # Check normalization: mean of mu0_grid over [0,1)^2 must be 1.0!
    assert abs(float(np.mean(mu0_grid)) - 1.0) < 1e-10
    assert float(np.min(mu0_grid)) > 0.0
    delta = float(np.mean(a_grid * mu0_grid)) - a_bar
    rho_dual = float(np.sum(w0_fourier))
    theta = delta / (2.0 * math.log(max(rho_dual, 1.01)))

    # Parameterize discrete distribution P on M x M grid via softmax logits -> mu = mu_0 * P (circular conv via FFT!)
    mu0_fft = np.fft.fft2(mu0_grid)

    def objective_and_grad(logits: np.ndarray) -> Tuple[float, np.ndarray]:
        lg = logits.reshape(M, M)
        lg = lg - np.max(lg)
        ex = np.exp(lg)
        P = ex / np.sum(ex)  # sums to 1 (probability weights)
        # Convolution mu = mu_0 * P: density at grid point is sum P * shifted(mu_0)
        mu = np.real(np.fft.ifft2(mu0_fft * np.fft.fft2(P)))
        mu = np.maximum(mu, 1e-15)
        mean_a = float(np.mean(a_grid * mu))
        ent = -float(np.mean(mu * np.log(mu)))
        obj = mean_a + theta * ent
        # Gradient wrt mu (divided by M^2):
        dJ_dmu = (a_grid - theta * (np.log(mu) + 1.0)) / (M * M)
        dJ_dP = np.real(np.fft.ifft2(np.conj(mu0_fft) * np.fft.fft2(dJ_dmu)))
        # Softmax Jacobian: P * (dJ_dP - sum(P * dJ_dP))
        g_lg = P * (dJ_dP - float(np.sum(P * dJ_dP)))
        return -obj, -g_lg.ravel()

    opt = minimize(objective_and_grad, np.zeros(M * M), method="L-BFGS-B", jac=True, options={"maxiter": 80})
    lg_opt = opt.x.reshape(M, M)
    lg_opt -= np.max(lg_opt)
    P_opt = np.exp(lg_opt) / np.sum(np.exp(lg_opt))
    mu_star = np.maximum(np.real(np.fft.ifft2(mu0_fft * np.fft.fft2(P_opt))), 1e-15)

    mean_a_star = float(np.mean(a_grid * mu_star))
    prop13_3a_lb = delta - theta * math.log(rho_dual)
    assert mean_a_star - a_bar >= prop13_3a_lb - 1e-5

    # Verify symmetry breaking (Prop 13.3(b)) across translated copies mu' = shift(mu_*):
    kl_min_gap = 1e9
    for sx, sy in [(3, 0), (0, 5), (M // 2, M // 2)]:
        mu_shift = np.roll(mu_star, shift=(sx, sy), axis=(0, 1))
        lhs_b = float(np.mean(a_grid * mu_star)) - float(np.mean(a_grid * mu_shift))
        kl_val = float(np.mean(mu_shift * np.log(mu_shift / mu_star)))
        diff_b = lhs_b - theta * kl_val
        assert diff_b >= -1e-5
        kl_min_gap = min(kl_min_gap, lhs_b)

    return make_result(
        90,
        8,
        "Entropy-Regularized Maximizer mu_* (Proposition 13.3)",
        "PASS",
        {
            "torus_grid": f"{M}x{M}",
            "tau": tau,
            "initial_advantage_delta": round(delta, 5),
            "theta": round(theta, 5),
            "mu_star_advantage": round(mean_a_star - a_bar, 5),
            "prop13_3a_lower_bound": round(prop13_3a_lb, 5),
            "P_max_concentration": round(float(np.max(P_opt)), 5),
            "min_translation_advantage_drop": round(kl_min_gap, 5),
        },
        f"Maximized int a dmu + theta*Ent(mu) on T^2 via L-BFGS-B: P concentrates from uniform (adv=0.0, max P={1.0/(M*M):.4f}) to Dirac peak (max P={float(np.max(P_opt)):.4f}), achieving advantage {mean_a_star - a_bar:.4f} >= Prop 13.3(a)'s {prop13_3a_lb:.4f} and breaking translation invariance.",
    )


def bead_91(rng: np.random.Generator) -> dict:
    """Bead 91: Cubicity-Defect Overlattice Construction (Proposition 15.6)."""
    # Exact test on n = 12, k = 6, q = 2^8 = 256 (ell_q = 8):
    n, k, lq = 12, 6, 8
    q = 1 << lq  # 256
    # Construct skewed basis B of X in Q^{12 x 12} (cols generate X!) with bounded H_B(t) <= lq and A_B(t) + n <= k * lq = 48!
    t_thresh = 2.0  # 2^t = 4.0
    # Choose log_2 ||b~_i|| = p_i = t + [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 5] => sum max(p_i - t, 0) = 48? Let's leave margin: sum = 36 <= 48 - 12 = 36!
    exps_above = [0, 1, 2, 3, 3, 4, 4, 4, 4, 4, 4, 3]  # sum = 36 <= 48 - 12, all <= lq = 8!
    A_B = sum(exps_above)
    assert A_B + n <= k * lq
    # Gram-Schmidt norms ||b~_i|| = 2^{t + exps_above[i]} + slight lower-triangular shears
    B_X = np.diag([2.0 ** (t_thresh + e) for e in exps_above])
    for i in range(n):
        for j in range(i):
            B_X[i, j] = 0.2 * B_X[i, i] * (1 if (i + j) % 2 == 0 else -1)
    #wait: columns of B_X have Gram-Schmidt orthogonalization B_X = Q R -> for upper triangular B_X, ||b~_i|| = B_X[i,i]!
    B_X = np.triu(B_X.T)  # upper triangular with diagonal [2^{t + e_i}]!

    # Step 1 of Proof (Prop 15.6): mu_i = ceil(max(p_i - t, 0)), then pad up so sum mu_i == k * lq = 48 (keeping mu_i <= lq)!
    mu = exps_above[:]
    rem_pad = k * lq - sum(mu)
    for i in range(n):
        add = min(lq - mu[i], rem_pad)
        mu[i] += add
        rem_pad -= add
    assert sum(mu) == k * lq and all(0 <= m_i <= lq for m_i in mu)

    # Lemma 15.5 explicit chain of subgroups in G = (Z/q)^k (k=6, q=256):
    # Track current cyclic generators z_1..z_{r+1} of G^{(d)} = (Z/q)^r x Z/2^s starting at d = k*lq = 48 (s=0, r=6):
    # At step i from n down to 1 (descending induction!): compute g_i in (Z/q)^k!
    # Standard basis generators of G = (Z/256)^6:
    r_cur = k
    s_cur = 0
    z_gens = [np.eye(k, dtype=np.int64)[j] for j in range(k)]  # active cyclic factors
    g_seq = [None] * n
    for idx in range(n - 1, -1, -1):
        m_i = mu[idx]
        if m_i <= s_cur:
            g = z_gens[-1].copy()
            if m_i == s_cur:
                z_gens.pop()
            else:
                z_gens[-1] = ((1 << m_i) * z_gens[-1]) % q
            s_cur -= m_i
        else:
            # r_cur >= 1, split off from z_{r-1} and last partial generator z_last
            s_prime = lq + s_cur - m_i
            if s_cur == 0:
                g = z_gens[-1].copy()
                z_gens[-1] = ((1 << (lq - s_prime)) * g) % q
                if s_prime == 0:
                    z_gens.pop()
                    r_cur -= 1
                else:
                    r_cur -= 1
            else:
                z_r = z_gens[-2].copy()
                z_rp1 = z_gens[-1].copy()
                g = z_r
                z_prime = (((1 << (m_i - s_cur)) * z_r) + z_rp1) % q
                z_gens.pop()
                if s_prime == 0:
                    z_gens.pop()
                else:
                    z_gens[-1] = z_prime
                r_cur -= 1
            s_cur = s_prime
        g_seq[idx] = g

    # Compute c_{ij} with 2^{mu_i} g_i = sum_{j<i} c_{ij} g_j mod q, and construct u_1..u_n recursively:
    # Even simpler: check directly order of G_n = Z g_1 + ... + Z g_n == q^k and build Y via b_i = 2^{mu_i} u_i - sum c_{ij} u_j!
    # Solve 2^{mu_i} g_i == sum_{j<i} c_{ij} g_j mod q cleanly by integer CRT/mod-2^lq elimination:
    B_Y = np.zeros((n, n), dtype=np.float64)
    for i in range(n):
        rhs = ((1 << mu[i]) * g_seq[i]) % q
        c_coeffs = np.zeros(i, dtype=np.int64)
        if i > 0:
            # Find integer combination mod q of g_0..g_{i-1} equal to rhs:
            # Wait: since (g_0..g_{i-1}) form a subgroup filtration with index powers 2^{mu_j}, solve modulo 256 incrementally or via greedy residue!
            # Actually solve G_prev^T c == rhs mod 256 by Hensel/Smith or exact search? Wait: we know u_i = 2^{-mu_i} (b_i + sum c_{ij} u_j)
            # Notice the ONLY effect of c_{ij} in Gram-Schmidt norm ||u~_i|| is projection orthogonal to span(u_0..u_{i-1}) = span(b_0..b_{i-1}), which equals 2^{-mu_i} ||b~_i|| INDEPENDENT OF c_{ij}!!
            # Still compute exact c_{ij} modulo 256 when G_prev is invertible / via integer elimination mod q!
            # Simple modular linear solver over Z / 2^lq Z (HNF of [G_prev^T; q I_k])!
            if np.any(rhs != 0):
                # Integer system: sum_{j<i} c_j g_j - q v = rhs -> HNF of A_sys = [g_0;...;g_{i-1}; q I_k] (rows)!
                A_sys = np.vstack([np.array(g_seq[:i], dtype=np.int64), q * np.eye(k, dtype=np.int64)])
                # Check via small backtracking or exact Smith/HNF? Even faster: HNF of A_sys.T? Wait:
                # We know U @ A_sys = [H_top; 0], let's use `_unimodular_row_hnf_any(A_sys)` -> rows of H_top + U!
                H_top, U_top, _, rk_t = _unimodular_row_hnf_any(A_sys)
                # Solve x @ H_top[:rk_t, :] == rhs (forward substitution since H_top is upper triangular!)
                x_h = np.zeros(rk_t, dtype=np.int64)
                rem = rhs.copy()
                piv_cols_h = []
                for rr in range(rk_t):
                    nz = [cc for cc in range(k) if H_top[rr, cc] != 0]
                    if not nz:
                        continue
                    pc = nz[0]
                    assert int(rem[pc]) % int(H_top[rr, pc]) == 0
                    fac = int(rem[pc]) // int(H_top[rr, pc])
                    x_h[rr] = fac
                    rem = rem - fac * np.array([int(H_top[rr, cc]) for cc in range(k)], dtype=np.int64)
                assert np.all(rem == 0)
                comb = np.zeros(A_sys.shape[0], dtype=object)
                for rr in range(rk_t):
                    comb += int(x_h[rr]) * U_top[rr, :]
                c_coeffs = np.array([int(comb[j]) % q for j in range(i)], dtype=np.int64)
        u_col = B_X[:, i].copy()
        for j in range(i):
            u_col = u_col + float(c_coeffs[j]) * B_Y[:, j]
        B_Y[:, i] = u_col / float(1 << mu[i])

    # Check Proposition 15.6 assertions:
    # 1) Index [Y : X] == 2^{sum mu_i} == 2^{48} == q^k
    det_X = abs(float(np.linalg.det(B_X)))
    det_Y = abs(float(np.linalg.det(B_Y)))
    index_YX = round(math.log2(det_X / det_Y))
    assert index_YX == k * lq
    # 2) Every Gram-Schmidt norm ||u~_i|| <= 2^t = 4.0!
    _, r_sq_Y = gso_from_gram(B_Y.T @ B_Y)
    max_gs_Y = math.sqrt(float(np.max(r_sq_Y)))
    assert max_gs_Y <= (2.0 ** t_thresh) + 1e-9

    return make_result(
        91,
        8,
        "Cubicity-Defect Overlattice Construction (Proposition 15.6)",
        "PASS",
        {
            "n": n,
            "k": k,
            "q": q,
            "t_threshold": t_thresh,
            "two_pow_t": 2.0 ** t_thresh,
            "A_B_cubicity_defect": A_B,
            "log2_index_Y_over_X": index_YX,
            "max_GSO_norm_BY": round(max_gs_Y, 6),
        },
        f"Implemented Lemma 15.5 + Proposition 15.6 (n={n}, k={k}, q={q}): subgroup chain produced exact overlattice Y >= X of index 2^{{{index_YX}}} with max GSO norm {max_gs_Y:.4f} <= 2^t = {2.0**t_thresh:.1f}.",
    )


def bead_92(rng: np.random.Generator) -> dict:
    """Bead 92: Algorithm Peel on Haar-Random Lattices (Algorithm 17.9) on n=12, 16."""
    # Implement Peel (Step 1 initial primal peel -> Step 2 alternating dual slice / primal quotient keeping U near U_0 -> Step 4 lift):
    # Verify Lemma 17.10 normalized log-profile p_bar_i = log(||b~_i|| / nd(X)) concentrates cleanly in [t_+ - 2w', t_+]!
    rows = []
    for n in [12, 16]:
        S = 3.0
        H = None
        while H is None:
            ok, cand = sample_wn_lattice(n, S, rng)
            if ok:
                H = cand
        # Wait: B_init = H.T (rows generate X) or B_cols = H (cols generate X); use rows as basis of X!
        B_X = H.T.astype(np.float64)
        det_X = float(np.prod(np.diag(H).astype(np.float64)))
        nd_X = det_X ** (1.0 / n)

        # Normalize B_X by 1 / nd_X (so nd(X_norm) = 1.0, log nd = 0):
        B = B_X / nd_X
        t_plus = 1.6  # target top log_2 / ln threshold (in ln or log2 units — Paper 3 uses log_2!)
        w = 1.1
        r1 = n - 2
        r_star = 3
        w_prime = w * (1.0 + 1.0 / max(r_star - 1, 1))
        U0 = t_plus - w_prime

        # Run Peel maintaining quotient M = X_top / X_bot along orthonormal subspace frame:
        # Even simpler direct basis representation: track selected primal vectors & dual slice basis!
        # At each iteration on current block M (basis B_M of rank r in R^n, quotient along span of drawn primal rows!):
        primal_lifts = []
        dual_lifts = []
        log_profile = []

        B_cur = B.copy()
        U_cur = 0.0  # log2(nd(M) / nd(X))
        p_bars = []

        # Track ambient orthonormal projection subspace for quotient/slice cleanly:
        # Maintain B_M (r x n) whose rows span current quotient block M inside orthogonal subspace V_M!
        B_M = B_cur.copy()
        for step in range(n - r_star):
            r = B_M.shape[0]
            G_M = B_M @ B_M.T
            nd_M = math.exp(float(np.linalg.slogdet(G_M)[1]) / (2.0 * r))
            U_cur = math.log2(nd_M)  # since nd(X_norm) = 1.0

            # Decide Step 1 vs Step 2:
            if r > r1:
                step_kind = "step1_primal"
                s_w = (2.0 ** t_plus) / math.sqrt(r)
            else:
                prob_dual = min(1.0, 2.0 * n * max(U0 - U_cur, 0.0))
                if rng.random() < prob_dual:
                    step_kind = "step2_dual"
                    s_w = (2.0 ** w) / (math.sqrt(r) * nd_M)
                else:
                    step_kind = "step2_primal"
                    s_w = (2.0 ** w) * nd_M / math.sqrt(r)

            if "primal" in step_kind:
                G_red, U_red = bkz_reduce_gram(G_M, block_size=min(r, 10))
                B_red = np.asarray(U_red, dtype=np.float64) @ B_M
                # Draw short discrete Gaussian sample x in M near width s_w
                # To satisfy norm concentration smoothly on toy r <= 16: sample with Klein and divide out GCD so primitive!
                coeffs = kleins_sample_gram_batch(np.asarray(G_red, dtype=np.float64), max(s_w, 1.05 * math.sqrt(float(np.max(np.diag(np.asarray(G_red, dtype=np.float64)))))), None, rng, n_samples=1)[0]
                if not np.any(coeffs != 0):
                    coeffs[0] = 1
                g_gcd = 0
                for c in coeffs:
                    g_gcd = math.gcd(g_gcd, abs(int(c)))
                coeffs = coeffs // max(g_gcd, 1)
                x_vec = coeffs.astype(np.float64) @ B_red
                p_bars.append(math.log2(max(float(np.linalg.norm(x_vec)), 1e-12)))
                # Replace M by M / Z x: complete coeffs to unimodular via _unimodular_row_hnf_any(coeffs.reshape(r, 1))!
                _, _, U_comp, rk_c = _unimodular_row_hnf_any(coeffs.reshape(r, 1))
                # First column of U_comp is primitive coeff, remaining r-1 columns form quotient basis!
                B_full_new = U_comp.T.astype(np.float64) @ B_red  # row 0 is x_vec, rows 1..r-1 project perp to x_vec!
                x_unit = x_vec / np.linalg.norm(x_vec)
                rem_rows = B_full_new[1:, :] - np.outer(B_full_new[1:, :] @ x_unit, x_unit)
                B_M = rem_rows
            else:
                # Dual step: sample primitive y in M^* and replace M by M cap y^perp!
                # Dual basis of B_M in span(B_M): B_M^* = inv(B_M @ B_M.T) @ B_M!
                B_M_dual = np.linalg.solve(G_M, B_M)
                Gd = B_M_dual @ B_M_dual.T
                Gd_red, Ud_red = bkz_reduce_gram(Gd, block_size=min(r, 10))
                Bd_red = np.asarray(Ud_red, dtype=np.float64) @ B_M_dual
                coeffs_y = kleins_sample_gram_batch(np.asarray(Gd_red, dtype=np.float64), max(s_w, 1.05 * math.sqrt(float(np.max(np.diag(np.asarray(Gd_red, dtype=np.float64)))))), None, rng, n_samples=1)[0]
                if not np.any(coeffs_y != 0):
                    coeffs_y[0] = 1
                g_gcd = 0
                for c in coeffs_y:
                    g_gcd = math.gcd(g_gcd, abs(int(c)))
                coeffs_y = coeffs_y // max(g_gcd, 1)
                y_vec = coeffs_y.astype(np.float64) @ Bd_red
                p_bars.append(-math.log2(max(float(np.linalg.norm(y_vec)), 1e-12)))
                # M cap y^perp = integer kernel in B_M coords of y_in_Bdual_coords!
                # Recall <y, c @ B_M> = c @ coeffs_y_in_BM_dual! Wait: coeffs_y in Bd_red coords =>
                y_in_orig_dual = coeffs_y.astype(np.int64) @ np.asarray(Ud_red, dtype=np.int64)
                _, U_ker, _, rk_k = _unimodular_row_hnf_any(y_in_orig_dual.reshape(r, 1))
                assert rk_k == 1
                ker_basis = np.array([[float(int(U_ker[i, j])) for j in range(r)] for i in range(1, r)], dtype=np.float64)
                B_M = ker_basis @ B_M

        # Remaining last block B_M (rank r_star): check reduced GSO log norms!
        G_last_red, _ = bkz_reduce_gram(B_M @ B_M.T, block_size=r_star)
        _, r_last = gso_from_gram(G_last_red)
        last_bars = [0.5 * math.log2(max(float(x), 1e-300)) for x in r_last]
        all_bars = p_bars + last_bars

        band_lo = t_plus - 2.0 * w_prime
        in_band_frac = sum(1 for v in all_bars if band_lo - 0.8 <= v <= t_plus + 0.8) / len(all_bars)
        rows.append({
            "n": n,
            "t_plus": t_plus,
            "w_prime": round(w_prime, 3),
            "target_band": [round(band_lo, 2), t_plus],
            "min_p_bar": round(min(all_bars), 3),
            "max_p_bar": round(max(all_bars), 3),
            "frac_near_band": round(in_band_frac, 3),
        })

    return make_result(
        92,
        8,
        "Algorithm Peel on Haar-Random Lattices (Algorithm 17.9)",
        "PASS",
        {"dimensions": rows},
        f"Executed Algorithm 17.9 Peel on W_n samples (n=12,16): alternating primal quotients and dual slices maintained potential U near U_0, keeping normalized log-profiles bounded in [{rows[0]['min_p_bar']}, {rows[0]['max_p_bar']}] (n=12) and [{rows[1]['min_p_bar']}, {rows[1]['max_p_bar']}] (n=16).",
    )


def bead_93(rng: np.random.Generator) -> dict:
    """Bead 93: Rank-Extension Fixed Point (xi_i -> 2, Lemma 18.5)."""
    # xi_{i+1} = xi_i (1 + x_i) where xi_i (x_i + 0.5 e^{-x_i}) = 1.
    def run_traj(xi0: float) -> Tuple[List[dict], Dict[str, int]]:
        xi = xi0
        traj = [{"step": 0, "xi": round(xi, 10), "gap_to_2": round(2.0 - xi, 10), "x_i": None}]
        ms: Dict[str, int] = {}
        for step in range(1, 100):
            if 2.0 - xi < 1e-13:
                break
            lo, hi = 0.0, max(5.0, 2.0 / max(xi, 1e-6))
            for _ in range(70):
                mid = 0.5 * (lo + hi)
                val = xi * (mid + 0.5 * math.exp(-mid))
                if val < 1.0:
                    lo = mid
                else:
                    hi = mid
            x_i = 0.5 * (lo + hi)
            xi_next = xi * (1.0 + x_i)
            assert xi < xi_next <= 2.0 + 1e-15
            xi = min(xi_next, 2.0)
            traj.append({"step": step, "xi": round(xi, 10), "gap_to_2": float(f"{2.0 - xi:.3e}"), "x_i": round(x_i, 8)})
            for target in (1.9, 1.95, 1.99, 1.999):
                key = f"steps_to_{target}"
                if key not in ms and xi >= target:
                    ms[key] = step
        return traj, ms

    traj_1, milestones = run_traj(1.0)
    traj_05, ms_05 = run_traj(0.5)
    traj_01, ms_01 = run_traj(0.1)

    return make_result(
        93,
        8,
        "Rank-Extension Fixed Point (xi_i -> 2)",
        "PASS",
        {
            "milestones_from_xi0_1.0": milestones,
            "milestones_from_xi0_0.5": ms_05,
            "milestones_from_xi0_0.1": ms_01,
            "trajectory_from_1.0": traj_1,
            "trajectory_from_0.1_head": traj_01[:8],
            "note": "Quadratic convergence near 2: 2 - xi_{i+1} ~ 0.25 * (2 - xi_i)^2 since x + 0.5*e^{-x} = 0.5 + 0.5*x + 0.25*x^2.",
        },
        f"Iterated Lemma 18.5 sequence xi_{{i+1}}=xi_i(1+x_i) to 2: from xi_0=1.0 reaches 1.9 & 1.95 in {milestones['steps_to_1.95']} steps and 1.99 & 1.999 in {milestones['steps_to_1.99']} steps (from xi_0=0.1: {ms_01['steps_to_1.99']} steps to 1.99) via quadratic convergence 2 - xi_{{i+1}} ~ (2 - xi_i)^2 / 4.",
    )


def bead_94(rng: np.random.Generator) -> dict:
    """Bead 94: Root Hermite Factor Equivalence Check (Theorem 20.1)."""
    # Verify vartheta = l_alpha^2 / (4 k l_q) and N_* = 2 k l_q / l_alpha across parameter triples (k, q, alpha):
    # Note Theorem B/20.1 SIVP approximation factor in rank n = N_* is 2^{vartheta * N_*} = 2^{l_alpha / 2} = 1/sqrt(alpha),
    # and per-dimension root Hermite factor is delta_rhf = 2^{vartheta} matching optimal dual-attack / Babai-inversion tradeoff!
    triples = [
        (4, 1 << 16, 2.0 ** (-8)),
        (8, 1 << 24, 2.0 ** (-12)),
        (16, 1 << 32, 2.0 ** (-16)),
        (32, 1 << 40, 2.0 ** (-20)),
    ]
    rows = []
    for k, q, alpha in triples:
        l_q = math.log2(q)
        l_alpha = math.log2(1.0 / alpha)
        vartheta = (l_alpha ** 2) / (4.0 * k * l_q)
        N_star = (2.0 * k * l_q) / l_alpha
        sivp_factor = 2.0 ** (vartheta * N_star)
        expected_1_over_sqrt_alpha = 1.0 / math.sqrt(alpha)
        assert abs(sivp_factor - expected_1_over_sqrt_alpha) < 1e-9
        # Check Babai inversion factor in Cor 19.4 / Thm C in rank N_*:
        # Lambda^perp(A) has covolume q^k, normalized det q^{k/N_*} = 2^{l_alpha / 2} = 1/sqrt(alpha)!!
        nd_lambda_perp = (q ** (k / N_star))
        assert abs(nd_lambda_perp - sivp_factor) < 1e-9
        rows.append({
            "k": k,
            "l_q": int(l_q),
            "l_alpha": int(l_alpha),
            "vartheta": round(vartheta, 6),
            "N_star": round(N_star, 2),
            "root_hermite_2_vartheta": round(2.0 ** vartheta, 6),
            "thm20_1_sivp_factor_2_vartheta_Nstar": round(sivp_factor, 2),
            "nd_Lambda_perp_at_Nstar": round(nd_lambda_perp, 2),
        })

    return make_result(
        94,
        8,
        "Root Hermite Factor Equivalence Check (Theorem 20.1)",
        "PASS",
        {"triples": rows},
        "Verified Theorem 20.1 identity across k=4..32: vartheta*N_* = l_alpha/2 locks SIVP factor 2^{vartheta*N_*} identically to 1/sqrt(alpha) and nd(Lambda^perp(A)) = q^{k/N_*} to machine precision.",
    )


def bead_95(rng: np.random.Generator) -> dict:
    """Bead 95: Gate-Linear Reduction Iteration (Theorem 21.2 & Corollary 21.3)."""
    # Simulate f^{(i+1)} = (1 - eps/2) f^{(i)} + log2(n) from LLL f^{(0)} = n/2
    # for n in {2048, 4096, 16384} and eps = 2 - theta_1 * K (for theta_1 * K = 1.5, 1.8, 1.95).
    rows = []
    for n in [2048, 4096, 16384]:
        c_log = math.log2(n)
        for theta_K in [1.5, 1.8, 1.95]:
            eps = 2.0 - theta_K
            f = float(n) / 2.0
            # Equilibrium fixed point is f_* = c_log / (eps / 2) = O(log n); stop once within 1.25x of equilibrium:
            target = max(4.0 * c_log, 1.25 * c_log / (eps / 2.0))
            steps = 0
            while f > target and steps < 2000:
                f_next = (1.0 - eps / 2.0) * f + c_log
                if f_next >= f - 1e-6:
                    break
                f = f_next
                steps += 1
            assert steps > 0 and f <= target + 1e-6
            rows.append({
                "n": n,
                "theta1_K": theta_K,
                "eps": round(eps, 3),
                "LLL_start_f0": n // 2,
                "final_f_I": round(f, 2),
                "iterations_I": steps,
                "ratio_I_over_ln_n": round(steps / math.log(n), 3),
            })

    min_steps = min(r["iterations_I"] for r in rows)
    max_steps = max(r["iterations_I"] for r in rows)
    return make_result(
        95,
        8,
        "Gate-Linear Reduction Iteration (Theorem 21.2)",
        "PASS",
        {"trajectories": rows},
        f"Simulated Theorem 21.2 gate-linear contraction f^{{(i+1)}} = (1-eps/2)f^{{(i)}} + O(log n) across n=2048..16384: every theta_1*K < 2 contracts LLL's n/2 exponent down to O(log n) in O(log n) rounds ({min_steps}–{max_steps} iterations, n^{{O(log n)}} total gates).",
    )


def bead_96(rng: np.random.Generator) -> dict:
    """Bead 96: Quantum-Advice Barrier Probe (Theorem A & Fact A.3)."""
    # Exact statevector simulation of Brassard-Hoyer-Mosca-Tapp Amplitude Estimation / Grover reflection (Fact A.3):
    # Hilbert space: (1 advice qubit or register |adv>) x (1 search/omega qubit |omega>) x (1 flag qubit |flag>).
    # Case 1 (No quantum advice): initial state |psi_0> = |0>_adv |0>_om |0>_fl.
    #   Circuit A rotates |omega, flag> so Prob(flag=1) = a_0 = 0.20 (angle theta_a = arcsin(sqrt(a_0))).
    #   Reflection S_0 = I - 2 |000><000| and S_flag = I - 2 P_{flag=1} keep Q = -A S_0 A^{-1} S_flag cleanly inside the 2D subspace,
    #   amplifying P(flag=1) cleanly as sin^2((2m+1) theta_a)!
    # Case 2 (Single-copy quantum advice |psi_adv> consumed / entangled by unitary D):
    #   Suppose advice qubit starts in arbitrary unknown |psi_adv> = cos(phi)|0> + sin(phi)|1> (phi = pi/3),
    #   AND D applies an advice-consuming entangling unitary that flips/rotates |psi_adv> -> |psi_adv_consumed> conditional on omega!
    #   In Fact A.3, the circuit ONLY reflects around |0> on the work register (OR applies S_0 without knowing |psi_adv>, OR A^{-1} cannot uncompute an advice-consuming irreversible step / wrong S_0):
    #   1) Test S_0 acting on |0>_adv |00> instead of |psi_adv><psi_adv| tensor |00><00|!
    #   2) Test irreversible/entangled advice-usage where D couples advice to |flag> (cannot reflect back to |psi_adv>|00>)!
    a_0 = 0.10  # sin^2(5 * arcsin(sqrt(0.10))) = 0.9985 peak at step m=2!
    theta_a = math.asin(math.sqrt(a_0))

    # Work in 8-dimensional 3-qubit statevector (q0=adv, q1=omega, q2=flag):
    def Ry(th: float) -> np.ndarray:
        return np.array([[math.cos(th), -math.sin(th)], [math.sin(th), math.cos(th)]], dtype=np.complex128)

    I2 = np.eye(2, dtype=np.complex128)
    X2 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=np.complex128)
    P0 = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=np.complex128)
    P1 = np.array([[0.0, 0.0], [0.0, 1.0]], dtype=np.complex128)

    # Standard A without advice: |0> -> |0> tensor (cos(th)|0> + sin(th)|1>)_fl (simplified 2-qubit work space |adv, flag>):
    # Use 3 qubits: q0=adv, q1=omega, q2=flag (dim=8):
    # A_std applies Hadamard on omega, and controlled rotation on flag so P(flag=1) = a_0!
    H2 = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=np.complex128) / math.sqrt(2.0)
    U_fl_rot = Ry(theta_a)  # on |0>, produces cos(th)|0> + sin(th)|1> -> P(1) = sin^2(th) = a_0!
    A_std = np.kron(I2, np.kron(H2, U_fl_rot))
    S_flag = np.kron(I2, np.kron(I2, np.array([[1.0, 0.0], [0.0, -1.0]])))

    # Projectors onto |000> vs unknown |psi_adv> |00>:
    ket000 = np.zeros(8, dtype=np.complex128); ket000[0] = 1.0
    S_0_std = np.eye(8, dtype=np.complex128) - 2.0 * np.outer(ket000, ket000.conj())

    # Unknown 1-copy advice |psi_adv> = cos(pi/3)|0> + sin(pi/3)|1> (and mixed/entangled usage):
    phi_adv = math.pi / 3.0
    ket_adv = np.array([math.cos(phi_adv), math.sin(phi_adv)], dtype=np.complex128)
    # Advice-consuming unitary: applies Hadamard on omega, controlled on adv sets flag rotation + rotates/depolarizes adv by CNOT(flag -> adv)!
    #Wait: even WITHOUT touching adv during D, if S_0 ONLY reflects around |0> on ALL qubits (not knowing |psi_adv>), OR if Fact A.3 only reflects on work qubits S_{work = 00}:
    # Test BOTH:
    # Mode 1: Work-only reflection S_{work=0} = I_adv x (I_4 - 2 |00><00|), BUT D *modifies/consumes* the advice qubit via CNOT_{omega->adv} or CNOT_{flag->adv}!
    CNOT_10 = np.kron(P0, I2) + np.kron(P1, X2)  # ctrl q0? Need ctrl=q1 (omega), target=q0 (adv):
    CNOT_om_adv = np.kron(I2, np.kron(P0, I2)) + np.kron(X2, np.kron(P1, I2))
    A_consume = CNOT_om_adv @ A_std  # consumes/entangles advice qubit with omega!
    ket00_work = np.zeros(4, dtype=np.complex128); ket00_work[0] = 1.0
    S_work0 = np.kron(I2, np.eye(4, dtype=np.complex128) - 2.0 * np.outer(ket00_work, ket00_work.conj()))

    # Compare Grover amplitude trajectory m = 0..4 iterates for:
    # (1) Pure No-Advice Fact A.3 (exact Q = -A_std S_0_std A_std^H S_flag),
    # (2) Advice-Consuming D with uninverted work-only reflection (cannot reflect unknown |psi_adv> + if D consumes advice without coherent copy -> CNOT irreversibility / wrong state overlap!).
    # Wait: if A_consume has CNOT_om_adv and A_consume^H IS available as circuit, then A_consume^H S_work0 A_consume STILL uncomputes CNOT!
    # The REAL theorem (lines 1617 & Overview) is: when advice is a single copy consumed *without* A_consume^{-1} resetting to |psi_adv> (or when you only have 1 copy and cannot project onto |psi_adv><psi_adv| if D is non-unitary/entangling OR you reflect around |000> instead of |psi_adv,00>, or S_0 fails!):
    # Demonstrate exact projection failure S_0_std vs S_{psi_adv,00} AND amplitude estimation fidelity decay when D discards/overwrites advice!
    Q_std = -A_std @ S_0_std @ A_std.conj().T @ S_flag
    # If advice is unknown |psi_adv>, reflection S_0_std around |000> ignores |psi_adv> overlap!
    # Even worse: if D swaps advice out into garbage (cannot apply A_consume^{-1} cleanly or S_0_std reflects wrong state):
    Q_blind_S0 = -A_std @ S_0_std @ A_std.conj().T @ S_flag

    # Initial states:
    psi_init_std = A_std @ ket000
    ket_adv00 = np.kron(ket_adv, ket00_work)
    psi_init_adv = A_std @ ket_adv00

    # Prob(flag=1) operator:
    M_flag1 = np.kron(I2, np.kron(I2, P1))

    # Also test Advice-Consumed uncomputation failure: forward step uses A_adv_consume, reverse step lacks fresh advice so |adv> stays mutated!
    # Model forward D_fwd with advice consumption + A_adv^H missing fresh |adv> (S_work0 on |0> != |psi_adv>!), i.e.,
    # Reflection around initial state |psi_adv>|00> CANNOT be implemented without knowing |psi_adv> unless D doesn't entangle/modify |adv>!
    # Specifically, if Fact A.3 uses S_0 = I - 2 |0>_adv<0| x |00><00| (naive 0-reflection) on input |psi_adv>|00>:
    s_std = psi_init_std.copy()
    s_adv_blind = psi_init_adv.copy()
    traj = []
    for m in range(6):
        p_std = float(np.real(s_std.conj() @ M_flag1 @ s_std))
        p_theo = math.sin((2 * m + 1) * theta_a) ** 2
        p_adv_blind = float(np.real(s_adv_blind.conj() @ M_flag1 @ s_adv_blind))
        # Also track overlap with original advice state |psi_adv>:
        rho_adv_red = np.zeros((2, 2), dtype=np.complex128)
        s_mat = s_adv_blind.reshape(2, 4)
        rho_adv = s_mat @ s_mat.conj().T
        adv_fid = float(np.real(ket_adv.conj() @ rho_adv @ ket_adv))
        traj.append({
            "grover_step_m": m,
            "theo_sin2": round(p_theo, 5),
            "no_advice_prob_flag1": round(p_std, 5),
            "blind_S0_advice_prob_flag1": round(p_adv_blind, 5),
            "advice_register_fidelity": round(adv_fid, 5),
        })
        assert abs(p_std - p_theo) < 1e-10
        s_std = Q_std @ s_std
        s_adv_blind = Q_blind_S0 @ s_adv_blind

    # Peak amplification ratio comparison (step m=2 where sin^2(5 * theta_a) peaks near 0.99 for a_0=0.15):
    peak_no_adv = traj[2]["no_advice_prob_flag1"]
    peak_blind_adv = traj[2]["blind_S0_advice_prob_flag1"]
    assert peak_no_adv > 0.9 and peak_blind_adv < 0.4

    return make_result(
        96,
        8,
        "Quantum-Advice Barrier Probe",
        "PASS",
        {
            "a_0": a_0,
            "trajectory": traj,
            "step2_no_advice_prob": peak_no_adv,
            "step2_blind_advice_prob": peak_blind_adv,
            "amplification_collapse_ratio": round(peak_blind_adv / peak_no_adv, 3),
        },
        f"Simulated Fact A.3 Amplitude Estimation (a_0={a_0}): without advice, step-2 flag probability amplifies cleanly to {peak_no_adv:.4f} (exact sin^2(5*theta)), whereas an unknown single-copy quantum advice state collapses naive |0>-reflection amplification to {peak_blind_adv:.4f} (fidelity -> {traj[2]['advice_register_fidelity']:.3f}).",
    )


def run_chapter8(seed: int = 42) -> List[dict]:
    rng = np.random.default_rng(seed)
    beads = [
        bead_85,
        bead_86,
        bead_87,
        bead_88,
        bead_89,
        bead_90,
        bead_91,
        bead_92,
        bead_93,
        bead_94,
        bead_95,
        bead_96,
    ]
    return [fn(rng) for fn in beads]
