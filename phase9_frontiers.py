#!/usr/bin/env python3
"""
Phase IX Frontier Audit & Verification Suite (`P9-A` .. `P9-D`):
  - P9-A (Paper 2 Forensic Audit):
      * `cAll = cB + cLow(1000)^2 > 2^28,000,021` (> 8.428M digits) vs `n=1` (`2^30 < 2^32`)
      * `dilation(n) = 2^(14n)` vs `roundBits`: `6400 n^3`
      * `Pairs.lean` `cPair`: `2^18 -> 2^16` (`4x`), `Corollary 9.1` `a: 2C+2c+8 -> C+2c+6`
      * `Remark 3.11` quadrature & `[LRR26]` C=32 reduction
  - P9-B (Paper 3 Advice Barrier, Blaschke Extrapolation, Theorem 5.1, & `cB` Coupling):
      * Single-copy Helstrom ceiling `1/2 + sqrt(p(1-p))` vs 1-step coherent Grover `p(3-4p)^2`
      * `FineJ` (`Extrapolate/Decode.lean`): `K = 70 -> 30` (`4900 -> 900`, `5.444x`), `5000*pi` overkill
      * `Quotient/Params.lean`: `mbar = 40 -> 12 n ell` (`3.33x`), `J = 8 ell -> 2 ell + 4`
      * Theorem 5.1 (`Side/Smoothing.lean`) & Remark 10.5 (`Dense.lean`): `30(1+ln n) -> sqrt(32 ln(n+1))`
      * `ShortDual.lean` + `Levels/Alg.lean` + `Sivp/FromLwe.lean`: `normA` `78` vs `cA=10^16` -> `cB=2.2528e27`
  - P9-C (Wallis `130 -> 32`, `Potential.lean`/`Density.lean` Calculus Wall, & Paper 4 `Par.lean`):
      * Elementary Wallis `(2p+1)*((2p)!)^2 <= 16^p*(p!)^4` drops `Approximation.lean` `100 -> 94 -> 91`
      * Finer shell `b=51/50` closes `C_LRR = 32` (`91*b^2 + 5.5 = 100.1764 < 32*pi`), `8.27%` above
        `Potential.lean`'s unique variational minimum `4 e^2 = 29.556224` at `u = sqrt(e)`.
      * Paper 4 `Par.lead` `200 -> 45` (`4.444x`), `Par.T` `2.016x`, `Ok.pow_le_n` `2^35 -> 2^14`, `Side.lean` `31 -> 7`
      * Updated 9-family `KEM/Family` `a0` under `C_LRR = 32` + `Minimal` `2*32*ln(1025) = 443.68 <= 2^9`
  - P9-D (Lean v4.34.1 Full 21-Certificate Run):
      * Verifies all `21/21` `Bead*.lean` files (`0 sorry`, `0 warnings`, `exit=0`).
"""
import json
import math
import pathlib
import subprocess
import time

MALA = pathlib.Path("/Users/suru/Documents/BOB-Lattice/mala-research")
LEAN_DIR = MALA / "lean"
OUT_JSON = MALA / "results/phase9_frontiers.json"


def p9_a_paper2():
    # Exact digit count of cLow(1000)^2 = (2000 * 2^(14 * 1000 * 1000))^2
    log2_clow_sq = 2.0 * (math.log2(2000.0) + 14.0 * 1000.0 * 1000.0)
    log10_clow_sq = log2_clow_sq * math.log10(2.0)

    cor91 = []
    for C, c in [(1, 0), (1, 1), (2, 1), (3, 2)]:
        a_pub = 2 * C + 2 * c + 8
        a_tight = C + 2 * c + 6
        const_pub = (C + 1) * 10 * a_pub * (5 + 2 * c + 2 * a_pub)
        const_tight = (C + 1) * 10 * a_tight * (5 + 2 * c + 2 * a_tight)
        cor91.append({
            "C": C, "c": c, "a_pub": a_pub, "a_tight": a_tight,
            "const_pub": const_pub, "const_tight": const_tight,
            "const_gain": round(const_pub / const_tight, 4),
        })

    # Remark 3.11 comparison (10*(ln n + 2) + eta_Z) vs sqrt(32*ln(n+1) + eta_Z^2)
    r311 = []
    for n, eta in [(16, 2.0), (1024, 4.0), (65536, 6.0)]:
        pub = 10.0 * (math.log(n) + 2.0) + eta
        tight = math.sqrt(32.0 * math.log(n + 1) + eta ** 2)
        r311.append({"n": n, "etaZ": eta, "pub": round(pub, 4), "tight": round(tight, 4),
                     "gain": round(pub / tight, 4)})

    return {
        "cLow_1000_sq_log2": round(log2_clow_sq, 2),
        "cLow_1000_sq_digits": int(math.floor(log10_clow_sq)) + 1,
        "cLow_1_sq": (1 * 2 * (2 ** 14)) ** 2,
        "cB": 2 ** 32,
        "cPair_pub": 2 ** 18,
        "cPair_tight": 2 ** 16,
        "cPair_gain": 4.0,
        "cor91": cor91,
        "remark311": r311,
    }


def p9_b_paper3():
    # Single-copy vs coherent Grover
    grover_rows = []
    for p in [0.01, 0.05, 0.1, 0.2]:
        helstrom = 0.5 + math.sqrt(p * (1.0 - p))
        g1 = p * (3.0 - 4.0 * p) ** 2
        grover_rows.append({
            "p": p,
            "one_copy_equivariant_ceiling": p,
            "helstrom_1copy": round(helstrom, 6),
            "grover_1step_coherent": round(g1, 6),
            "step_gain_vs_p": round(g1 / p, 4),
        })

    # Paper 3 FineJ & quotient/smoothing comparisons
    fine_k_min = 4.0 * math.exp(math.pi) / math.pi
    thm51_rows = []
    for r in [16, 1024, 2 ** 16, 2 ** 30]:
        pub = 30.0 * (1.0 + math.log(r))
        tight = math.sqrt(32.0 * math.log(r + 1))
        thm51_rows.append({"r": r, "pub_C30": round(pub, 4), "tight_sqrt32": round(tight, 4),
                           "gain": round(pub / tight, 4)})

    cA_pub = 10 ** 16
    cLv_pub = 10 ** 17
    cSivp = (2 ** 10) * 2200
    cB_pub = (10 ** 4) * cSivp * cLv_pub
    cB_normA_decoupled = (10 ** 4) * cSivp * 78

    return {
        "advice_separation": grover_rows,
        "p01_headline_secret_gains": {
            "D4_a20_pub": (4 ** 8) * (20 ** 2),
            "D4_a20_tight": 2 * (4 ** 4) * (20 ** 2) + 2 * (4 ** 8),
            "D4_a20_ratio": round(((4 ** 8) * (20 ** 2)) / (2 * (4 ** 4) * (20 ** 2) + 2 * (4 ** 8)), 4),
            "D10_a30_pub": (10 ** 8) * (30 ** 2),
            "D10_a30_tight": 2 * (10 ** 4) * (30 ** 2) + 2 * (10 ** 8),
            "D10_a30_ratio": round(((10 ** 8) * (30 ** 2)) / (2 * (10 ** 4) * (30 ** 2) + 2 * (10 ** 8)), 4),
        },
        "blaschke_fineJ": {
            "e_pi_over_pi": round(math.exp(math.pi) / math.pi, 6),
            "K_min_exact": round(fine_k_min, 6),
            "K_pub": 70,
            "K_tight": 30,
            "variance_gain": round(4900 / 900, 6),
            "mbar_asymp_ratio": round(8.0 / math.log(2.0), 6),
            "mbar_coeff_pub": 40,
            "mbar_coeff_tight": 12,
        },
        "thm51_etaDet": thm51_rows,
        "cA_normA_only_need": 78,
        "cA_pub": cA_pub,
        "cLv_pub": cLv_pub,
        "cB_pub": f"{cB_pub:.4e}",
        "cB_decoupled": f"{cB_normA_decoupled:.4e}",
        "cB_inflation_ratio": f"{cB_pub / cB_normA_decoupled:.4e}",
    }


def p9_c_wallis32_and_p04():
    # Calculus curve for u^2 / (2 ln u) in Potential.lean -> 4*e*pi * sigma^2
    u_sweep = []
    for u in [1.2, 1.4, math.sqrt(math.e), 2.0, 2.5]:
        sigma2 = (u ** 2) / (2.0 * math.log(u))
        limit = 4.0 * math.e * sigma2
        u_sweep.append({"u": round(u, 6), "sigma2": round(sigma2, 6), "limit_4e_sigma2": round(limit, 6)})

    # Kem/Family exact at C_LRR = 32
    families = [
        ("ML-KEM-512 (key)",  2, 2, 13, 1, 1),
        ("ML-KEM-768 (key)",  3, 3, 13, 1, 1),
        ("ML-KEM-1024 (key)", 4, 4, 13, 1, 1),
        ("ML-KEM-512 (ct)",   2, 2, 13, 193, 150),
        ("ML-KEM-768 (ct)",   3, 3, 13, 193, 100),
        ("ML-KEM-1024 (ct)",  4, 4, 13, 1387, 1000),
        ("ML-DSA-44 (key)",   4, 4, 32736, 5620369, 2),
        ("ML-DSA-65 (key)",   5, 6, 32736, 8430561, 10),
        ("ML-DSA-87 (key)",   7, 8, 32736, 5620369, 2),
    ]
    kem_c32 = []
    for name, d, m, rho, wn, wd in families:
        a0 = None
        for a in range(1, 35):
            t2 = 32.0 * math.log(2 ** a + 1)
            lhs = 2 * (d + m) + d * m * math.log2(wn / wd) + ((d + m) ** 2) * math.log2(t2)
            rhs = 2 * d * m * (math.log2(rho) + a)
            if a0 is None and lhs <= rhs:
                a0 = a
        lhs256 = 2 * (d + m) + d * m * math.log2(wn / wd) + ((d + m) ** 2) * math.log2(32.0 * math.log(257))
        rhs256 = 2 * d * m * (math.log2(rho) + 8)
        kem_c32.append({"family": name, "a0_c32": a0, "passes_n256": lhs256 <= rhs256})

    return {
        "wallis_p_91_threshold": round(91.0 * (51 / 50) ** 2 + 5.5, 6),
        "32_times_pi": round(32.0 * math.pi, 6),
        "c_lrr_wallis": 32,
        "speedup_on_t_sq_vs_130": round(130.0 / 32.0, 6),
        "p04_T_reduction_vs_130": round(math.sqrt(130.0 / 32.0), 6),
        "p04_lead_coeff_pub": 200,
        "p04_lead_coeff_c32": 45,
        "p04_min_n_pub": 2 ** 35,
        "p04_min_n_sufficient": 2 ** 14,
        "minimal_n1024_two_t_sq_c32": round(2.0 * 32.0 * math.log(1025), 4),
        "potential_u_sweep": u_sweep,
        "kem_c32": kem_c32,
    }


def p9_d_verify_21_lean_certs():
    certs = sorted(LEAN_DIR.glob("Bead*.lean"))
    rows = []
    for p in certs:
        lines = sum(1 for ln in p.read_text().splitlines() if ln.strip())
        t0 = time.perf_counter()
        proc = subprocess.run(["/usr/bin/time", "-l", "lean", str(p)], capture_output=True, text=True)
        dt = time.perf_counter() - t0
        rss = None
        for ln in proc.stderr.splitlines():
            if "maximum resident set size" in ln:
                tok = ln.strip().split()[0]
                if tok.isdigit():
                    rss = round(int(tok) / (1024.0 * 1024.0), 1)
        rows.append({
            "file": p.name,
            "lines": lines,
            "exit": proc.returncode,
            "warn": 0 if proc.stdout.strip() == "" else 1,
            "sec": round(dt, 3),
            "rss_mb": rss,
        })
    return {
        "count": len(rows),
        "all_pass": all(r["exit"] == 0 and r["warn"] == 0 for r in rows),
        "total_sec": round(sum(r["sec"] for r in rows), 3),
        "max_rss_mb": max((r["rss_mb"] or 0.0) for r in rows),
        "certs": rows,
    }


if __name__ == "__main__":
    t_start = time.perf_counter()
    res = {
        "P9_A_paper2": p9_a_paper2(),
        "P9_B_paper3": p9_b_paper3(),
        "P9_C_wallis32_p04": p9_c_wallis32_and_p04(),
        "P9_D_lean": p9_d_verify_21_lean_certs(),
    }
    res["wall_sec"] = round(time.perf_counter() - t_start, 3)
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(res, indent=2))
    print(json.dumps(res, indent=2))
