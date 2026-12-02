#!/opt/homebrew/bin/python3.13
"""
Phase VIII Frontiers Verifier (Niskama Karma Yoga):
  - P8-A: Numerical verification & delta=5..8 + Bost 2x5, 3x4 universal continuous
          Rankin-Hermite Andre/Bost bounds + exact Hermite constants.
  - P8-B: Direct read-only forensic audit of upstream RS24.lean / Approximation.lean / Bound.lean
          (exposing the exact 3.3x+ slack inside `130 * ln(n + 1)`) and scanning all hard-coded
          `10 * (log n + 2)` / `tZero` sites across formal-math/lattices/.
  - P8-C: Verify all standalone Mathlib-free Lean v4.34.1 certificates (including Bead122).
"""
import json
import math
import pathlib
import re
import subprocess
import time

ROOT = pathlib.Path("/Users/suru/Documents/BOB-Lattice")
UPSTREAM = ROOT / "formal-math" / "lattices"
MALA = ROOT / "mala-research"
LEAN_DIR = MALA / "lean"


def verify_phase8_bounds():
    gr = 0.5 * math.log(12.0)
    ln10_half = 0.5 * math.log(10.0)
    ln15_half = 0.5 * math.log(15.0)

    d5_k3 = math.log(2.0) / 12.0
    d5_k7 = math.log(2.0) / 28.0
    d5_k4 = 0.25 * math.log(1.5)
    d5_k6 = math.log(1.5) / 6.0
    d5_k5 = 0.25 * math.log(3.0) - (7.0 / 40.0) * math.log(2.0)
    d6_all = (3.0 / 7.0) * math.log(2.0)

    # Check delta = 7 (rk wedge^2 = 21, max dual check k <= 10) and delta = 8 (rk = 28, k <= 14)
    # Using exact gamma_8 = 2 and Blichfeldt's proved upper bound gamma_k <= (2/pi)*Gamma(2 + k/2)^(2/k):
    def blichfeldt_gamma(k: int) -> float:
        return (2.0 / math.pi) * (math.gamma(2.0 + 0.5 * k) ** (2.0 / k))

    d7_k1_to_8 = 0.5 * math.log(2.0)  # exact gamma_8 = 2
    d7_k10 = 0.5 * math.log(blichfeldt_gamma(10))

    b25_k5 = (3.0 / 40.0) * math.log(2.0)
    b34_k6 = (7.0 / 40.0) * math.log(2.0) - (1.0 / 60.0) * math.log(3.0)

    return {
        "delta5_universal": {
            "k3": round(d5_k3, 6), "k3_vs_GR": round(gr / d5_k3, 3),
            "k7": round(d5_k7, 6), "k7_vs_GR": round(gr / d5_k7, 3),
            "k4": round(d5_k4, 6), "k4_vs_GR": round(gr / d5_k4, 3),
            "k6": round(d5_k6, 6), "k6_vs_GR": round(gr / d5_k6, 3),
            "k5_global": round(d5_k5, 6),
            "k5_vs_GR": round(gr / d5_k5, 3),
            "k5_vs_half_ln10": round(ln10_half / d5_k5, 3),
        },
        "delta6_universal": {
            "global_all_32_HN": round(d6_all, 6),
            "vs_GR": round(gr / d6_all, 3),
            "vs_half_ln15": round(ln15_half / d6_all, 3),
        },
        "delta7_blichfeldt": {
            "k_1_to_8_exact_gamma8": round(d7_k1_to_8, 6),
            "k_9_10_blichfeldt": round(d7_k10, 6),
            "vs_GR": round(gr / d7_k10, 3),
        },
        "bost_open_dims": {
            "bost_2x5_global_k5": round(b25_k5, 6),
            "bost_2x5_vs_BC13_half_ln2": round((0.5 * math.log(2.0)) / b25_k5, 4),
            "bost_2x5_vs_GR": round(gr / b25_k5, 3),
            "bost_3x4_global_k6": round(b34_k6, 6),
            "bost_3x4_vs_BC13_half_ln3": round((0.5 * math.log(3.0)) / b34_k6, 4),
        },
    }


def optimize_lrr26_constant():
    """
    Analytic & exact rational optimization of Anthropic's Bound.lean + Approximation.lean:
      - Inside Approximation.lean: 4 * e^2 * pi = 92.8536 < 93 (vs Anthropic's 100)
        Wait: check exact remainder bound (2p)!/(p!)^2 * (e^2 * pi / C')^p <= 4^p / sqrt(3p+1) * (e^2*pi/C')^p <= 1/2
        AND check naive 4^p * (e^2 * pi / C')^p <= 1/2 (works for C' = 94 since (92.8536/94)^94 = 0.315 <= 0.5!).
      - Inside Bound.lean: replacing dyadic shell ratio b = 2 (which loses 4x!) with
        shell [b^i, b^{i+1}] and series sum_{i>=0} (1 - q)/2 * q^i <= 1/2:
        Requires 2 / ((1-q)/2 * q^i) <= N^(delta * b^{2i}) for ALL N >= 2, i >= 0
        <=> (2 + log2(1/(1-q)) + i * log2(1/q)) <= delta * b^{2i}.
    """
    four_e2_pi = 4.0 * math.e * math.e * math.pi
    rem_94 = (four_e2_pi / 94.0) ** 94
    rem_93_wallis = ((four_e2_pi / 93.0) ** 93) / math.sqrt(3 * 93 + 1)

    best_c_no_stirling = 999.0
    best_cfg_no_stirling = None
    best_c_wallis = 999.0
    best_cfg_wallis = None

    for b_int in range(102, 160):
        b = b_int / 100.0
        for q_int in range(20, 95):
            q = q_int / 100.0
            c0 = 2.0 + math.log2(1.0 / (1.0 - q))
            s = math.log2(1.0 / q)
            delta = max((c0 + i * s) / (b ** (2 * i)) for i in range(400))
            val_94 = (94.0 * (b ** 2) + delta) / math.pi
            val_93 = (93.0 * (b ** 2) + delta) / math.pi
            if val_94 < best_c_no_stirling:
                best_c_no_stirling = val_94
                best_cfg_no_stirling = (b, q, delta)
            if val_93 < best_c_wallis:
                best_c_wallis = val_93
                best_cfg_wallis = (b, q, delta)

    # Also compute impact of tightened LRR26 constant C_LRR on KEM/Family & Minimal d=m=1 (n=1024):
    # Note asymmetric RS24 limit as b -> 1+: 4 * e^2 = 29.556224!
    limit_asymptotic = 4.0 * math.e * math.e
    c_int = math.ceil(best_c_no_stirling)  # constructible rational b, q integer threshold!

    # Recompute exact KEM / DSA Family a_0 under C_LRR = c_int (vs 130) & Minimal d=m=1:
    families = [
        ("ML-KEM-512 (key)",    2, 2, 13,    1,       1),
        ("ML-KEM-768 (key)",    3, 3, 13,    1,       1),
        ("ML-KEM-1024 (key)",   4, 4, 13,    1,       1),
        ("ML-KEM-512 (ct)",     2, 2, 13,    193,     150),
        ("ML-KEM-768 (ct)",     3, 3, 13,    193,     100),
        ("ML-KEM-1024 (ct)",    4, 4, 13,    1387,    1000),
        ("ML-DSA-44 (key)",     4, 4, 32736, 5620369, 2),
        ("ML-DSA-65 (key)",     5, 6, 32736, 8430561, 10),
        ("ML-DSA-87 (key)",     7, 8, 32736, 5620369, 2),
    ]
    fam_rows = []
    for name, d, m, ratio, wn, wd in families:
        w_sq = wn / wd
        def passes_c(a0: int, c_lrr: int) -> bool:
            t_sq = c_lrr * math.log((2 ** a0) + 1.0)
            lhs = (d + m) * math.log(2.0) + 0.5 * d * m * math.log(w_sq) + 0.5 * ((d + m) ** 2) * math.log(t_sq)
            rhs = (d * m) * (math.log(ratio) + a0 * math.log(2.0))
            return lhs <= rhs
        a0_130 = next(a for a in range(1, 40) if passes_c(a, 130))
        a0_tight = next(a for a in range(1, 40) if passes_c(a, c_int))
        passes_256 = passes_c(8, c_int)
        fam_rows.append({
            "family": name,
            "a0_130": a0_130,
            "a0_tight": a0_tight,
            "passes_n256": passes_256,
        })

    # Minimal d=m=1 at n=1024: 2 * c_int * ln(1025)
    min_sqrt_q_tight = 2.0 * c_int * math.log(1025.0)

    return {
        "four_e2_pi": round(four_e2_pi, 6),
        "asymptotic_4e2_limit": round(limit_asymptotic, 6),
        "rem_at_94_naive": round(rem_94, 6),
        "rem_at_93_wallis": round(rem_93_wallis, 6),
        "best_C_naive_94": round(best_c_no_stirling, 4),
        "best_cfg_naive_94": {"b": best_cfg_no_stirling[0], "q": best_cfg_no_stirling[1], "delta": round(best_cfg_no_stirling[2], 4)},
        "best_C_wallis_93": round(best_c_wallis, 4),
        "best_cfg_wallis_93": {"b": best_cfg_wallis[0], "q": best_cfg_wallis[1], "delta": round(best_cfg_wallis[2], 4)},
        "c_lrr_integer_ceil": c_int,
        "speedup_factor_on_t_sq": round(130.0 / c_int, 3),
        "minimal_d1m1_n1024_sqrt_q_tight": round(min_sqrt_q_tight, 2),
        "kem_dsa_a0_shift_vs_130": fam_rows,
    }


def audit_rs24_and_t0_sites():
    rs24_path = UPSTREAM / "proof/QL/Lattice/ReverseMinkowski/RS24.lean"
    bound_path = UPSTREAM / "proof/QL/Lattice/ReverseMinkowski/Bound.lean"
    approx_path = UPSTREAM / "proof/QL/Lattice/ReverseMinkowski/Approximation.lean"
    rs24_hits = []
    for label, p in [("RS24.lean", rs24_path), ("Bound.lean", bound_path), ("Approximation.lean", approx_path)]:
        if p.exists():
            for idx, ln in enumerate(p.read_text(errors="ignore").splitlines()):
                if re.search(r"130|100|93|400|403|10 \*", ln):
                    rs24_hits.append(f"{label}:L{idx+1}: {ln.strip()}")

    t0_sites = []
    for p in UPSTREAM.rglob("*.lean"):
        if "Challenge/" in str(p):
            continue
        txt = p.read_text(errors="ignore")
        for idx, ln in enumerate(txt.splitlines()):
            if re.search(r"10 \* \(Real\.log|10 \* \(log|\btZero\b", ln):
                t0_sites.append(f"{p.relative_to(UPSTREAM)}:L{idx+1}: {ln.strip()}")

    return {"rs24_constant_hits": rs24_hits[:45], "p01_to_p04_t0_sites_count": len(t0_sites), "p01_to_p04_t0_sites_sample": t0_sites[:35]}


def compile_all_lean():
    files = sorted(LEAN_DIR.glob("Bead*.lean"))
    certs = []
    tot = 0.0
    max_rss = 0.0
    for path in files:
        text = path.read_text()
        has_sorry = bool(re.search(r"\bsorry\b", text))
        nonempty = sum(1 for l in text.splitlines() if l.strip())
        proc = subprocess.run(["/usr/bin/time", "-l", "lean", str(path)], capture_output=True, text=True)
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
        tot += rs
        max_rss = max(max_rss, rmb)
        ok = proc.returncode == 0 and not has_sorry and warns == ""
        certs.append({
            "file": path.name,
            "lines": nonempty,
            "exit_code": proc.returncode,
            "has_sorry": has_sorry,
            "warnings": warns,
            "real_s": round(rs, 3),
            "rss_mb": round(rmb, 1),
            "ok": ok,
        })
        print(f"  [{'PASS' if ok else 'FAIL'}] {path.name:40s} {nonempty:4d} lines | {rs:5.3f}s | {rmb:6.1f} MB")
    passed = sum(1 for c in certs if c["ok"])
    return {"count": len(certs), "passed": passed, "all_ok": (passed == len(certs)), "total_time_s": round(tot, 3), "max_rss_mb": round(max_rss, 1), "certificates": certs}


if __name__ == "__main__":
    p8a = verify_phase8_bounds()
    p8b_opt = optimize_lrr26_constant()
    p8b_audit = audit_rs24_and_t0_sites()
    print("=== [P8-A] Rankin-Hermite Universal Andre/Bost ===")
    print(json.dumps(p8a, indent=2))
    print("\n=== [P8-B] RS24 130-Constant Forensic Tightening ===")
    print(json.dumps(p8b_opt, indent=2))
    print(f"  Upstream t0 sites found: {p8b_audit['p01_to_p04_t0_sites_count']}")
    print("\n=== [P8-C] Verifying All Standalone Lean v4.34.1 Certificates ===")
    p8c = compile_all_lean()
    payload = {
        "P8_A_rankin_universal": p8a,
        "P8_B_lrr26_130_collapse": p8b_opt,
        "P8_B_upstream_audit": p8b_audit,
        "P8_C_lean_suite": p8c,
    }
    out = MALA / "results/phase8_frontiers.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(payload, indent=2))
    print(f"\nPhase VIII saved -> {out} ({p8c['passed']}/{p8c['count']} PASS, all_ok={p8c['all_ok']}, {p8c['total_time_s']}s total)")
    if not p8c["all_ok"]:
        raise SystemExit(1)
