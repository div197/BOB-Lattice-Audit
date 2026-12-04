#!/usr/bin/env python3
"""Phase XX Verification & Real-World Cryptanalytic Benchmark Suite.

Combines:
  - P20_A: BOB-Estimate unified security audit across all 22 profiles + Lean cert export check
  - P20_B: BOB-StructBreak classical validation & calibration harness (dim 233..2048) vs raw baselines
  - P20_C: Honest TU Darmstadt Challenge benchmarks (LWE_40_005, LWE_45_010, Ajtai-850, Ideal-852/1024)
  - P20_D: Standalone Mathlib-free Lean v4.34.1 certificate suite (37/37, Bead105--Bead142)

Outputs `results/phase20_practical_suite.json`. Does not touch `formal-math/`.
"""

from __future__ import annotations

import json
import os
import re
import resource
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List

import sympy

import bob_pqc_auditor as est
import bob_struct_break as brk


ROOT = Path(__file__).resolve().parent
LEAN_DIR = ROOT / "lean"
RESULTS_PATH = ROOT / "results" / "phase20_practical_suite.json"
DEFAULT_CHALLENGE_DIR = os.environ.get("BOB_CHALLENGE_DIR", str(ROOT / "challenges"))


def run_p20_a() -> Dict[str, Any]:
    """P20_A: BOB-Estimate audit across all 22 profiles + Lean export check."""
    t0 = time.perf_counter()
    audits = [est.audit_profile(prof) for prof in est.BUILTIN_PROFILES.values()]

    by_name = {a["profile"]["name"]: a for a in audits}
    assert by_name["ML-KEM-512"]["verdict"] == "SECURE_BEHIND_WALLS"
    assert by_name["ML-KEM-1024"]["classical_usvp"]["classical_bits"] >= 250.0
    assert by_name["ML-DSA-87"]["anthropic_tightened_bounds"]["kem_laws_passes_n256"] is True
    assert by_name["Overstretched-NTRU-512-Q28"]["verdict"] == "STRUCTURAL_BREAK"
    assert by_name["Overstretched-NTRU-1024-Q45"]["verdict"] == "STRUCTURAL_BREAK"
    assert by_name["Unbalanced-LWE-128-Omega256"]["verdict"] == "STRUCTURAL_BREAK"
    assert by_name["SubSmoothing-LWE-24-Q20"]["verdict"] == "STRUCTURAL_BREAK"
    assert by_name["Orthogonal-Hawk-Fragile-256"]["verdict"] == "STRUCTURAL_BREAK"

    # Test standalone Lean export on two contrasting profiles
    exported = []
    with tempfile.TemporaryDirectory() as td:
        for pname in ["ML-KEM-768", "Overstretched-NTRU-1024-Q45"]:
            lp = Path(td) / f"{pname.replace('-', '_')}.lean"
            est.export_lean_certificate(by_name[pname], str(lp))
            chk = est.verify_lean_file(str(lp))
            assert chk["returncode"] == 0, f"Lean export failed for {pname}: {chk}"
            assert chk["warnings"] == "", f"Lean warnings for {pname}: {chk['warnings']}"
            exported.append({"profile": pname, "returncode": chk["returncode"], "warnings": chk["warnings"]})

    return {
        "n_profiles_audited": len(audits),
        "time_s": round(time.perf_counter() - t0, 3),
        "exported_lean_checks": exported,
        "summary": [
            {
                "name": a["profile"]["name"],
                "scheme": a["profile"]["scheme"],
                "beta": a["classical_usvp"]["beta_core_svp"],
                "classical_bits": a["classical_usvp"]["classical_bits"],
                "quantum_bits": a["classical_usvp"]["quantum_bits"],
                "verdict": a["verdict"],
                "alerts": [al["id"] for al in a["structural_alerts"]],
            }
            for a in audits
        ],
    }


def run_p20_b() -> Dict[str, Any]:
    """P20_B: BOB-StructBreak high-dimensional practical breaks vs raw baselines."""
    t0 = time.perf_counter()
    results: Dict[str, Any] = {}

    q40 = int(sympy.prevprime(1 << 40))
    q80 = int(sympy.prevprime(1 << 80))
    q155 = int(sympy.prevprime(1 << 155))

    print("[P20_B] 1/6 Running Overstretched NTRU dim-512 (q=40b, bn=64)...", flush=True)
    results["ntru_512_q40"] = brk.solve_overstretched_ntru_subfield(
        n=256, q=q40, bn=64, seed=42, run_raw_baseline=False
    )
    assert results["ntru_512_q40"]["decrypt_trapdoor_exact"] is True

    print("[P20_B] 2/6 Running Overstretched NTRU dim-1024 (q=80b, bn=64)...", flush=True)
    results["ntru_1024_q80"] = brk.solve_overstretched_ntru_subfield(
        n=512, q=q80, bn=64, seed=42, run_raw_baseline=False
    )
    assert results["ntru_1024_q80"]["decrypt_trapdoor_exact"] is True

    print("[P20_B] 3/6 Running Overstretched NTRU dim-2048 (q=155b, bn=64)...", flush=True)
    results["ntru_2048_q155"] = brk.solve_overstretched_ntru_subfield(
        n=1024, q=q155, bn=64, seed=42, run_raw_baseline=False
    )
    assert results["ntru_2048_q155"]["decrypt_trapdoor_exact"] is True

    print("[P20_B] 4/6 Running Scrambled Orthogonal Direct-Sum dim-256 (50 + 206)...", flush=True)
    results["orthogonal_256"] = brk.solve_orthogonal_direct_sum(
        dim1=50, dim2=206, q=251, sigma1=1.9, seed=2026
    )
    assert results["orthogonal_256"]["raw_missed_target"] is True
    assert results["orthogonal_256"]["exact_target_recovered"] is True

    print("[P20_B] 5/6 Running omega-Balanced Kannan LWE dim-233...", flush=True)
    results["unbalanced_kannan_233"] = brk.solve_unbalanced_kannan(
        n=72, m=160, q=3329, sigma_e=4.5, sparsity_p=0.04, seed=2026
    )
    assert results["unbalanced_kannan_233"]["runs"]["naive_unbalanced"]["recovered_exact_s"] is False
    assert results["unbalanced_kannan_233"]["runs"]["omega_balanced"]["recovered_exact_s"] is True

    print("[P20_B] 6/6 Running Gamma(c) dim-32, DilateReduce dim-16, & Regev 850-bit d=30...", flush=True)
    results["gamma_c_32"] = brk.solve_elliptical_gamma_c_highdim(n=32, q=31, n_stages=4, n_draws=40000, seed=2026)
    assert results["gamma_c_32"]["exact_recovery"] is True
    results["dilatereduce_16"] = brk.solve_classical_dilatereduce_highdim(n=16, q=(1 << 12) - 3, seed=2026)
    assert results["dilatereduce_16"]["success"] is True
    results["regev_850bit"] = brk.solve_regev_850bit_postprocessing(N_bits=850, d=30, bits_per=32, seed=2026)

    results["total_time_s"] = round(time.perf_counter() - t0, 3)
    return results


def run_p20_c() -> Dict[str, Any]:
    """P20_C: Honest Official TU Darmstadt Lattice Challenge Benchmarks."""
    t0 = time.perf_counter()
    print(f"[P20_C] Running TU Darmstadt suite from {DEFAULT_CHALLENGE_DIR}...", flush=True)
    out = brk.run_tu_darmstadt_challenges(DEFAULT_CHALLENGE_DIR)
    if out.get("available") and "LWE_40_005" in out["benchmarks"]:
        assert out["benchmarks"]["LWE_40_005"]["exact_secret_recovered"] is True
    out["time_s"] = round(time.perf_counter() - t0, 3)
    return out


def run_p20_d() -> Dict[str, Any]:
    """P20_D: Full 37/37 Standalone Mathlib-free Lean v4.34.1 Certificate Benchmark."""
    lean_files = sorted(LEAN_DIR.glob("Bead*.lean"))
    assert len(lean_files) >= 37, f"Expected >= 37 Lean files, got {len(lean_files)}"
    records: List[Dict[str, Any]] = []
    t_suite0 = time.perf_counter()
    peak_rss_mb = 0.0
    total_lines = 0

    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        code_only = re.sub(r"/-.*?-/", "", text, flags=re.S)
        code_only = re.sub(r"--[^\n]*", "", code_only)
        assert not re.search(r"\b(?:sorry|admit|axiom)\b", code_only), f"Forbidden token in {lf.name}"
        n_lines = len(text.splitlines())
        total_lines += n_lines
        t0 = time.perf_counter()
        proc = subprocess.run(
            ["/usr/bin/time", "-l", "/opt/homebrew/bin/lean", str(lf)],
            capture_output=True,
            text=True,
            check=False,
        )
        dt = time.perf_counter() - t0
        assert proc.returncode == 0, f"Lean compile failed for {lf.name}:\n{proc.stdout}\n{proc.stderr}"
        rss_bytes = 0
        for ln in proc.stderr.splitlines():
            if "maximum resident set size" in ln:
                rss_bytes = int(ln.strip().split()[0])
            assert "warning:" not in ln.lower() and "error:" not in ln.lower(), f"Lean diagnostic in {lf.name}: {ln}"
        assert proc.stdout.strip() == "", f"Unexpected stdout in {lf.name}: {proc.stdout!r}"
        rss_mb = round(rss_bytes / (1024.0 * 1024.0), 1)
        peak_rss_mb = max(peak_rss_mb, rss_mb)
        records.append({"file": lf.name, "lines": n_lines, "time_s": round(dt, 2), "rss_mb": rss_mb})

    return {
        "n_certificates": len(records),
        "total_lines": total_lines,
        "total_time_s": round(time.perf_counter() - t_suite0, 2),
        "peak_rss_mb": peak_rss_mb,
        "certificates": records,
    }


def main() -> int:
    t_all = time.perf_counter()
    print("=== Phase XX Practical Cryptanalytic & Formal Verification Suite ===", flush=True)
    p20_a = run_p20_a()
    print(f"[P20_A] Audited {p20_a['n_profiles_audited']} profiles in {p20_a['time_s']}s.", flush=True)
    p20_b = run_p20_b()
    print(f"[P20_B] Practical cryptanalytic breaks finished in {p20_b['total_time_s']}s.", flush=True)
    p20_c = run_p20_c()
    print(f"[P20_C] TU Darmstadt challenge suite finished in {p20_c['time_s']}s.", flush=True)
    p20_d = run_p20_d()
    print(f"[P20_D] Lean 4 suite: {p20_d['n_certificates']}/{p20_d['n_certificates']} PASS in {p20_d['total_time_s']}s (peak RSS {p20_d['peak_rss_mb']} MB).", flush=True)

    payload = {
        "phase": "XX",
        "total_wall_s": round(time.perf_counter() - t_all, 2),
        "P20_A_bob_estimate": p20_a,
        "P20_B_bob_struct_break": p20_b,
        "P20_C_tu_darmstadt": p20_c,
        "P20_D_lean_suite": p20_d,
    }
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"Wrote {RESULTS_PATH}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
