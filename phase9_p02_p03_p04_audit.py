#!/usr/bin/env python3
"""
Phase IX Forensic Audit Suite (P9-A .. P9-D):
  - P9-A: Read-only forensic scan & file inventory of formal-math/lattices/{proof/QL,QLStatement}/P02
  - P9-B: Read-only forensic scan & file inventory of formal-math/lattices/{proof/QL,QLStatement}/P03
  - P9-C: Exact C_LRR = 33 cascade into Paper 4's QL/P04/Prelim/Par.lean (`P.sharp`) and
          Density.lean lift-width s optimality audit (s^2 / ln s vs s^4 / ln s).
  - P9-D: Verify Bead124_P03_AdviceBarrier_And_P01Rank4.lean + full 19-certificate check.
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


def scan_dir(subdir: str, pattern: str, max_hits: int = 80):
    base = UPSTREAM / subdir
    hits = []
    if not base.exists():
        return {"exists": False, "files": [], "hits": []}
    files = sorted(str(p.relative_to(UPSTREAM)) for p in base.rglob("*.lean"))
    for rel in files:
        p = UPSTREAM / rel
        txt = p.read_text(errors="ignore")
        for idx, ln in enumerate(txt.splitlines()):
            if re.search(pattern, ln):
                hits.append(f"{rel}:L{idx+1}: {ln.strip()}")
                if len(hits) >= max_hits:
                    return {"exists": True, "files": files, "truncated": True, "hits": hits}
    return {"exists": True, "files": files, "truncated": False, "hits": hits}


def audit_p04_par_and_density():
    par_file = UPSTREAM / "proof/QL/P04/Prelim/Par.lean"
    par_hits = []
    if par_file.exists():
        for idx, ln in enumerate(par_file.read_text(errors="ignore").splitlines()):
            if re.search(r"130|sharp|T\b|tLRR|rhoSet|log|sqrt|def |theorem ", ln):
                par_hits.append(f"L{idx+1}: {ln.strip()}")

    dens_file = UPSTREAM / "proof/QL/Lattice/ReverseMinkowski/Density.lean"
    dens_hits = []
    if dens_file.exists():
        for idx, ln in enumerate(dens_file.read_text(errors="ignore").splitlines()):
            if re.search(r"exp|sqrt|Real\.log|4 \*|pi|def |lemma |theorem ", ln):
                dens_hits.append(f"L{idx+1}: {ln.strip()}")

    t_ratio = math.sqrt(130.0 / 33.0)
    return {
        "par_lean_hits": par_hits[:60],
        "density_lean_hits": dens_hits[:60],
        "p04_T_reduction_factor_130_to_33": round(t_ratio, 6),
        "density_shell_limit_4e2": round(4.0 * math.e * math.e, 6),
        "density_e_quarter_alt_4e": round(4.0 * math.e, 6),
    }


def verify_all_lean_certs():
    certs = sorted(LEAN_DIR.glob("Bead*.lean"))
    rows = []
    for p in certs:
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
    payload = {
        "P9_A_p02_forensics": scan_dir(
            "proof/QL/P02",
            r"39|40|smoothing|Dilate|130|tZero|RS24|rhoSet|Remark|remark|const|def C",
        ),
        "P9_A_stmt_p02": scan_dir(
            "QLStatement/P02",
            r"39|40|smoothing|Dilate|130|tZero|RS24|def |theorem |axiom ",
        ),
        "P9_B_p03_forensics": scan_dir(
            "proof/QL/P03",
            r"Blaschke|blaschke|cubic|advice|reflect|21_2|130|RS24|def C|theorem_21|exponents|lemma ",
        ),
        "P9_B_stmt_p03": scan_dir(
            "QLStatement/P03",
            r"Blaschke|blaschke|cubic|advice|reflect|130|RS24|def |theorem |axiom ",
        ),
        "P9_C_p04_par_and_density": audit_p04_par_and_density(),
        "P9_C_stmt_p04": scan_dir(
            "QLStatement/P04",
            r"130|sharp|T\b|tLRR|rhoSet|log|sqrt|def |theorem |const",
        ),
        "P9_D_lean_certs": verify_all_lean_certs(),
    }
    out = MALA / "results/phase9_forensics.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(payload, indent=2))
    print(json.dumps(payload, indent=2))
