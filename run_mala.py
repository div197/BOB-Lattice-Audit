"""Runner for the 108-Test BOB-Lattice Research Mala."""

from __future__ import annotations

import argparse
import importlib
import json
import os
import time
from pathlib import Path
from typing import Dict, List

RESULTS_DIR = Path(__file__).resolve().parent / "results"

CHAPTER_MODULES = {
    1: ("mala.ch1_class_states", "run_chapter1"),
    2: ("mala.ch2_decoding", "run_chapter2"),
    3: ("mala.ch3_weyl_modules", "run_chapter3"),
    4: ("mala.ch4_slopes_filtrations", "run_chapter4"),
    5: ("mala.ch5_mlwe_ntru", "run_chapter5"),
    6: ("mala.ch6_ideals_isometries", "run_chapter6"),
    7: ("mala.ch7_smoothing_regev", "run_chapter7"),
    8: ("mala.ch8_dual_converse", "run_chapter8"),
    9: ("mala.ch9_bost_adaptive", "run_chapter9"),
}


def run_chapters(chapters: List[int]) -> Dict[int, List[dict]]:
    """Run requested chapter modules and persist per-chapter JSON outputs."""
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    outputs: Dict[int, List[dict]] = {}
    for ch in chapters:
        mod_name, fn_name = CHAPTER_MODULES[ch]
        mod = importlib.import_module(mod_name)
        fn = getattr(mod, fn_name)
        t0 = time.perf_counter()
        res = fn()
        dt = time.perf_counter() - t0
        payload = {"chapter": ch, "elapsed_sec": round(dt, 3), "beads": res}
        out_path = RESULTS_DIR / f"ch{ch}.json"
        out_path.write_text(json.dumps(payload, indent=2))
        passed = sum(1 for r in res if r["status"] == "PASS")
        print(f"Chapter {ch}: {passed}/{len(res)} PASS in {dt:.2f}s -> {out_path}")
        for r in res:
            if r["status"] != "PASS":
                print(f"  FAIL Bead {r['bead']}: {r['title']}")
        outputs[ch] = res
    return outputs


def main() -> None:
    parser = argparse.ArgumentParser(description="Run BOB-Lattice 108-bead research suite.")
    parser.add_argument("--chapters", type=int, nargs="*", default=None, help="Chapter numbers 1..9")
    parser.add_argument("--all", action="store_true", help="Run all 9 chapters + synthesis")
    args = parser.parse_args()
    chapters = sorted(CHAPTER_MODULES.keys()) if args.all else (args.chapters or [1, 2, 3])
    outputs = run_chapters(chapters)
    if args.all:
        from mala.meru_synthesis import bead_108

        b108 = bead_108()
        all_beads = [b for ch in chapters for b in outputs[ch]] + [b108]
        total_passed = sum(1 for b in all_beads if b["status"] == "PASS")
        print(f"Total: {total_passed}/{len(all_beads)} PASS")


if __name__ == "__main__":
    main()
