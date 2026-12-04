"""Regression unit tests for BOB-Estimate v3 (`bob_pqc_auditor.py`) and BOB-StructBreak v2 (`bob_struct_break.py`)."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

MALA = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(MALA))

import bob_pqc_auditor as est  # noqa: E402
import bob_struct_break as sb  # noqa: E402


class TestBobSuite(unittest.TestCase):
    def test_builtin_profile_count_and_verdicts(self) -> None:
        self.assertEqual(len(est.BUILTIN_PROFILES), 39)
        for safe_name in (
            "ML-KEM-512",
            "ML-KEM-1024",
            "ML-DSA-87",
            "Falcon-1024",
            "FrodoKEM-640-AES",
            "HAETAE-120-Round2",
            "OpenFHE-BFV-N4096-109b",
            "SEAL-CKKS-N8192-218b",
            "Lattigo-CKKS-N16384-438b",
            "TFHE-rs-LWE-742",
            "TFHE-rs-128b-LWE-879",
            "HEStd-128-N32768-Q881",
            "Hawk-512-Round2",
        ):
            rep = est.audit_profile(est.BUILTIN_PROFILES[safe_name])
            self.assertEqual(rep["verdict"], "SECURE_BEHIND_WALLS", msg=safe_name)

        for crit_name, expected_alert in (
            ("Overstretched-NTRU-512-Q60", "OVERSTRETCHED_SUBFIELD_NTRU"),
            ("FHE-Misconfig-N4096-Q220", "HE_STD_OVERSTRETCHED_RLWE"),
            ("Overstretched-RLWE-N512-Q40", "HE_STD_OVERSTRETCHED_RLWE"),
            ("Sparse-Binary-FHE-N256-HW6", "SPARSE_SECRET_MITM_HYBRID"),
        ):
            rep = est.audit_profile(est.BUILTIN_PROFILES[crit_name])
            self.assertEqual(rep["verdict"], "STRUCTURAL_BREAK", msg=crit_name)
            alert_ids = {a["id"] for a in rep["structural_alerts"]}
            self.assertIn(expected_alert, alert_ids, msg=crit_name)

    def test_cli_fail_on_critical_and_lean_export(self) -> None:
        rc_safe = est.main(["--profile", "OpenFHE-BFV-N4096-109b", "--fail-on-critical"])
        self.assertEqual(rc_safe, 0)

        rc_break = est.main(["--scheme", "rlwe", "--n", "512", "--q-bits", "45", "--fail-on-critical"])
        self.assertEqual(rc_break, 2)

        rc_sparse = est.main([
            "--scheme", "lwe", "--n", "256", "--q-bits", "32",
            "--sigma-e", "3.2", "--sigma-s", "0.15", "--hw", "6", "--fail-on-critical",
        ])
        self.assertEqual(rc_sparse, 2)

        with tempfile.TemporaryDirectory() as td:
            out_lean = Path(td) / "test_export.lean"
            rc = est.main([
                "--profile", "Sparse-Binary-FHE-N256-HW6",
                "--export-lean", str(out_lean),
                "--verify-lean",
            ])
            self.assertEqual(rc, 0)
            self.assertTrue(out_lean.exists())
            text = out_lean.read_text(encoding="utf-8")
            self.assertIn("theorem sparse_secret_hybrid_break", text)
            code_only = "\n".join(line for line in text.splitlines() if not line.lstrip().startswith("/-") and not line.lstrip().startswith("--"))
            self.assertNotIn("sorry", code_only)
            self.assertNotIn("axiom", code_only)

    def test_struct_break_rlwe_and_sparse_fhe_modes(self) -> None:
        r_rlwe = sb.solve_overstretched_rlwe(n=128, q=(1 << 32) - 5, m_sub=48)
        self.assertTrue(r_rlwe["exact_secret_recovered"])
        self.assertTrue(r_rlwe["rlwe_decrypt_exact"])

        r_sparse = sb.solve_sparse_fhe_hybrid(n=96, hw=4, q=(1 << 26) - 5, m_sub=64)
        self.assertTrue(r_sparse["sparse_secret_exact"])


if __name__ == "__main__":
    unittest.main()
