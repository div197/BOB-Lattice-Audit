"""Regression unit tests for BOB-Estimate v4 (`bob_pqc_auditor.py`) and BOB-StructBreak v2 (`bob_struct_break.py`)."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

import numpy as np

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

    def test_nist_and_hestd_unified_parity_curves(self) -> None:
        ladders = [
            ("ML-KEM-512", "ML-KEM-768", "ML-KEM-1024"),
            ("ML-DSA-44", "ML-DSA-65", "ML-DSA-87"),
            ("FrodoKEM-640-AES", "FrodoKEM-976-AES", "FrodoKEM-1344-AES"),
            ("Falcon-512", "Falcon-1024"),
        ]
        for group in ladders:
            prev_uni = 0.0
            prev_usvp = 0.0
            for name in group:
                rep = est.audit_profile(est.BUILTIN_PROFILES[name])
                usvp = float(rep["classical_usvp"]["classical_bits"])
                hyb = float(rep["primal_hybrid"]["classical_bits"])
                dual = rep["dual_matzov"]
                uni = rep["unified_security"]
                uni_cl = float(uni["classical_bits"])
                self.assertLessEqual(uni_cl, usvp + 1e-6, msg=name)
                self.assertLessEqual(uni_cl, hyb + 1e-6, msg=name)
                if dual.get("applicable"):
                    self.assertLessEqual(uni_cl, float(dual["classical_bits"]) + 1e-6, msg=name)
                self.assertGreater(uni_cl, prev_uni, msg=name)
                self.assertGreater(usvp, prev_usvp, msg=name)
                prev_uni = uni_cl
                prev_usvp = usvp

        min_floors = {
            "ML-KEM-512": 100.0,
            "ML-KEM-768": 160.0,
            "ML-KEM-1024": 230.0,
            "ML-DSA-44": 110.0,
            "ML-DSA-65": 165.0,
            "ML-DSA-87": 230.0,
            "FrodoKEM-640-AES": 130.0,
            "FrodoKEM-976-AES": 190.0,
            "FrodoKEM-1344-AES": 240.0,
            "Falcon-512": 135.0,
            "Falcon-1024": 270.0,
            "OpenFHE-BFV-N4096-109b": 85.0,
            "SEAL-CKKS-N8192-218b": 85.0,
            "Lattigo-CKKS-N16384-438b": 85.0,
            "HEStd-128-N32768-Q881": 85.0,
            "TFHE-rs-LWE-742": 80.0,
            "TFHE-rs-128b-LWE-879": 80.0,
        }
        for name, floor_cl in min_floors.items():
            rep = est.audit_profile(est.BUILTIN_PROFILES[name])
            uni_cl = float(rep["unified_security"]["classical_bits"])
            self.assertGreaterEqual(uni_cl, floor_cl, msg=name)

    def test_sparse_hybrid_separation_and_lean_verification(self) -> None:
        sp = est.SchemeProfile(
            name="SparseHyb-N1024-HW48-Q28",
            scheme="rlwe",
            n=1024,
            k=1,
            q=(1 << 28) - 1,
            sigma_e=3.2,
            sigma_s=(48.0 / 1024.0) ** 0.5,
            m_samples=2048,
            eta_s=1,
            secret_hw=48,
        )
        rep = est.audit_profile(sp)
        usvp_cl = float(rep["classical_usvp"]["classical_bits"])
        hyb_cl = float(rep["primal_hybrid"]["classical_bits"])
        uni_cl = float(rep["unified_security"]["classical_bits"])
        mitm_cl = est._log2_comb(sp.n_secret // 2, sp.secret_hw // 2)  # type: ignore[operator]
        self.assertGreater(usvp_cl, 80.0)
        self.assertGreater(mitm_cl, 120.0)
        self.assertLess(hyb_cl, 65.0)
        self.assertLess(uni_cl, 65.0)
        self.assertEqual(rep["verdict"], "STRUCTURAL_BREAK")
        alert_ids = {a["id"] for a in rep["structural_alerts"]}
        self.assertIn("SPARSE_SECRET_MITM_HYBRID", alert_ids)

        with tempfile.TemporaryDirectory() as td:
            lp = Path(td) / "sparse_hyb.lean"
            text = est.export_lean_certificate(rep, str(lp))
            self.assertIn("theorem unified_le_classical_usvp", text)
            self.assertIn("theorem sparse_secret_hybrid_break", text)
            self.assertIn("theorem he_std_overstretch_break", text)
            vr = est.verify_lean_file(str(lp))
            self.assertEqual(vr["returncode"], 0, msg=vr)
            self.assertEqual(vr["warnings"], "", msg=vr)

    def test_large_dim_dilatereduce_composite_and_giant_q(self) -> None:
        # 1. Sub-smoothing DilateReduce at n > 256 (universal threshold q >= 2^{n_eff/2})
        p_dil = est.SchemeProfile(
            name="SubSmooth-N512-Q260",
            scheme="rlwe",
            n=512,
            k=1,
            q=(1 << 260) - 1,
            sigma_e=3.2,
            sigma_s=0.8165,
            m_samples=512,
        )
        r_dil = est.audit_profile(p_dil)
        self.assertEqual(r_dil["verdict"], "STRUCTURAL_BREAK")
        self.assertIn("SUB_SMOOTHING_DILATEREDUCE", {a["id"] for a in r_dil["structural_alerts"]})

        # 2. Composite non-power-of-2 NTRU subfield + composite RLWE vs compact composite RLWE
        p_ntru = est.SchemeProfile(
            name="CompositeNTRU-384-Q55", scheme="ntru", n=384, k=1, q=(1 << 55) - 1, sigma_e=1.0, m_samples=384
        )
        r_ntru = est.audit_profile(p_ntru)
        self.assertEqual(r_ntru["verdict"], "STRUCTURAL_BREAK")
        self.assertIn("OVERSTRETCHED_SUBFIELD_NTRU", {a["id"] for a in r_ntru["structural_alerts"]})

        p_crlwe = est.SchemeProfile(
            name="CompositeRLWE-192-Q36",
            scheme="rlwe",
            n=192,
            k=1,
            q=(1 << 36) - 1,
            sigma_e=3.2,
            sigma_s=0.8165,
            m_samples=192,
        )
        r_crlwe = est.audit_profile(p_crlwe)
        self.assertEqual(r_crlwe["verdict"], "STRUCTURAL_BREAK")
        self.assertIn("COMPOSITE_CYCLOTOMIC_SUBFIELD_OVERSTRETCH", {a["id"] for a in r_crlwe["structural_alerts"]})

        p_safe_crlwe = est.SchemeProfile(
            name="CompactCompositeRLWE-1536-Q32",
            scheme="rlwe",
            n=1536,
            k=1,
            q=(1 << 32) - 1,
            sigma_e=3.2,
            sigma_s=0.8165,
            m_samples=1536,
        )
        r_safe_crlwe = est.audit_profile(p_safe_crlwe)
        self.assertEqual(r_safe_crlwe["verdict"], "SECURE_BEHIND_WALLS")
        self.assertNotIn("COMPOSITE_CYCLOTOMIC_SUBFIELD_OVERSTRETCH", {a["id"] for a in r_safe_crlwe["structural_alerts"]})

        # 3. Huge FHE q >= 2^{1024} without float(int) overflow
        p_huge = est.SchemeProfile(
            name="HugeFHE-N65536-Q1500",
            scheme="rlwe",
            n=65536,
            k=1,
            q=(1 << 1500) - 1,
            sigma_e=3.2,
            sigma_s=0.8165,
            m_samples=65536,
        )
        self.assertAlmostEqual(p_huge.log2_q, 1500.0, delta=0.05)
        r_huge = est.audit_profile(p_huge)
        self.assertEqual(r_huge["verdict"], "SECURE_BEHIND_WALLS")
        self.assertGreater(float(r_huge["unified_security"]["classical_bits"]), 100.0)

    def test_config_json_parser_and_cli_roundtrip(self) -> None:
        cfgs = [
            {
                "name": "OpenFHE-Sparse-Test",
                "RingDim": 4096,
                "FirstModSize": 60,
                "ScalingModSize": 40,
                "MultiplicativeDepth": 1,
                "SecretKeyDist": "SPARSE_TERNARY",
                "SecretKeyWeight": 64,
                "StandardDeviation": 3.19,
            },
            {
                "poly_modulus_degree": 8192,
                "coeff_modulus_bit_counts": [60, 40, 40, 60],
                "noise_standard_deviation": 3.2,
            },
            {
                "LogN": 14,
                "LogQ": [55, 40, 40, 55, 55, 55],
                "LogP": [60, 60],
                "Xe": {"Sigma": 3.2},
                "Xs": {"P": 0.6667},
            },
            {
                "lwe_dimension": 879,
                "ciphertext_modulus": "Native",
                "lwe_noise_distribution": {"TUniform": {"bound_log2": 43}},
            },
            {
                "name": "Custom-MLWE-Check",
                "scheme": "mlwe",
                "n": 256,
                "k": 3,
                "q_bits": 12,
                "sigma_e": 1.0,
                "sigma_s": 1.0,
            },
        ]
        with tempfile.TemporaryDirectory() as td:
            cfg_path = Path(td) / "configs.json"
            out_path = Path(td) / "audit_out.json"
            cfg_path.write_text(json.dumps(cfgs), encoding="utf-8")

            profs = est.parse_config_json(str(cfg_path))
            self.assertEqual(len(profs), 5)
            self.assertEqual(profs[0].secret_hw, 64)
            self.assertAlmostEqual(profs[1].log2_q, 200.0, delta=0.1)
            self.assertEqual(profs[2].n, 16384)
            self.assertAlmostEqual(profs[2].log2_q, 420.0, delta=0.1)
            self.assertEqual(profs[3].scheme, "lwe")
            self.assertEqual(profs[3].n, 879)

            rc = est.main(["--config-json", str(cfg_path), "--json", str(out_path)])
            self.assertEqual(rc, 0)
            payload = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(len(payload["reports"]), 5)
            self.assertEqual(payload["reports"][0]["verdict"], "STRUCTURAL_BREAK")
            self.assertEqual(payload["reports"][1]["verdict"], "SECURE_BEHIND_WALLS")
            self.assertEqual(payload["reports"][2]["verdict"], "SECURE_BEHIND_WALLS")

    def test_gram_npy_scrambled_direct_sum_cli_and_fallback(self) -> None:
        rng = np.random.default_rng(42)
        b1 = rng.integers(-3, 4, size=(16, 16)) + 6 * np.eye(16, dtype=np.int64)
        b2 = rng.integers(-3, 4, size=(48, 48)) + 8 * np.eye(48, dtype=np.int64)
        b_orth = np.zeros((64, 64), dtype=np.int64)
        b_orth[:16, :16] = b1
        b_orth[16:, 16:] = b2
        u = np.eye(64, dtype=np.int64)
        for _ in range(120):
            i, j = rng.choice(64, size=2, replace=False)
            u[i] += rng.choice([-1, 1]) * u[j]
        b_scr = u @ b_orth
        g_scr = b_scr.astype(np.float64) @ b_scr.astype(np.float64).T

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            b_path = tdp / "scrambled_basis.npy"
            g_path = tdp / "scrambled_gram.npy"
            out_json = tdp / "gram_out.json"
            np.save(b_path, b_scr)
            np.save(g_path, g_scr)

            info_b = est.analyze_gram_matrix(str(b_path))
            self.assertEqual(info_b["input_kind"], "basis")
            self.assertEqual(info_b["block_sizes"], [48, 16])
            self.assertTrue(info_b["has_orthogonal_split"])

            info_g = est.analyze_gram_matrix(str(g_path))
            self.assertEqual(info_g["input_kind"], "gram")
            self.assertEqual(info_g["block_sizes"], [48, 16])
            self.assertTrue(info_g["has_orthogonal_split"])

            # Both standalone --gram-npy and combined --scheme + --gram-npy trigger critical exit 2
            rc_standalone = est.main(["--gram-npy", str(b_path), "--fail-on-critical"])
            self.assertEqual(rc_standalone, 2)

            rc_paired = est.main([
                "--scheme", "lwe", "--n", "32", "--m-samples", "32", "--q", "12289",
                "--gram-npy", str(g_path), "--json", str(out_json), "--fail-on-critical",
            ])
            self.assertEqual(rc_paired, 2)
            rep = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(rep["verdict"], "STRUCTURAL_BREAK")
            self.assertIn("ORTHOGONAL_DIRECT_SUM_FRAGILITY", {a["id"] for a in rep["structural_alerts"]})
            self.assertEqual(rep["gram_analysis"]["block_sizes"], [48, 16])

        # Pure-NumPy Cholesky-LLL fallback without fpylll splits scrambled (12 + 20)
        rng2 = np.random.default_rng(7)
        s1 = rng2.integers(-2, 3, size=(12, 12)) + 5 * np.eye(12, dtype=np.int64)
        s2 = rng2.integers(-2, 3, size=(20, 20)) + 6 * np.eye(20, dtype=np.int64)
        s_orth = np.zeros((32, 32), dtype=np.int64)
        s_orth[:12, :12] = s1
        s_orth[12:, 12:] = s2
        u2 = np.eye(32, dtype=np.int64)
        for _ in range(40):
            i, j = rng2.choice(32, size=2, replace=False)
            u2[i] += rng2.choice([-1, 1]) * u2[j]
        m2 = (u2 @ s_orth).astype(np.float64)
        g_red = est._cholesky_lll_gram(m2 @ m2.T)
        self.assertEqual(est._connected_gram_block_sizes(g_red, rel_tol=1e-5), [20, 12])


if __name__ == "__main__":
    unittest.main()
