#!/usr/bin/env python3
"""
Phase XIX (Bead141) — Track A: 26-Stratum GIT Nullcone Pigeonhole Collapse (6 -> 13 strict + 13 boundary)
& Exact 6-Orbit / 252 Coordinate 5-Plane Polynomial SOS Sublattice Closure;
Track B: Quantifying Walls 1-3 (PartThree Weyl Lift, Anisotropic Covariance Impossibility in Width.lean,
& ML-DSA-87 Cyclotomic Galois Separation); All 36/36 Mathlib-Free Lean v4.34.1 Certificates.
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
from scipy.optimize import minimize

MALA = Path(__file__).resolve().parent
ROOT = MALA.parent
FORMAL_MATH = ROOT / "formal-math"
LEAN_EXE = "lean"


def _enumerate_26_maximal_strata():
    edges = [(i, j) for i in range(5) for j in range(i + 1, 5)]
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

        def gen_prof(idx_lvl: int, prev_r: int):
            if idx_lvl == len(levels) - 1:
                if 5 <= len(cum_edges[idx_lvl]):
                    yield (5,)
                return
            for r in range(prev_r, min(5, len(cum_edges[idx_lvl])) + 1):
                for tail in gen_prof(idx_lvl + 1, r):
                    yield (r,) + tail

        for prof in gen_prof(0, 0):
            wt_sum = prof[0] * levels[0] + sum(
                (prof[j] - prof[j - 1]) * levels[j] for j in range(1, len(levels))
            )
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
        return all(
            any(set(S1).issubset(set(S2)) and r1 >= r2 for S1, r1 in C1)
            for S2, r2 in C2
        )

    maximal_strata = [
        (k, unstable_patterns[k])
        for k in unstable_patterns
        if not any(k != o and _implies(k, o) for o in unstable_patterns)
    ]
    assert len(maximal_strata) == 26
    return edges, maximal_strata


def p19_a_nullcone_26_collapse_and_orbits() -> dict:
    edges, maximal_strata = _enumerate_26_maximal_strata()
    L_vecs = [
        ("L1(1,4)", (4, -1, -1, -1, -1)),
        ("L2(2,3)", (3, 3, -2, -2, -2)),
        ("L3(3,2)", (2, 2, 2, -3, -3)),
        ("L4(4,1)", (1, 1, 1, 1, -4)),
    ]

    strict_original_2block = []
    newly_collapsed_strict = []
    boundary_zero_strata = []
    stratum_records = []

    for m, (conds, (w_vec, prof, levels)) in enumerate(maximal_strata):
        pigeon_ok = []
        for lbl, L in L_vecs:
            e_wt = [L[u] + L[v] for u, v in edges]
            lvls = sorted(set(e_wt), reverse=True)
            r_lbs = []
            for l_idx in range(len(lvls) - 1):
                A_l = {c for c in range(10) if e_wt[c] >= lvls[l_idx]}
                lb = max([0] + [r_j - len(set(S_j) - A_l) for S_j, r_j in conds])
                r_lbs.append(lb)
            wt_lb = (
                sum(
                    r_lbs[l_idx] * (lvls[l_idx] - lvls[l_idx + 1])
                    for l_idx in range(len(lvls) - 1)
                )
                + 5 * lvls[-1]
            )
            if wt_lb >= 0:
                pigeon_ok.append((lbl, wt_lb))

        strict_matches = [(lbl, w) for lbl, w in pigeon_ok if w >= 5]
        blocks = []
        cur = None
        for v in w_vec:
            if v != cur:
                blocks.append(1)
                cur = v
            else:
                blocks[-1] += 1

        if m < 6:
            assert len(blocks) == 2 and strict_matches
            strict_original_2block.append(m)
        elif strict_matches:
            newly_collapsed_strict.append(m)
        else:
            assert any(w == 0 for _, w in pigeon_ok)
            boundary_zero_strata.append(m)

        stratum_records.append(
            {
                "stratum": m,
                "w_vec": list(w_vec),
                "blocks": blocks,
                "pigeonhole_2block": pigeon_ok,
                "strict_2block_collapsed": bool(strict_matches),
            }
        )

    assert len(strict_original_2block) == 6
    assert newly_collapsed_strict == [7, 9, 11, 13, 15, 16, 21]
    assert boundary_zero_strata == [6, 8, 10, 12, 14, 17, 18, 19, 20, 22, 23, 24, 25]

    # S_5-orbits across all 252 coordinate 5-planes & symbolic SOS identities
    planes = list(itertools.combinations(range(10), 5))
    edge_map = {}
    for idx, (u, v) in enumerate(edges):
        edge_map[(u, v)] = idx
        edge_map[(v, u)] = idx
    perms = list(itertools.permutations(range(5)))
    seen = set()
    orbit_sizes = []
    for Q in planes:
        if Q in seen:
            continue
        orb = set()
        for p in perms:
            Qp = tuple(sorted(edge_map[(p[edges[c][0]], p[edges[c][1]])] for c in Q))
            orb.add(Qp)
            seen.add(Qp)
        d = sorted([sum((edges[c][0] == v) + (edges[c][1] == v) for c in Q) for v in range(5)], reverse=True)
        orbit_sizes.append({"rep": list(Q), "size": len(orb), "deg_seq": d})

    assert sum(o["size"] for o in orbit_sizes) == 252
    assert [o["size"] for o in orbit_sizes] == [30, 30, 60, 60, 60, 12]

    # Count unique compatible coordinate 5-planes in [6..25]
    compat_multi = set()
    for m in range(6, 26):
        conds, _ = maximal_strata[m]
        for Q in planes:
            if all(len(set(Q) & set(S)) >= r for S, r in conds):
                compat_multi.add(Q)
    assert len(compat_multi) == 127

    # Exact SymPy SOS checks for all 6 S_5-orbits
    r_sym = sp.symbols("r0:5")
    R_sym = sp.zeros(5, 5)
    for i in range(5):
        R_sym[i, i] = r_sym[i]
        for j in range(i + 1, 5):
            R_sym[i, j] = sp.Symbol(f"u{i}{j}")
    W2_sym = sp.zeros(10, 10)
    for c, (p, q) in enumerate(edges):
        for row, (a, b) in enumerate(edges):
            W2_sym[row, c] = R_sym[a, p] * R_sym[b, q] - R_sym[a, q] * R_sym[b, p]
    r0, r1, r2, r3, r4 = r_sym
    u01, u02, u03, u04, u12, u13, u14, u23, u24, u34 = [
        R_sym[i, j] for i in range(5) for j in range(i + 1, 5)
    ]
    G_sym = R_sym.T * R_sym

    lower_nz = sum(1 for r_i in range(10) for c_i in range(r_i) if W2_sym[r_i, c_i] != 0)
    assert lower_nz == 0

    def sos_sum(cols):
        sub = W2_sym[:, cols]
        return sum((sub[list(p), :].det() ** 2 for p in planes), sp.Integer(0))

    id1 = sp.expand(sos_sum([0, 1, 2, 3, 4]) - G_sym[[0], [0]].det() ** 2 * G_sym[[0, 1, 2], [0, 1, 2]].det() * G_sym.det()) == 0
    id2 = sp.expand(sos_sum([0, 1, 2, 4, 5]) - G_sym[[0, 1], [0, 1]].det() * G_sym[[0, 1, 2, 3], [0, 1, 2, 3]].det() ** 2) == 0
    id3 = sp.expand(
        sos_sum([0, 1, 2, 4, 6])
        - G_sym[[0, 1], [0, 1]].det() * G_sym[[0, 1, 2, 3], [0, 1, 2, 3]].det() * G_sym[[0, 1, 2, 4], [0, 1, 2, 4]].det()
        - (r0 ** 3 * r1 ** 2 * r2 ** 2 * r3 * r4 * u01) ** 2
    ) == 0
    id4 = sp.expand(
        sos_sum([0, 1, 2, 4, 9])
        - G_sym[[0], [0]].det() * G_sym[[0, 1, 2], [0, 1, 2]].det() * G_sym.det() * G_sym[[3], [3]].det()
        - (r0 ** 3 * r1 ** 2 * r2 ** 2 * r3) ** 2 * ((r3 * u14 - u13 * u34) ** 2 + (r3 * u24 - u23 * u34) ** 2)
    ) == 0
    id5 = sp.expand(
        sos_sum([0, 1, 2, 6, 8])
        - G_sym[[0], [0]].det() * G_sym[[0, 1, 2, 4], [0, 1, 2, 4]].det() * G_sym.det()
        - (r0 ** 6 * r1 ** 2 * r2 ** 2 * r3 ** 2)
        * (
            r1 ** 2 * r2 ** 2 * (u34 ** 2 + r4 ** 2) * (u14 ** 2 + u24 ** 2 + u34 ** 2)
            + r4 ** 2 * (r4 ** 2 + u34 ** 2) * (r1 * u02 - u01 * u12) ** 2
            + r2 ** 2 * r4 ** 2 * (r4 ** 2 + u34 ** 2) * u01 ** 2
            + r4 ** 2 * ((r1 * u02 - u01 * u12) * u24 + r2 * u01 * u14) ** 2
        )
    ) == 0
    id6 = sp.expand(W2_sym[[0, 1, 5, 8, 9], [0, 1, 5, 8, 9]].det() ** 2 - G_sym.det() ** 2) == 0
    assert all([id1, id2, id3, id4, id5, id6])

    # Boundary-plane verification on Stratum 6 W_edge = [01,02,12,04,14]:
    id_wedge = sp.expand(
        sos_sum([0, 1, 3, 4, 6])
        - G_sym[[0, 1], [0, 1]].det() * G_sym[[0, 1, 2, 4], [0, 1, 2, 4]].det() ** 2
    ) == 0
    assert id_wedge

    # Skewed D_5* (SL_5(Z)-transformed) sanity check across all [6..25]
    e_a = np.array([e[0] for e in edges])
    e_b = np.array([e[1] for e in edges])
    B_D5star = np.array(
        [[1, 0, 0, 0, 0.5], [0, 1, 0, 0, 0.5], [0, 0, 1, 0, 0.5], [0, 0, 0, 1, 0.5], [0, 0, 0, 0, 0.5]],
        dtype=float,
    ) * (4.0 ** 0.1)
    rng_np = random.Random(42)
    g_big = np.eye(5, dtype=float)
    for _ in range(15):
        i, j = rng_np.sample(range(5), 2)
        g_big[:, i] += rng_np.choice([-2, -1, 1, 2]) * g_big[:, j]
    _, R_d5 = np.linalg.qr(B_D5star @ g_big)
    W2_d5 = R_d5[np.ix_(e_a, e_a)] * R_d5[np.ix_(e_b, e_b)] - R_d5[np.ix_(e_a, e_b)] * R_d5[np.ix_(e_b, e_a)]

    skew_d5_mins = {}
    for idx in range(6, 26):
        conds, _ = maximal_strata[idx]
        min_d = 1e18
        for _ in range(30):
            W = np.zeros((5, 10), dtype=float)
            prev_r = 0
            for S, r_k in conds:
                for row in range(prev_r, r_k):
                    for c in S:
                        W[row, c] = rng_np.randint(-2, 2)
                    if np.all(W[row] == 0):
                        W[row, S[0]] = 1
                prev_r = r_k
            if np.linalg.matrix_rank(W) == 5:
                img = W @ W2_d5.T
                d_v = float(np.linalg.det(img @ img.T))
                if d_v < min_d:
                    min_d = d_v
        skew_d5_mins[str(idx)] = round(min_d, 2)

    return {
        "probe": "P19-A",
        "total_maximal_strata": 26,
        "original_strict_2block": strict_original_2block,
        "newly_collapsed_strict_2block": newly_collapsed_strict,
        "strict_2block_total_count": len(strict_original_2block) + len(newly_collapsed_strict),
        "weak_parabolic_boundary_strata": boundary_zero_strata,
        "weak_parabolic_total_count": 26,
        "w2_lower_triangular_nonzeros": lower_nz,
        "s5_coordinate_orbits": orbit_sizes,
        "sympy_exact_orbit_sos_all_6": all([id1, id2, id3, id4, id5, id6]),
        "stratum6_boundary_wedge_exact_det_id": id_wedge,
        "compat_multi_coordinate_5planes": len(compat_multi),
        "skewed_d5star_min_det_across_6_25": min(skew_d5_mins.values()),
        "skewed_d5star_per_stratum": skew_d5_mins,
        "stratum_records": stratum_records,
    }


def p19_b_wall2_anisotropic_width() -> dict:
    with open(MALA / "results/phase3_breakthroughs.json") as f:
        p3 = json.load(f)["P3_B_uncond_prop74"]

    ladder = []
    for row in p3["m_ladder"]:
        if row["m"] in (64, 128, 256, 512, 1024, 2048, 2950, 3550):
            m = row["m"]
            cs_floor = (m * m) / (2.0 * math.pi)
            iso_width_x1 = m * ((math.sqrt(m) + math.sqrt(2.0)) ** 2) / (2.0 * math.pi)
            ladder.append(
                {
                    "m": m,
                    "anisotropic_cs_floor_m2_over_2pi": round(cs_floor, 2),
                    "isotropic_x1_lower_bound": round(iso_width_x1, 2),
                    "p3_uncond_R": row["R_uncond"],
                    "p3_over_cs_floor": round(row["R_uncond"] / cs_floor, 4),
                    "part5_uncond_log2_prep": row["part5_uncond_log2_prep"],
                    "classical_0146m": row["classical_0146m"],
                }
            )

    # Empirical test across 200 random anisotropic SPD matrices A = H^{-1/2} G H^{-1/2} in dims m=16, 64
    rng = np.random.default_rng(2026)
    min_ratio_16 = 1e9
    min_ratio_64 = 1e9
    max_ratio_64 = 0.0
    for dim in (16, 64):
        for _ in range(200):
            eigs = np.exp(rng.normal(0.0, 1.2, size=dim))
            cs_rat = float(np.sum(eigs) * np.sum(1.0 / eigs)) / (dim * dim)
            wc_rat = float(np.sum(eigs) / np.min(eigs)) / dim
            rat = min(cs_rat, wc_rat)
            if dim == 16 and rat < min_ratio_16:
                min_ratio_16 = rat
            if dim == 64:
                if rat < min_ratio_64:
                    min_ratio_64 = rat
                if cs_rat > max_ratio_64:
                    max_ratio_64 = cs_rat

    assert min_ratio_16 >= 1.0001 and min_ratio_64 >= 1.0001
    return {
        "probe": "P19-B",
        "title": "Wall 2: General Anisotropic Covariance Impossibility inside Banaszczyk Width(G, H, s, x)",
        "theorem": "Tr(A)*Tr(A^{-1}) >= m^2 and m*lambda_min(A)^{-1}*Tr(A) >= m^2 for all H in PD_m(R), equality iff H = c*G",
        "m_ladder": ladder,
        "crossover_m_vs_0146m": p3["crossovers"]["part5_uncond_vs_0146m"],
        "empirical_aniso_min_ratio_m16": round(min_ratio_16, 6),
        "empirical_aniso_min_ratio_m64": round(min_ratio_64, 6),
        "empirical_aniso_max_penalty_m64": round(max_ratio_64, 4),
    }


def p19_c_walls_1_and_3() -> dict:
    with open(MALA / "results/phase6_breakthroughs.json") as f:
        p6 = json.load(f)
    pub = p6["P6_B_downstream_cascade"]["published_vs_tightened_ladder"][0]
    asym = p6["P6_B_downstream_cascade"]["published_vs_tightened_ladder"][-1]

    # Wall 3: ML-DSA-87 VJ.lean vs cyclotomic Galois
    n = 256
    gal_order = n  # phi(512) = 256 = 2^8
    gal_log2 = int(round(math.log2(gal_order)))
    J = 97
    vJ = ((J + 1.0) ** ((J + 1.0) / (2.0 * J))) / math.sqrt(J)
    list_log2_J97 = (J - 1) * math.log2(1.0 + 2.0 / vJ)
    phase15_exp = (J + 1) ** 2
    decoding_rank_k_star = 2 * J - 1  # max(15+1, 2*97-1) = 193
    sampling_rank_log2_C1 = math.log2(2 * n) * (decoding_rank_k_star ** 2) + (decoding_rank_k_star ** 4)

    return {
        "probe": "P19-C",
        "wall1_weyl_vs_m1_exterior": {
            "published_unitsA_log2_n256_k4": pub["unitsA_log2_n256_k4"],
            "asymptotic_unitsA_log2_n256_k4": asym["unitsA_log2_n256_k4"],
            "m1_gr5_10_plucker_dim": 252,
            "ratio_asymptotic_to_252": round(asym["unitsA_log2_n256_k4"] / 252.0, 2),
        },
        "wall3_mldsa87_galois_vs_vj": {
            "n": n,
            "galois_order": gal_order,
            "galois_log2": gal_log2,
            "J_min_VJ": J,
            "v_J": round(vJ, 6),
            "list_size_log2_exact": round(list_log2_J97, 2),
            "list_size_minus_galois_log2": round(list_log2_J97 - gal_log2, 2),
            "phase15_Jplus1_sq_exp": phase15_exp,
            "phase15_minus_galois_exp": phase15_exp - gal_log2,
            "decodingRank_k_star": decoding_rank_k_star,
            "k_star_pow4": decoding_rank_k_star ** 4,
            "samplingRank_m_star_log2_C1": round(sampling_rank_log2_C1, 2),
        },
    }


def p19_d_all_36_lean_and_clean() -> dict:
    lean_files = sorted((MALA / "lean").glob("Bead*.lean"))
    certs = []
    tot_sec = 0.0
    max_rss = 0.0
    all_pass = True

    for lf in lean_files:
        text = lf.read_text()
        has_bad = bool(re.search(r"\b(sorry|admit|axiom)\b", text, re.I))
        proc = subprocess.run(
            ["/usr/bin/time", "-l", LEAN_EXE, str(lf)],
            capture_output=True,
            text=True,
        )
        m_real = re.search(r"(\d+\.\d+)\s+real", proc.stderr)
        m_rss = re.search(r"(\d+)\s+maximum resident set size", proc.stderr)
        sec = float(m_real.group(1)) if m_real else 0.0
        rss_mb = float(m_rss.group(1)) / (1024 * 1024) if m_rss else 0.0
        tot_sec += sec
        max_rss = max(max_rss, rss_mb)
        warnings = proc.stdout.count("warning:")
        ok = (proc.returncode == 0) and (not has_bad) and (warnings == 0)
        if not ok:
            all_pass = False
        certs.append(
            {
                "file": lf.name,
                "lines": len(text.splitlines()),
                "exit": proc.returncode,
                "sorry": int(has_bad),
                "warnings": warnings,
                "sec": round(sec, 3),
                "rss_mb": round(rss_mb, 1),
            }
        )

    gm = subprocess.run(["git", "-C", str(FORMAL_MATH), "status", "--short"], capture_output=True, text=True)
    formal_math_clean = gm.returncode == 0 and gm.stdout.strip() == ""
    assert len(certs) == 36, f"Expected 36 certs, got {len(certs)}"
    assert all_pass and formal_math_clean, f"all_pass={all_pass}, clean={formal_math_clean}"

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
    payload = {
        "P19_A_nullcone_26_collapse_and_orbits": p19_a_nullcone_26_collapse_and_orbits(),
        "P19_B_wall2_anisotropic_width": p19_b_wall2_anisotropic_width(),
        "P19_C_walls_1_and_3": p19_c_walls_1_and_3(),
        "P19_D_all_36_lean_and_clean": p19_d_all_36_lean_and_clean(),
        "elapsed_sec": round(time.time() - t0, 2),
    }
    out = MALA / "results/phase19_walls_and_multi_nullcone.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(payload, indent=2))
    print(json.dumps({k: v for k, v in payload.items() if k != "P19_D_all_36_lean_and_clean"}, indent=2))
    print("P19_D summary:", {k: v for k, v in payload["P19_D_all_36_lean_and_clean"].items() if k != "certs"})
    print("Bead141:", payload["P19_D_all_36_lean_and_clean"]["certs"][-1])


if __name__ == "__main__":
    main()
