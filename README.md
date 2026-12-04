# BOB-Lattice-Audit (`mala-research`)

> **An independent computational audit, mathematical sharpening, Lean-4-certifying PQC/FHE security estimator (`BOB-Estimate`), and 37-certificate Mathlib-free Lean 4 formalization of Anthropic's November 2026 lattice-cryptography papers (`formal-math/lattices/`).**

**Author:** Divyanshu Singh Chouhan — CEO & Founder, ABC Steps Technologies Pvt Ltd ([ABCsteps.com](https://abcsteps.com)), Jodhpur, Rajasthan, India (`divyanshu@abcsteps.com`)  
**Repository:** [https://github.com/div197/BOB-Lattice-Audit](https://github.com/div197/BOB-Lattice-Audit) · [`mala-research/`](.)  
**Monograph:** [`paper/bob_lattice_audit.pdf`](paper/bob_lattice_audit.pdf) (**52 pages**, compiled from [`paper/bob_lattice_audit.tex`](paper/bob_lattice_audit.tex) with **`0` compiler warnings**)  
**Preprint Status:** IACR ePrint Submission **`xxxx/113777`** *(confirmed; in editorial review — holds Phase XVII v1, `Revise` available for v2)* · arXiv **`cs.CR` / `cs.AI`** Draft **`8471355`** ([`paper/arxiv_bob_lattice_audit.tar.gz`](paper/arxiv_bob_lattice_audit.tar.gz), awaiting external `cs.CR` endorsement `NJPXEG`)  
**Formal Verification:** **38 / 38** standalone Mathlib-free Lean `v4.34.1` certificates (`12,340` lines, `0 sorry`, `0 admit`, `0 axiom`, `0` warnings; `96.39 s` total compile time, `<= 1,206.7 MB` peak RSS)  
**Upstream Hygiene:** `formal-math/` remains **100% unmodified** (`0` dirty files). All probes, proofs, cryptanalytic attacks, and builds run cleanly on a single MacBook (`Python 3.13`, `numpy`, `scipy`, `sympy`, optional `fpylll`, standalone `lean v4.34.1`, `tectonic`).

---

## Table of Contents

1. [Overview & Epistemic Standard](#overview--epistemic-standard)
2. [Executive Breakthrough Summary Across All Four Papers](#executive-breakthrough-summary-across-all-four-papers)
3. [Taxonomic Audit Matrix: Tightenable Proof Slack vs. Structural Walls vs. Open Frontiers](#taxonomic-audit-matrix-tightenable-proof-slack-vs-structural-walls-vs-open-frontiers)
4. [Seven Core Breakthrough Families (Phases I–XXI)](#seven-core-breakthrough-families-phases-ixxi)
   - [1. Unconditional $`507\times`$ Dual-Norm Compression, `Prop 7.4` Bloat / Anisotropic Wall 2, & `Part 5` Crossover](#1-unconditional-507times-dual-norm-compression-prop-74-bloat--anisotropic-wall-2--part-5-crossover)
   - [2. Arakelov–André & Bost Tensor-Height Theory and the Phase XV–XXI Global $`(J_4, F_{12}, T_{30})`$ Klein Ring, Kempf–Ness, Galois $`H^1`$, & Nullcone Closure](#2-arakelovandré--bost-tensor-height-theory-and-the-phase-xvxxi-global-j_4-f_12-t_30-klein-ring-kempfness-galois-h1--nullcone-closure)
   - [3. Part 3 Bootstrap / Weyl Formal Slack Removal, `Theorem A` Cascade, & Weyl Lift Wall 1](#3-part-3-bootstrap--weyl-formal-slack-removal-theorem-a-cascade--weyl-lift-wall-1)
   - [4. Constructive `[LRR26]` Crossovers, Hybrid Double-Contour $`130 \to 5.50`$ (`+1.17%` of $`2e`$), `KEM/Laws`, & `ML-DSA-87` List & Galois Walls](#4-constructive-lrr26-crossovers-hybrid-double-contour-130-to-550-117-of-2e-kemlaws--ml-dsa-87-list--galois-walls)
   - [5. Problem 23.2 Classical Query Lower Bounds & Deployed NIST PQC Security Status](#5-problem-232-classical-query-lower-bounds--deployed-nist-pqc-security-status)
   - [6. Forensic Audits of Papers 2–3 & Arbitrary-$`k`$ Static Advice Barriers](#6-forensic-audits-of-papers-23--arbitrary-k-static-advice-barriers)
   - [7. Phases XX–XXI Practical & Galois Suite: `BOB-Estimate` v2 (FHE/Hawk), `BOB-StructBreak` (`dim 233–2,048`), & Galois $`H^1`$](#7-phases-xxxxi-practical--galois-suite-bob-estimate-v2-fhehawk-bob-structbreak-dim-2332048--galois-h1)
5. [Chronological 21-Phase Research Arc (Phases I–XXI)](#chronological-21-phase-research-arc-phases-ixxi)
6. [Complete Repository Structure](#complete-repository-structure)
7. [Quick Reproduction & Verification Guide](#quick-reproduction--verification-guide)
8. [Complete Registry of All 38 Standalone Lean `v4.34.1` Certificates](#complete-registry-of-all-38-standalone-lean-v4341-certificates)
9. [Manuscript, arXiv Packaging, & Citation](#manuscript-arxiv-packaging--citation)
10. [Nishkaam Dedication & Surrender of Fruits](#nishkaam-dedication--surrender-of-fruits)

---

## Overview & Epistemic Standard

Anthropic's November 2026 release of four foundational lattice manuscripts together with the Lean 4 formalization `formal-math/lattices/` proved quasi-polynomial quantum reductions and class-state towers linking `GapSVP`, `SIVP`, `LWE`, Arakelov filtrations, and discrete Gaussian smoothing. However, the formal proofs shipped with famously galactic constants (`2^{841}` copies in Part 1, `2^{546}` copies in Part 5, $`C_M = 27{,}700{,}000`$, $`C_{\mathrm{LRR}} = 130`$ in `[LRR26]`/`RS24`, $`c_{\mathrm{All}} > 2^{28\mathrm{M}}`$, Weyl sampler exponents exceeding $`n^{52 k^2}`$), leaving an essential scientific question open:

> **Which of these astronomical exponents and constants are mere proof-artifact slack, and which sit directly on intrinsic convex-geometric or complexity-theoretic walls?**

`BOB-Lattice-Audit` answers that question systematically across **21 progressive research phases** (`Phase I` through `Phase XXI`), spanning a 108-probe single-laptop verification suite (`108/108 PASS` in `108.944 s`), constructive Galois-descent closure without external `[RS90]` reliance (`|G| = 250, 500, 750` in `SU(5)` and explicit twisted real forms), the first Lean-4-certifying 2026 PQC & production FHE estimator (**`BOB-Estimate` v2**, `29` profiles including `OpenFHE`, `Microsoft SEAL`, `Lattigo`, `TFHE-rs`, and `Hawk-512/1024`) calibrated end-to-end by a reproducible classical validation harness (**`BOB-StructBreak`**, implementing known structural reductions up to `dim = 2,048` overstretched NTRU-FHE in `51.359 s` plus official TU Darmstadt challenges), and **38 Mathlib-free Lean `v4.34.1` formal certificates**—all while leaving `formal-math/` untouched.

Every claim in this repository obeys a strict four-tier epistemic boundary (**Nindaka audit discipline**):

| Epistemic Tier | Criterion | Examples in This Repository |
|---|---|---|
| **Unconditional Theorem** | Proved algebraically/analytically with zero extra hypotheses and machine-checked in Lean `v4.34.1` | Rank-$`\le 4`$ exact André/Bost; all-dim rank-1 André/Bost; Bost $`2\times 5`$ & $`3\times 4`$ zero-error Specht closure; universal $`(J_4, F_{12}, T_{30}^2) \in \mathbb{Z}^3`$ across $`\mathrm{Spec}\,\mathbb{Z}`$; elementary Cartan–Casimir $`\lvert J_4\rvert \le \frac{585}{16}\lVert\omega\rVert^4`$; global $`\{J_4=0, F_{12}\neq 0\} \implies F_{12} \le -3`$; **$`13/26`$ strict $`2`$-block & $`26/26`$ weak $`\ge 0`$ Nullcone strata**; **all $`6`$ $`S_5`$-orbits ($`252/252`$ coordinate $`5`$-planes) closed unconditionally over $`\mathbb{Z}[r_i,u_{ij}]`$**; $`\mathrm{codim}=0`$ rigidity on $`\mathrm{Gr}(k,10)`$ ($`k\in\{3,4\}`$); $`507.3\times`$ dual-norm compression; `[LRR26]` $`C_{\mathrm{LRR}} = 5.50`$ |
| **GIT / Slice Theorem** | Proved identically on the 5D Luna slice or via classical Real Kempf–Ness (`[KN79,RS90]`) + Fisher (`[Fis08]`) | Sharp 5D Luna $`\mathbb{Z}[t]`$ SOS bounds $`\lvert J_4\rvert \le \lVert\omega\rVert^4`$, $`\lvert F_{12}\rvert \le (5/27)^5\lVert\omega\rVert^{12}`$; **global zero-error closure of the entire GIT-semistable locus $`(J_4,F_{12})\neq (0,0)`$** via $`G_V(W(c,s))=2(c^2+s^2)I_5`$, surjective real $`j(s)`$, Kempf–Ness + Fisher |
| **Irreducible Structural Wall** | Proven impossibility / lower bound blocking further improvement without new physics/primitives | **`PartThree` Weyl Wall 1** ($`1.223\times 10^{13}`$ vs $`252`$); **`Shape.lean` + `Width.lean` general anisotropic Wall 2** ($`\mathrm{Tr}(A)\mathrm{Tr}(A^{-1}) \ge m^2`$ for all $`H\in\mathrm{PD}_m(\mathbb{R})`$, equality iff $`H\propto G`$); **Galois Wall 3 + `ML-DSA-87` `VJ.lean` $`J \ge 97`$** ($`\lvert\mathrm{Gal}\rvert=2^8`$ vs $`2^{149.51}/2^{9604}/2^{1.3878\times 10^9}`$); Parseval–Poisson $`C_{\mathrm{LRR}} \ge 2e`$; `Potential.lean:47` `0%` slack + $`\beta = O(1/n)`$; Problem 23.2 classical query lower bound |
| **Explicitly Open / Empirical Frontier** | Numerically stress-tested with zero counterexamples, or open boundary strata | General **non-coordinate** $`5`$-planes strictly inside the $`13`$ zero-margin multi-block Nullcone boundary strata (`{6,8,10,12,14,17..20,22..25}`) without $`2`$-block averaging; continuous $`P_W \not\equiv 0`$ at $`\delta=5, k \in \{3,4\}`$; standalone Lean formalization of classical Kempf–Ness / Fisher off-slice exhaustion |

---

## Executive Breakthrough Summary Across All Four Papers

| Target Domain | Baseline in Anthropic `formal-math/` | Sharpened Result in `BOB-Lattice-Audit` | Primary Certificates & Scripts |
|---|---:|---:|---|
| Dual squared-norm ceiling $`R`$ at $`m = 1024`$ | $`145\,m^2`$ (Prop 7.4) / $`349.58\,m^2`$ (`Classical.lean`) | **$`0.2858\,m^2`$** (**`507.3x`** vs Prop 7.4, **`1,223x`** vs Klein; **zero BKZ**), sealed by general anisotropic Wall 2 | [`Bead110`](lean/Bead110_Prop38_TightKappa.lean), [`Bead112`](lean/Bead112_Prop74_TightR.lean), [`Bead131`](lean/Bead131_Cyclic_Prop74_TraceWall_And_C7Cascade.lean), [`Bead133`](lean/Bead133_Bost2x5_MinDisc3_And_Prop74Breakdown.lean), [`Bead141`](lean/Bead141_Walls_AnisotropicTrace_Cyclotomic_And_NullconeMultiBlock.lean) |
| Part 5 quantum vs. classical ZLIP crossover ($`2^{0.146 m}`$) | $`m = 4{,}700`$ | **$`m = 2{,}942`$** ($`\kappa\colon 31 \to 22`$; QRAM $`5{,}900 \to 3{,}549`$) | [`Bead112`](lean/Bead112_Prop74_TightR.lean), [`Bead141`](lean/Bead141_Walls_AnisotropicTrace_Cyclotomic_And_NullconeMultiBlock.lean), [`phase2_deep_probes.py`](phase2_deep_probes.py) |
| André Arakelov conjecture $`\mu_{\max}(\bigwedge^c U) \le p_U(c)`$ at $`\delta \le 4`$ | $`+\frac{1}{2}\ln 12`$ (Gaudron–Rémond) | **`0` additive error** (unconditional, no semistability) | [`Bead111`](lean/Bead111_AndreRank4.lean), [`Bead115`](lean/Bead115_AndreAllDimK1.lean) |
| Bost tensor height excess: $`2\times 5`$ ($`k=5`$) & $`3\times 4`$ | `0.05199` & `0.10299` gaps | **`0` additive error** across all $`(U_2,U_5)`$ and $`(U_3,U_4)`$ via Specht lattices | [`Bead127`](lean/Bead127_Bost2x5_SingularPencil_DoubleAbel.lean), [`Bead135`](lean/Bead135_SpechtLattice_Arakelov_Bost2x5_And_Andre.lean), [`Bead137`](lean/Bead137_Specht3Row_Bost3x4_And_MLDSA87Wall.lean) |
| André $`\delta=5, k=5`$ invariant ring $`(J_4, F_{12}, T_{30})`$, Kempf–Ness, & Nullcone | Empirical / finite checks only; `8000` denom | **`8000 -> 80`**, **global $`T_{30} \in \mathbb{Z}[\omega_W]`$**, minimal $`B_W Q_6(B_W^2)=0`$, Dual-Quintic $`-\frac{J_4}{30{,}720}`$, $`\lvert J_4\rvert \le \frac{585}{16}\lVert\omega\rVert^4`$, **Real Kempf–Ness + Fisher closing $`(J_4,F_{12})\neq (0,0)`$ (`0` error)**, **`13/26` strict / `26/26` weak Nullcone & all `252/252` coordinate $`5`$-planes closed** | [`Bead136`](lean/Bead136_Delta5_K5_Split126_Q5_And_J4.lean), [`Bead138`](lean/Bead138_Delta5_K5_J4_GrassmannSharp.lean), [`Bead139`](lean/Bead139_Delta5_K5_UniversalIntegrality_And_KleinSyzygy.lean), [`Bead140`](lean/Bead140_GlobalT30_Q6_KempfNess_AndreK5.lean), [`Bead141`](lean/Bead141_Walls_AnisotropicTrace_Cyclotomic_And_NullconeMultiBlock.lean) |
| Part 3 Boot / Weyl `CM` & downstream `unitsA^{33}` | $`C_M = 27{,}700{,}000`$ | $`C_M = 1{,}408`$ (**`19,673.3x`**), `unitsA` exponent drop **`3.847e8x`**; Weyl Wall 1 $`1.223\times 10^{13}`$ vs $`252`$ | [`Bead117`](lean/Bead117_Part3_WeylSlack.lean), [`Bead119`](lean/Bead119_Downstream_TheoremA.lean), [`Bead124`](lean/Bead124_P03_AdviceBarrier_And_P01Rank4.lean), [`Bead141`](lean/Bead141_Walls_AnisotropicTrace_Cyclotomic_And_NullconeMultiBlock.lean) |
| `[LRR26]` / `RS24` smoothing parameter constant $`C_{\mathrm{LRR}}`$ | $`130`$ | **`5.50`** (**`23.64x`** drop, within **`+1.167%`** of exact $`2e \approx 5.4366`$ floor) | [`Bead123`](lean/Bead123_RS24_LRR26_130Collapse.lean), [`Bead128`](lean/Bead128_MehlerHermite_LRR26_Sub10Collapse.lean), [`Bead130`](lean/Bead130_DoubleContour_Sub7_2eLowerBound.lean), [`Bead132`](lean/Bead132_DoubleContour_C6_And_575_All9NIST.lean), [`Bead134`](lean/Bead134_Hybrid550_And_KEMLaws_PotentialWall.lean) |
| Paper 2 `cAll`, `cPair`, & Paper 3 `cB` inflations | `cAll > 2^{28M}`, `cB = 2.25e27` | `cPair` `4x` drop, `FineJ` `5.44x`, `cB -> 1.76e12` (**`1.28e15x`** strip) | [`Bead125`](lean/Bead125_P02_TheoremAB_Remark311_Slack.lean), [`Bead126`](lean/Bead126_P03_Blaschke_P04_Wallis32.lean), [`Bead129`](lean/Bead129_FreudFloor2e_AdviceKCopy_RankinDelta78.lean) |
| NIST PQC deployed parameters (`ML-KEM`, `ML-DSA`, `Falcon`) | Mostly unquantified below $`n=558.9`$ | All **9/9** `KEM/Family` clear $`n=256`$ (`a_0 <= 7`), `ML-DSA-87` clears `OneSmall`, yet **`VJ.lean` $`J \ge 97`$ (`2^{9604}`) + Galois Wall 3 (`2^8`) keep PQC unbroken** | [`Bead121`](lean/Bead121_KEM_LRR26_Bridge.lean), [`Bead132`](lean/Bead132_DoubleContour_C6_And_575_All9NIST.lean), [`Bead134`](lean/Bead134_Hybrid550_And_KEMLaws_PotentialWall.lean), [`Bead137`](lean/Bead137_Specht3Row_Bost3x4_And_MLDSA87Wall.lean), [`Bead141`](lean/Bead141_Walls_AnisotropicTrace_Cyclotomic_And_NullconeMultiBlock.lean) |
| Practical PQC/FHE Estimator, Galois $`H^1`$ Real Forms, & Calibration (`Phases XX–XXI`) | External `[RS90]` reliance & asymptotic bounds only | Constructive $`\mu_{\mathbb{R}}=0\Rightarrow\mu_{\mathbb{C}}=0`$, **exact $`G \subset \mathrm{SU}(5)`$ ($`250/500/750`$) & $`|H^1|=2`$ real forms (`5` vs `1` $`\mathbb{P}^1(\mathbb{R})`$ lines)**; **`BOB-Estimate` v2** (`29` PQC, `OpenFHE`/`SEAL`/`Lattigo`/`TFHE-rs` FHE, & `Hawk` profiles + Lean 4 export at $`d_{\mathrm{lat}}\ge 2{,}942`$); calibrated via **`BOB-StructBreak`** ($`b_n=64`$ `[ABD16]` NTRU-FHE **`dim = 2,048`** in **`51.359 s`**, Orth `256` in `68.02 s`, $`\omega`$-Kannan `233` in `16.82 s`, & TU `LWE_40_005` `2.59 s` vs `LWE_45_010` `BKZ-48` stall) | [`Bead142`](lean/Bead142_PracticalEstimator_SubfieldNTRU_And_UnifiedSolver.lean), [`Bead143`](lean/Bead143_GlobalGaloisRealForms_And_ProductionFHE.lean), [`bob_pqc_auditor.py`](bob_pqc_auditor.py), [`bob_struct_break.py`](bob_struct_break.py), [`phase21_galois_and_fhe.py`](phase21_galois_and_fhe.py) |

---

## Taxonomic Audit Matrix: Tightenable Proof Slack vs. Structural Walls vs. Open Frontiers

| Domain | Proven Improvements & Tightened Bounds (No Additional Assumptions) | Genuine Structural Walls | Explicitly Open / Empirical Frontiers |
|---|---|---|---|
| **Paper 1: Class States** (`Shape.lean`, `Width.lean`, `Classical.lean`) | Prop 3.8 linear cutoff $`B_{\mathrm{SG}} \le \frac{2}{3} d R`$ (`0.335x` decoupled); removes $`16\lambda^2, 512\lambda^2`$ bloat; $`R_{\mathrm{uncond}}(1024) = 0.2858\,m^2`$ (**`507.3x`** vs Prop 7.4, **`1,223x`** vs Klein); pulls Part 5 crossover $`4{,}700 \to 2{,}942`$ with zero BKZ | Minkowski level-4 mod-2 rigidity; $`H \cap \Gamma_1 = \{0\}`$ uniform $`2^{-r^2}`$ tail; **Wall 2 (`Shape.lean` + `Width.lean`): $`\mathrm{Tr}(A)\mathrm{Tr}(A^{-1}) \ge m^2`$ & $`m\lambda_{\min}(A)^{-1}\mathrm{Tr}(A) \ge m^2`$ for all $`H\in\mathrm{PD}_m(\mathbb{R})`$, equality iff $`H\propto G`$, locking $`R > m^2/(2\pi)`$**; forcing $`R=2m`$ classically via BKZ exceeds $`2^{0.146 m}`$ by $`m=2{,}300`$ | — |
| **Paper 1: Weyl, Boot, Arakelov, & Bost** | Exact $`0`$-error André for all $`\delta \le 4`$, all-dim $`k=1`$, $`\delta=5`$ $`k \in \{1,2,8,9,10\}`$ + all 15 HN + $`\beta`$-plane / $`P_W\equiv 0`$ $`k=4`$; **Bost $`2\times 5`$ & $`3\times 4`$ closed to `0` error** via Specht $`S^{(a,a)}_{\mathbb{Z}}, S^{(a,a,a)}_{\mathbb{Z}}`$; **universal $`(J_4, F_{12}, T_{30}) \in \mathbb{Z}^3`$** ($`T_{30}=\frac{1}{80}D_{\mathcal{H}}J_4`$, $`J_4^3-1728F_{12}=T_{30}^2 \ge 0`$ globally); global $`\{J_4=0,F_{12}\neq 0\} \implies F_{12}=-3w^2 \le -3`$, $`\det G_W \ge 5`$; minimal $`B_W Q_6(B_W^2)=0`$ & Dual-Quintic $`-\frac{J_4}{30{,}720}`$; elementary Cartan–Casimir $`\frac{585}{16}`$ ($`0.17995 < \frac{1}{2}\ln 2`$) + **Real Kempf–Ness & Fisher closing the entire GIT-semistable locus $`(J_4,F_{12})\neq (0,0)`$ at $`\delta=5,k=5`$ to `0` error**; **`13/26` strict $`2`$-block & $`26/26`$ weak Nullcone + all $`252/252`$ coordinate $`5`$-planes (`6/6` $`S_5`$-orbits) closed (`0` error)**; $`\mathrm{codim}=0`$ rigidity on $`\mathrm{Gr}(k,10)`$ ($`k\in\{3,4\}`$); $`\delta=5..8`$ Rankin records | **Wall 1 (`PartThree.lean` Theorem 25.1):** Weyl lift $`L_\nu(U)`$ forces $`1.223\times 10^{13}`$ ($`4.7056\times 10^{21}`$ published) vs $`252`$; semistability-free Bost $`2\times 5`$ continuous floor $`\frac{2}{5\sqrt{3}} \approx 0.23094`$ ($`\lvert\Delta\rvert \ge 3`$); Schur–Brauer quotient-metric barrier ($`Q=6`$ & $`(\bigwedge^2\mathbb{Z}^5)^{\otimes 5}`$); `Potential.lean:47` `0%` slack + $`\beta=O(1/n)`$ locking $`C_{\mathrm{LRR}} \ge 2e \approx 5.4366`$ | General non-coordinate $`5`$-planes inside the $`13`$ zero-margin boundary Nullcone strata (`{6,8,10,12,14,17..20,22..25}`) without $`2`$-block averaging (equiv. full non-split Bost $`2\times 5`$); nonsingular $`P_W \not\equiv 0`$ at $`\delta=5, k \in \{3,4\}`$ on continuous lattices; synthetic Lean formalization of Kempf–Ness / Fisher off-slice exhaustion |
| **NIST PQC (`ML-KEM`, `ML-DSA`, `Falcon`, `NTRU Prime`)** | Reverse Minkowski empirical $`t_0 \le 1.24`$ vs `Thm. 9.1` `54.7`; under $`C_{\mathrm{LRR}}=5.50`$, all **9/9** `KEM/Family` reach $`a_0 \in \{1..7\}`$; `KEM/Laws` `ML-DSA-87` clears `OneSmall` at $`n=256`$; `Lattice+Data+Decode` cuts `ML-DSA-87` `FirstTerm` $`525.74 \to 0.00207`$ (`sum = 0.2609 < 1`) | `ML-KEM` / `ML-DSA-44/65` `Laws.lean` ($`a_{\min} \in [11, 16]`$); **Wall 3 (`ML-DSA-87`): `SmallRate` $`\gamma_0 \le 1.0731`$ forces `VJ.lean` $`J \ge 97`$ (`2^{149.51}` list / `2^{9604}` Phase XV / $`k_*=193`$, `samplingRank` $`> 2^{1.3878\times 10^9}`$), untouched by $`\lvert\mathrm{Gal}(\mathbb{Q}(\zeta_{512})/\mathbb{Q})\rvert=2^8`$**; `Prop 12.7` / `Thm. D` explosion; `Falcon-1024` `5.5%` in `Cor 13.8`; primes $`p \in \{7,11,13\}`$ break 2-power tower | — |
| **Papers 2, 3, & 4 (`QL/P02`, `QL/P03`, `QL/P04`)** | `P2`: `cPair` $`2^{18}\to 2^{16}`$, `Cor 9.1` $`a \to C+2c+6`$, `Rem 3.11` `23.64x`; `P3`: `FineJ` $`70^2 \to 30^2`$, `Thm 5.1` $`\to \sqrt{32\ln(r+1)}`$, `cB` $`2.25\times 10^{27} \to 1.76\times 10^{12}`$; `P4`: `Par.lead` $`200\to 8`$, `Side` $`31 \to 3.47/2.37`$, `Ok.pow_le_n` $`2^{35}\to 2^{12}`$, `[LRR26]` crossovers (`n=128` at $`k=4`$, `n=8,500` opt-$`k^*`$) | `P2` modulus $`q \ge 2^{n/2}/\alpha`$ Lovász barrier; `P4` `Ok.pow_le_n` $`2(k+15) \le 2^{\lfloor k/2 \rfloor}`$ radical wall at $`2^{12}`$; all-$`k`$ static advice non-amplification $`1-(1-p)^k \le kp`$ vs. Grover; Problem 23.2 classical query volume lower bound $`\le (2\alpha)^n`$ | — |

---

## Seven Core Breakthrough Families (Phases I–XXI)

### 1. Unconditional $`507\times`$ Dual-Norm Compression, `Prop 7.4` Bloat / Anisotropic Wall 2, & `Part 5` Crossover
*Lean certificates: [`Bead105`](lean/Bead105_Minkowski4.lean), [`Bead106`](lean/Bead106_Parallelogram.lean), [`Bead110`](lean/Bead110_Prop38_TightKappa.lean), [`Bead112`](lean/Bead112_Prop74_TightR.lean), [`Bead131`](lean/Bead131_Cyclic_Prop74_TraceWall_And_C7Cascade.lean), [`Bead133`](lean/Bead133_Bost2x5_MinDisc3_And_Prop74Breakdown.lean), [`Bead141`](lean/Bead141_Walls_AnisotropicTrace_Cyclotomic_And_NullconeMultiBlock.lean) · Scripts: [`phase2_deep_probes.py`](phase2_deep_probes.py), [`phase3_breakthroughs.py`](phase3_breakthroughs.py), [`phase12_frontiers.py`](phase12_frontiers.py), [`phase13_frontiers.py`](phase13_frontiers.py), [`phase19_walls_and_multi_nullcone.py`](phase19_walls_and_multi_nullcone.py)*

- Derives a direct Subgaussian–Poisson linear Chernoff cutoff $`B_{\mathrm{SG}} = R \sqrt{a^2(d + \ln 2)/\pi} < \frac{2}{3} d R`$ for all $`d \ge 9`$, eliminates internal $`16\lambda^2`$ and $`512\lambda^2`$ slack, and replaces the $`m=1`$-anchored relaxation in Paper 1 Propositions 7.4–7.5 via exact $`m`$-dependent $`c = 2.1`$ contraction: $`R_{\mathrm{uncond}}(m) = 2.1\,\ell_{7.4}(m)^2 + \frac{1}{2}`$.
- At $`m = 1024`$, cuts the dual squared-norm ceiling **with zero extra assumptions and zero BKZ preprocessing** from $`145\,m^2`$ to **`0.2858 m^2`** (**`507.3x`** below Prop 7.4 and **`1,223x`** below Klein's `Classical.lean:125-128` bound $`349.58\,m^2`$).
- `Bead133` decomposes Paper 1 `Shape.lean:62-75`'s $`m=1024`$ bloat factor by factor ($`0.406\,m^2`$ Cond. (7.1) floor $`\to 26.248\,m`$ at $`20.60\times \to 36\,m^2`$ at $`88.62\times \to 145\,m^2`$ at $`356.92\times`$), `Bead131` proves the isotropic $`A = s^{-2} I_m`$ wall $`2ms^2 \ge m^2/\pi`$, and **Phase XIX (`Bead141`, Wall 2)** proves from Lagrange's identity (`lagrange_cauchy_schwarz_list`) that for **any** anisotropic Gaussian covariance $`H \in \mathrm{PD}_m(\mathbb{R})`$ inside `Width G H s x` ($`A = G^{1/2} H^{-1} G^{1/2}`$), $`\mathrm{Tr}(A)\mathrm{Tr}(A^{-1}) \ge m^2`$ and $`m\lambda_{\min}(A)^{-1}\mathrm{Tr}(A) \ge m^2`$ (strict equality iff $`H \propto G`$), locking $`R > m^2/(2\pi)`$ ($`10{,}430.38`$ at $`m=256`$, `iso_x1` $`= 12{,}355.71`$, $`R_{\mathrm{uncond}}(256)=24{,}675.4`$, `PartFive` $`\log_2(\mathrm{prep}) = 252.45`$ vs. classical $`0.146m = 37.38`$, confirmed across `200` random SPD trials: min penalty `1.5359x` at $`m=16`$ and `2.3504x` at $`m=64`$, max `9.0732x`).
- Lowers $`m=1024`$ copy-count exponents unconditionally from $`841.12 \to 541.08`$ bits (`Part 1`, $`\kappa\colon 43 \to 28`$) and $`545.89 \to 354.98`$ bits (`Part 5`, $`\kappa\colon 31 \to 22`$), pulling `Part 5`'s quantum crossover against the classical $`2^{0.146 m}`$ ZLIP solver from $`m = 4{,}700 \to 2{,}942`$ (and QRAM $`2^{0.1235 m}`$ from $`m = 5{,}900 \to 3{,}549`$).
- A Chen (2013) / BDGL16 hybrid BKZ Pareto audit (`P2-E`, `P3-B`) proves that forcing $`R = 2m`$ classically already consumes $`\beta = 923`$ ($`2^{269.52}`$) at $`m=1{,}900`$ and strictly exceeds $`2^{0.146 m}`$ by $`m = 2{,}300`$ ($`336.38 > 335.80`$). Once capped at $`R_{\mathrm{uncond}}(m)`$, **zero-BKZ preprocessing strictly outperforms conservative size-reduced hybrid BKZ** ($`2{,}942`$ vs. $`3{,}400`$).

### 2. Arakelov–André & Bost Tensor-Height Theory and the Phase XV–XXI Global $`(J_4, F_{12}, T_{30})`$ Klein Ring, Kempf–Ness, Galois $`H^1`$, & Nullcone Closure
*Lean certificates: [`Bead111`](lean/Bead111_AndreRank4.lean), [`Bead115`](lean/Bead115_AndreAllDimK1.lean), [`Bead116`](lean/Bead116_Delta5_Plucker.lean), [`Bead118`](lean/Bead118_Delta5_All15HN_Frames.lean), [`Bead120`](lean/Bead120_Delta5_K4_Dichotomy.lean), [`Bead122`](lean/Bead122_Rankin_Universal_AndreBost.lean), [`Bead127`](lean/Bead127_Bost2x5_SingularPencil_DoubleAbel.lean), [`Bead129`](lean/Bead129_FreudFloor2e_AdviceKCopy_RankinDelta78.lean), [`Bead130`](lean/Bead130_DoubleContour_Sub7_2eLowerBound.lean), [`Bead133`](lean/Bead133_Bost2x5_MinDisc3_And_Prop74Breakdown.lean), [`Bead135`](lean/Bead135_SpechtLattice_Arakelov_Bost2x5_And_Andre.lean), [`Bead136`](lean/Bead136_Delta5_K5_Split126_Q5_And_J4.lean), [`Bead137`](lean/Bead137_Specht3Row_Bost3x4_And_MLDSA87Wall.lean), [`Bead138`](lean/Bead138_Delta5_K5_J4_GrassmannSharp.lean), [`Bead139`](lean/Bead139_Delta5_K5_UniversalIntegrality_And_KleinSyzygy.lean), [`Bead140`](lean/Bead140_GlobalT30_Q6_KempfNess_AndreK5.lean), [`Bead141`](lean/Bead141_Walls_AnisotropicTrace_Cyclotomic_And_NullconeMultiBlock.lean), [`Bead143`](lean/Bead143_GlobalGaloisRealForms_And_ProductionFHE.lean)*

- **Exact Rank-$`\le 4`$ André & Bost (`Bead111`):** Proves unconditionally (without semistability) that $`\mu_{\max}(\bigwedge^c U) \le p_U(c)`$ holds with **zero additive error**—eliminating Gaudron–Rémond's $`\frac{1}{2}\ln 12`$ bound—for all Euclidean lattices of rank $`\delta \le 4`$, via the split signature-$`(3,3)`$ Hodge involution on $`\bigwedge^2\mathbb{R}^4`$, $`\det(A+B) \ge \lvert \det(A-B) \rvert`$, Klein incidence geometry, and exact exterior duality, alongside Bost $`2\times 2`$.
- **All-Dimension Rank-1 (`Bead115`):** Schur skew-normal-form Pfaffian and SVD rank induction prove $`\mu(\mathbb{Z} w) \le p_U(2) - \frac{1}{2}\ln r`$ unconditionally for every rank-$`2r`$ bivector $`w \in \bigwedge^2 U_\delta`$ and $`\mu(\mathbb{Z} M) \le \mu_{\max}(U_m) + \mu_{\max}(U'_n) - \frac{1}{2}\ln r`$ for arbitrary-rank Bost rank-1 tensors.
- **$`\delta = 5`$ Structure, All 15 HN Filtrations, & $`k = 4`$ Dichotomy (`Bead116`, `Bead118`, `Bead120`):** Hyperplane Hodge projection, Plücker classification, and `[BC13]` resolve $`k \in \{1, 2, 8, 9, 10\}`$ unconditionally, **all 15 non-semistable rank-5 Harder–Narasimhan shapes**, and Bost $`2 \times 3`$ across all ranks $`1..6`$. Vedic Frame Conservation lifts single-hyperplane obstructions ($`0.3849 \to 5.2062`$, $`0.2500 \to 5.7112`$). For $`k = 4`$, $`\mathrm{Sym}^3(U_5)\otimes\det U_5`$ satisfies $`6\lVert P_W \rVert_{\mathrm{Bomb}}^2 \in \mathbb{Z}_{\ge 0}`$ with exact floor $`W_{\min} = \mathrm{span}(e_{12}, e_{13}, e_{24}, e_{35})`$ ($`6\lVert P_{W_{\min}}\rVert^2 = 1`$, $`6^5 < 12^4`$, beating GR by $`>5\times`$), while incidence geometry + Galois descent close $`P_W \equiv 0`$ ($`k=4`$) unconditionally to zero error.
- **Unconditional Zero-Error Bost $`2 \times 5`$ ($`k=5`$) & Bost $`3 \times 4`$ Closure (`Bead127`, `Bead130`, `Bead133`, `Bead135`, `Bead137`):**
  - Kronecker canonical pencils, arbitrary-length Double-Abel summation, and Cauchy plethysm $`6 \oplus 96 \oplus 150 = 252`$ resolve $`P_W \equiv 0`$ and unstable loci (`phase10_bost2x5_git.py`).
  - Stickelberger mod 4 + $`\mathbb{P}^1(\mathbb{F}_2)`$ + Minkowski bounds establish $`\min_{\Delta\neq 0}\lvert\Delta(P_W)\rvert = 3`$ (`W_3`, `P_3`), raising the semistability-free continuous $`(U_2,U_5)`$ floor to $`\frac{2}{5\sqrt{3}} \approx 0.23094`$ (`Bead133`).
  - **Phase XIV (`Bead135`):** Unconditionally closes the remaining `0.05199` nonsingular Bost $`2\times 5`$ gap to **zero additive error** via 2-row Specht lattices $`S^{(a,a)}_{\mathbb{Z}} \subset (\mathbb{Z}^2)^{\otimes 2a}`$ (`DFGG97`, `arXiv:2611.28474`: $`O(a^{-1/2}) \to 0`$, clearing `0.05199` at $`a=260`$ exact `0.051525` and $`a=1152, K=19`$ elementary `1146/23040 = 0.04974`), while separating the dimension-free Bost corollary $`\frac{1}{2}\ln 2 \approx 0.34657 < 0.43213`$ from the Schur–Brauer quotient-metric obstruction on Brauer $`Q=6`$ and $`(\bigwedge^2\mathbb{Z}^5)^{\otimes 5}`$.
  - **Phase XV (`Bead137`):** Reflected polynomial ring normalizer (`bExpr_eq_of_norm`) certifies all-$`a \ge 1, 1 \le k \le a+1`$ positivity of 3-row Specht matrices (`JM79`) + $`c_k \le 8k`$, unconditionally closing **Bost $`3 \times 4`$ (`0.102991`) to zero additive error** ($`a_0=552`$ conservative `0.102956`, $`a_0=48`$ per-copy `0.102778`, $`a=2400, K=30`$ elementary `61/620 = 0.098387`).
- **Continuous Rankin–Hermite–Blichfeldt Records (`Bead122`, `Bead129`):** $`\varepsilon_5 \le 0.15335`$ ($`>8.10\times`$ vs GR), $`\varepsilon_6 \le 0.29706`$ (`29/31` HN exact), $`\varepsilon_7 \le 0.43213`$ ($`\gamma_{10} < 2.374, \gamma_8 = 2`$), $`\varepsilon_8 \le 0.53168`$.
- **Phases XV–XIX Breakthrough: Global $`(J_4, F_{12}, T_{30})`$ Klein Ring, Dual-Quintic Pairing, Kempf–Ness Zero-Error Closure of $`(J_4,F_{12})\neq(0,0)`$, & Multi-Block Nullcone / $`252`$-Orbit Closure on $`\mathrm{Gr}(5, \bigwedge^2\mathbb{R}^5)`$ (`Bead136`, `Bead138`–`Bead141`, [`phase16_j4_grassmann.py`](phase16_j4_grassmann.py), [`phase17_j4_klein_universal.py`](phase17_j4_klein_universal.py), [`phase18_j4_t30_kempf_universal.py`](phase18_j4_t30_kempf_universal.py), [`phase19_walls_and_multi_nullcone.py`](phase19_walls_and_multi_nullcone.py)):**
  - **Phase XV (`Bead136`):** Splits $`\bigwedge^5(\bigwedge^2\mathbb{Q}^5) = 126 \oplus 126`$ ($`D_5 = 10`$), falsifies $`Q_5`$ and $`M_{pq}`$ identically via Plücker degree $`\le 4`$, and constructs the degree-4 $`\mathrm{SL}_5`$ invariant $`J_4(\omega)`$ ($`\lvert J_4\rvert \le \frac{275}{4}\lVert\omega\rVert^4`$ everywhere, unit at 12 Hamiltonian $`C_5`$ cycles).
  - **Phase XVI (`Bead138`):** Proves $`T_{\mathrm{orig}} = 10 K`$, $`K = K^T`$, odd traces $`= 0`$, and $`\det(xI-A) = x\,Q_6(x^2)^2`$, collapsing the integer $`J_4`$ denominator $`100\times`$ ($`8000 \to 80`$); proves exact normal negative definiteness of the $`25\times 25`$ tangent Hessian at $`W_{C_5}`$ ($`\mathrm{Tr}=-100`$, $`\lVert H\rVert_F^2 = 720`$, spectrum $`(-8)^{\times 10}, (-4)^{\times 5}, 0^{\times 10}`$); proves $`\lvert J_4(\omega_{W(\mathbf{t})})\rvert = \lvert H_{\mathrm{icos}}(\prod t_k)\rvert \le \lVert\omega_{W(\mathbf{t})}\rVert^4`$ across all of the 5D $`\mu\equiv 0`$ Kempf–Ness Klein Luna slice $`\mathcal{U}`$ via reflected SOS + 5-variable AM–GM; verifies `520`-start Grassmannian optimization (`260/260 -> +1.0`, `260/260 -> -0.655098040283`) and `2,357` integral/$`\mathbb{Z}[i]`$ checks (`0` fractional exceptions).
  - **Phase XVII (`Bead139`, 2,146 lines, `7.98 s`):** Eliminates the integrality gap across **all** integral $`5`$-planes $`W \in \mathbb{Z}^{5\times 10}`$ and **all** covolume-1 lattices $`U_5 = g\mathbb{Z}^5`$:
    1. Kernel-checked first-principles Laplace determinants of three $`25\times 25`$ chart Jacobians give $`\det J_1 = -73{,}205 = -5\cdot 11^4`$, $`\det J_2 = -29{,}282 = -2\cdot 11^4`$, $`\det J_3 = -260{,}642 = -2\cdot 19^4`$ ($`\gcd = 1`$, $`(-29{,}282)\cdot 457 \equiv 1 \pmod{625}`$), proving Zariski dominance at every prime $`p`$ and an explicit unit over $`\mathbb{Z}/625\mathbb{Z}`$ for Formal IFT.
    2. Along $`W(u, 1, 1, 1, 1)`$, $`K_{W(u,1,1,1,1)} = K_0 + u K_1 + u^2 K_2`$ (`[60, 120, 60]` nonzero entries, `0` odd entries) + $`\mathbb{F}_2`$-dominance + Newton-trace identity `1280 J_4^3 - 256 p_3 = 768 (10 J_4^3 + c_3)` + Gauss's Content Lemma on $`\mathbb{Z}[W]`$ prove **$`80 \mid \mathrm{val}_{80}`$** and **$`76{,}250 \mid (10 J_4^3 + c_3)`$**, hence $`J_4(\omega_W), F_{12}(\omega_W), T_{30}(\omega_W)^2 \in \mathbb{Z}`$ **identically** (`50/50` dense integral planes pass; `20` Haar $`\mathrm{SL}_5(\mathbb{R})`$ trials match to `3.491e-14` / `7.327e-13`). Thus $`J_4(\omega_W)\neq 0`$ establishes André's $`k=5`$ margin $`0.211524 < \frac{1}{2}\ln 2`$ universally across all covolume-1 $`U_5`$ (strengthening to `0` error wherever $`\lvert J_4\rvert \le \lVert\omega\rVert^4`$).
    3. Proves Klein's complete icosahedral syzygy $`H_{20}^3 - 1728 F_{12} = T_{30}^2 \ge 0`$, $`R_4(t) = t^4 + 3t^3 - t^2 - 3t + 1 \mid H_{20}(t^5)`$, and the sharp 5D Luna bound $`\lvert F_{12}(\omega_{W(\mathbf{t})}) \rvert \le (5/27)^5 \lVert\omega_{W(\mathbf{t})}\rVert^{12}`$ ($`3125/14348907 \approx 0.000217786623`$), attained within `5.15e-19` at all 4 real $`j=0`$ roots `[-2.956295201, -1.209056927, 0.338261213, 0.827090915]`.
    4. Closes $`\{J_4 = 0, F_{12} \neq 0\}`$ under $`\lvert F_{12}\rvert \le (5/27)^5 \lVert\omega\rVert^{12}`$: integrality $`\lvert F_{12}\rvert \ge 1`$ alone forces $`\det G_W \ge (27/5)^{5/6} \approx 4.076882 > 4 \implies \det G_W \ge 5`$ without invoking $`T_{30}^2 \ge 0`$, and wherever $`T_{30}^2 \ge 0`$ holds (including across $`\mathcal{U}`$) this sharpens further to $`F_{12} \le -3`$ and $`\det G_W \ge (3\cdot(27/5)^5)^{1/6} \approx 4.896078 > 4 \implies \det G_W \ge 5`$.
  - **Phase XVIII (`Bead140`, 1,135 lines, `4.79 s`, [`phase18_j4_t30_kempf_universal.py`](phase18_j4_t30_kempf_universal.py)):** Resolves the global semistable locus $`(J_4,F_{12})\neq (0,0)`$, the spectral algebra of $`B_W`$, $`2`$-block parabolic Nullcone strata, and $`\mathrm{Gr}(k,10)`$ ($`k\in\{3,4\}`$) rigidity:
    1. **Global Integer Covariant $`T_{30}(\omega_W) \in \mathbb{Z}[\omega_W]`$ & Global $`\{J_4=0,F_{12}\neq 0\}`$ Closure:** Constructs Fisher's degree-11 covariant $`\mathcal{H}(W) = W M_{10}(\omega_W)`$ where $`(M_{10})_{(p,r),(q,s)} = K_{pqrs}-K_{rqps}-K_{psrq}+K_{rspq}`$ ($`K_W`$ trace-free, `4 | M_10` with `0/300` slice and `0/1000` random exceptions), showing $`T_{30}(\omega_W) := \frac{1}{80} D_{\mathcal{H}} J_4(\omega_W)`$ matches pure Plücker deformation $`\rho_{\wedge^5}(M_{10})\omega_W`$ (`d80_pure % 6400 == 0`, `T30(W_r0) = 22309793634475997`), lies in $`\mathbb{Z}[\omega_W]`$ (Lean prime-free Euclid–Bézout `rat_sq_int_implies_dvd`), and globally satisfies $`J_4^3 - 1728 F_{12} = T_{30}^2 \ge 0`$ on all of $`\mathrm{Gr}(5,10)`$ (`20/20` dense planes verified), forcing $`F_{12} = -3w^2 \le -3`$ and $`\det G_W \ge 5`$ everywhere on $`\{J_4=0,F_{12}\neq 0\}`$ (`Bead140`).
    2. **Minimal Degree-13 Polynomial $`Q_6`$, Exact $`5`$-Block Spectrum, & Dual-Quintic Pairing:** Proves $`B_W Q_6(J_4, F_{12}; B_W^2) = 0`$ globally ($`Q_6(B_W^2) \neq 0`$, `49`-dim commutant/anticommutant), factors $`\mathrm{disc}_\mu(Q_6) = 5^{25} F_{12}^4 (1728F_{12}-J_4^3)^2 (39651821 F_{12}^2 + 287072 F_{12} J_4^3 - 1024 J_4^6)^2`$ with a Lean-certified `20/24`-term Bézout discriminant radical (`q6_bezout_discriminant_universal`) and Nullcone collapse $`\mu^6`$, splits $`B_W(s)`$ into $`I_5 \oplus 25s\,\mathrm{Leg}(C_5)`$ ($`\mu=3125s^2`$) plus four $`5\times 5`$ blocks ($`\chi_{S_5^+}(x) = -\chi_{C_5^+}(-x)`$, $`T_{30}^2 \mid \mathrm{disc}(Q_5)`$), and verifies Fisher's Dual-Quintic Pairing $`\langle D_\Phi(W), D_\Phi(W^\perp)\rangle = -\frac{1}{30{,}720}J_4`$ and $`N = -\frac{J_4}{153{,}600}I_5`$ (max rel. err. `9.54e-13`, `4.94e-12`).
    3. **Cartan–Casimir $`\frac{585}{16}`$ Bound & Global Kempf–Ness + Fisher Semistable Closure:** Sharpens the elementary global bound to $`\lvert J_4\rvert \le \frac{585}{16}\lVert\omega\rVert^4 = 36.5625\lVert\omega\rVert^4`$ (`0.17995 < (1/2) ln 2`); proves symbolically $`G_V(W(c,s)) = 2(c^2+s^2)I_5`$ ($`\mu=0`$ critical locus), surjectivity of real $`j(s)\colon \mathbb{P}^1(\mathbb{R}) \twoheadrightarrow \mathbb{R}\cup\{\infty\}`$ ($`4`$ real roots of $`T_{30}(s)=0`$ at $`J_4/\lVert\omega\rVert^4 = \pm 0.65509804`$), global $`\mathbb{Z}[t]`$ SOS bounds (`cd6 = 521994384912`, `cd10 = 203520621867300`), and invokes Real Kempf–Ness `[KN79]`, Richardson–Slodowy `[RS90]`, and Fisher `[Fis08]` to prove $`\lvert J_4\rvert \le \lVert\omega\rVert^4`$ and $`\lvert F_{12}\rvert \le (5/27)^5\lVert\omega\rVert^{12}`$ globally—**closing André's $`k=5`$ inequality across the entire GIT-semistable locus $`(J_4, F_{12}) \neq (0,0)`$ with zero additive error** (`0` non-Luna / non-$`W_{C_5}`$ hits across `15` KN starts, `15` $`G_V=2I_5`$ solves, and `25` $`F_{12}=0`$ searches).
    4. **GIT Nullcone & $`\mathrm{Gr}(k,10)`$ Rigidity:** Enumerates all `26` maximal Nullcone strata (`19` nilpotency `2`, `7` nilpotency `3`, all $`B_W^{13}=0`$; `0` in $`\bigwedge^2 F_4`$, `1` in $`V_2\wedge U_5`$), **closes `6/6` maximal $`2`$-block parabolic strata cleanly to zero error**, and proves $`\mathrm{codim}=0`$ open orbits on $`\mathrm{Gr}(3,10)`$ (`21 <= 24`) and $`\mathrm{Gr}(4,10)`$ (`24 <= 24`).
  - **Phase XIX (`Bead141`, 882 lines, `18.27 s`, [`phase19_walls_and_multi_nullcone.py`](phase19_walls_and_multi_nullcone.py)):** Advances the Nullcone frontier from `6/26` to **`13/26` strict $`2`$-block collapse** (using Grassmann pigeonhole $`\dim(W\cap A) \ge r_j - \lvert S_j\setminus A\rvert`$ to absorb `{7,9,11,13,15,16,21}` into `{0,1,4,5}` with $`+5a > 0`$), proves **`26/26` weak parabolic semistability** ($`\mathrm{wt} \ge 0`$), establishes strict lex upper-triangularity of $`\bigwedge^2 R`$ (`w2_lower_triangular_nonzeros = 0`), and certifies **all $`6`$ $`S_5`$-orbits (`30+30+60+60+60+12 = 252` coordinate $`5`$-planes, `127` inside `[6..25]`) unconditionally zero-error** over $`\mathbb{Z}[r_i, u_{ij}]`$ via exact structural SOS identities (and in Stratum `6` non-coordinate $`W_{\mathrm{edge}}=[01,02,12,04,14]`$, $`\det G_{W_{\mathrm{edge}}} = \det(V_{01})^2\det(V_{0124})^4`$, skewed $`D_5^*`$ min $`\det = 82{,}516{,}693`$).

### 3. Part 3 Bootstrap / Weyl Formal Slack Removal, `Theorem A` Cascade, & Weyl Lift Wall 1
*Lean certificates: [`Bead117`](lean/Bead117_Part3_WeylSlack.lean), [`Bead119`](lean/Bead119_Downstream_TheoremA.lean), [`Bead124`](lean/Bead124_P03_AdviceBarrier_And_P01Rank4.lean), [`Bead141`](lean/Bead141_Walls_AnisotropicTrace_Cyclotomic_And_NullconeMultiBlock.lean)*

- Decoupling `B = 1,376` from `cQ` and eliminating `166` redundant $`2^5 \le \Delta`$ trades inside `formal-math/lattices/proof/QL/P01/` drops $`C_M = 27{,}700{,}000`$ to $`122{,}558`$ (`226.02x`), $`28{,}112`$ (`985.34x`), and **`1,408`** asymptotically (**`19,673.3x`**), cascading quadratically through `CD`, `CR`, `CA` to compress `dimExp(256, 4)` (`194.02B -> 9.89M`) and collapse the `unitsA^{33}` exponent by **`3.847e8x`** (`Bead119`).
- Decomposes `Square/Root.lean`'s `Cz = 6` (`Cz: 6 -> 5` drops `CM` to `21,047,545`); lowers `root_le` (`4096 -> 163.00 / 168`); lifts `Shape/Alpha.lean` ($`m^{1/4} \to m^{1/2}`$); exposes `144 * pi = 452.39x` scalar slack; compresses `Abstract.lean` `576 -> 256`; and universally separates $`2 D^4 (\lg n)^2 + 2 D^8 < D^8 (\lg n)^2`$ (`78.05x` at $`D=4, a=20`$; `412.84x` at $`D=10, a=30`$, `Bead124`).
- **Weyl Representation Wall 1 (`Bead141`, `PartThree.lean` Theorem 25.1):** Passing from a single $`5`$-plane block ($`m=1`$, $`\mathrm{Gr}(5,10)`$ with $`\binom{10}{5}=252`$) to the general Weyl representation $`L_\nu(U)`$ forces $`m \ge \delta^2/\eta`$, locking `unitsA_log2` at $`n=256, k=4`$ to $`1.223\times 10^{13}`$ asymptotically (**`4.854e10x`** above $`252`$; published literal `4.7056e21`).

### 4. Constructive `[LRR26]` Crossovers, Hybrid Double-Contour $`130 \to 5.50`$ (`+1.17%` of $`2e`$), `KEM/Laws`, & `ML-DSA-87` List & Galois Walls
*Lean certificates: [`Bead109`](lean/Bead109_LRR26_GapSVP.lean), [`Bead113`](lean/Bead113_P04_FullSharp.lean), [`Bead121`](lean/Bead121_KEM_LRR26_Bridge.lean), [`Bead123`](lean/Bead123_RS24_LRR26_130Collapse.lean), [`Bead126`](lean/Bead126_P03_Blaschke_P04_Wallis32.lean), [`Bead128`](lean/Bead128_MehlerHermite_LRR26_Sub10Collapse.lean), [`Bead129`](lean/Bead129_FreudFloor2e_AdviceKCopy_RankinDelta78.lean), [`Bead130`](lean/Bead130_DoubleContour_Sub7_2eLowerBound.lean), [`Bead131`](lean/Bead131_Cyclic_Prop74_TraceWall_And_C7Cascade.lean), [`Bead132`](lean/Bead132_DoubleContour_C6_And_575_All9NIST.lean), [`Bead134`](lean/Bead134_Hybrid550_And_KEMLaws_PotentialWall.lean), [`Bead137`](lean/Bead137_Specht3Row_Bost3x4_And_MLDSA87Wall.lean), [`Bead141`](lean/Bead141_Walls_AnisotropicTrace_Cyclotomic_And_NullconeMultiBlock.lean)*

- **`[LRR26]` Crossovers:** Substituting `[LRR26]` ($`\sqrt{\ln n}`$) for `[RSD24]` ($`\ln n`$) drops Paper 4 `Cor. 1.4(a)` $`k=4`$ crossover from $`2.41 \times 10^7 \to 93`$ (certified at $`n=128`$), and cuts `Cor. 1.4(b)` optimal-$`k^*(n)`$ crossover `46.9x` (`n = 399,000 -> 8,500`, with all-$`k`$ separation at $`n = 2^{16}`$).
- **Successive Collapse of $`C_{\mathrm{LRR}}`$: `130 -> 33 -> 32 -> 10 -> 9 -> 8 -> 7 -> 6 -> 5.75 -> 5.50`:**
  - Wallis induction (`Bead123`, `Bead126`) hits `33` / `32`; Mehler–Hermite + universal symmetric binomial bound $`\binom{n+d}{d}2^d \le (d+1)(n+1)^d`$ (`Bead128`) hits `10 / 9`; Double-Contour Cauchy Saddle hits `8` (`Bead130`), `7` (`Bead130`), critical uniform integer $`C' = 18 = \lceil 2\pi e \rceil`$ $`\implies`$ `6` & `5.75` (`Bead132`); and Phase XIV's Hybrid fixed-point Poisson ($`17\le d\le 639`$, $`\min\mathrm{CDF} = 0.476245 > 1/4`$) + asymptotic $`K=40`$ Double-Contour ($`D\ge 640`$, $`\mathrm{err}^2 = 0.919092 < 15/16`$) achieves **`C_LRR = 11/2 = 5.50`** (**`23.64x`** drop, **`+1.167%`** above the exact Parseval–Poisson Gaussian floor $`2e \approx 5.4366`$, `Bead134`).
  - `Potential.lean:45-65` is proved optimal (`0%` constant slack at $`u = \sqrt{e}`$; 1D Gaussian damping blocked in $`n`$-D by isotropic $`\beta = O(1/n)`$).
- **NIST `KEM/Family`, `KEM/Laws`, & `ML-DSA-87` List + Galois Wall 3 (`Bead132`, `Bead134`, `Bead137`, `Bead141`):**
  - All `9/9` `KEM/Family` parameter sets reach $`a_0 \in \{1..7\}`$ (`ML-DSA-87`: $`a_0 = 4`$).
  - `KEM/Laws.lean:454` per-family thresholds lie at $`a_{\min} \in [11, 16]`$ (`ML-DSA-87` clears `OneSmall` at $`n=256`$ with $`0.288589^{256} < 2^{-256}`$).
  - `Bead137` removes slack in `MLWE/{Data,Lattice,Decode}` dropping `ML-DSA-87` $`n=256`$ `FirstTerm` from `525.74 -> 0.00207` (`sum = 0.2609 < 1` at $`\eta=0.098, \delta=0.01`$), isolating `SmallRate` ($`\gamma_0 \le 1.0731`$) $`\to`$ `VJ.lean` `leastListIndex` **`J >= 97` (`2^{9604}`, literal list bound `2^{149.51}`)**, **`decodingRank` $`k_* = 193`$ ($`k_*^4 = 1{,}387{,}488{,}001`$)**, and `Notions.lean` `samplingRank` **$`> 2^{1.3878\times 10^9}`$**. **Phase XIX (`Bead141`, Wall 3)** proves even full cyclotomic Galois symmetry $`\lvert\mathrm{Gal}(\mathbb{Q}(\zeta_{512})/\mathbb{Q})\rvert = 256 = 2^8`$ leaves `2^{141.51} / 2^{9596}` exponentially untouched (vs. RSA-2048 GNFS $`2^{116.88}`$ collapsing to Shor $`2^{33}`$ / Regev $`2^{16.5}`$).

### 5. Problem 23.2 Classical Query Lower Bounds & Deployed NIST PQC Security Status
*Lean certificate: [`Bead114`](lean/Bead114_Prob232_BlackBox.lean) · Scripts: [`run_mala.py`](run_mala.py), [`mala/ch5_mlwe_ntru.py`](mala/ch5_mlwe_ntru.py), [`mala/ch6_ideals_isometries.py`](mala/ch6_ideals_isometries.py)*

- Disjoint $`(\lambda_1/2)`$-balls prove unconditionally that $`\mathrm{Vol}(B_n(\alpha\lambda_1(X^*)))/\det(X^*) \le (2\alpha)^n`$ (and $`\le 2^{-0.599 n + o(n)}(2\alpha)^n`$ via Kabatiansky–Levenshtein packing), forcing $`Q = \Omega((2\alpha)^{-n})`$ classical queries (`n=128, alpha=2/5`: $`Q=2^{32} \implies < 2^{-8}`$, KL $`Q=2^{64} \implies < 2^{-32}`$).
- Comprehensive audit (`108/108` Phase I probes) confirms all deployed NIST PQC schemes—**ML-KEM** (`FIPS 203`), **ML-DSA** (`FIPS 204`), **Falcon**, and **NTRU Prime**—remain completely unbroken.

### 6. Forensic Audits of Papers 2–3 & Arbitrary-$`k`$ Static Advice Barriers
*Lean certificates: [`Bead124`](lean/Bead124_P03_AdviceBarrier_And_P01Rank4.lean), [`Bead125`](lean/Bead125_P02_TheoremAB_Remark311_Slack.lean), [`Bead126`](lean/Bead126_P03_Blaschke_P04_Wallis32.lean), [`Bead129`](lean/Bead129_FreudFloor2e_AdviceKCopy_RankinDelta78.lean) · Script: [`phase9_p02_p03_p04_audit.py`](phase9_p02_p03_p04_audit.py)*

- **Paper 2 (`QL/P02/`):** Proves `dilation(n) = 2^{14n} > 6400 n^3` for all $`n \ge 1`$, inflating `cAll` (`nZero=1000`) past $`2^{28{,}000{,}021}`$ (`8.43M` digits) vs. $`2^{30} < 2^{32}`$ at $`n=1`$; cuts `cPair` `4x` ($`2^{18}\to 2^{16}`$), `Cor 9.1` $`2C+2c+8 \to C+2c+6`$, and `Rem 3.11` `23.64x` inside the radical at $`C=5.50`$.
- **Paper 3 (`QL/P03/`):** Proves arbitrary-$`k \ge 1`$ static advice non-amplification via Bernoulli's induction $`1 - (1-p)^k \le k p`$ and Helstrom limits $`\le \sqrt{1 - (1-2p)^{2k}}`$ vs. coherent Grover $`\sin^2((2k+1)\theta)`$ (`38.17x` at $`k=10, p=10^{-3}`$); tightens `FineJ` $`70^2 \to 30^2`$ (`5.44x`), `mbar` $`40 \to 12\,n\ell`$, `Thm 5.1` $`\to \sqrt{32\ln(r+1)}`$, and decouples `normA` (`78`) from `callsA` ($`10^{16}`$) stripping `1.2821e15x` bloat in `cLv` and `cB` ($`2.2528\times 10^{27} \to 1.7572\times 10^{12}`$).

### 7. Phases XX–XXI Practical & Galois Suite: `BOB-Estimate` v2 (FHE/Hawk), `BOB-StructBreak` (`dim 233–2,048`), & Galois $`H^1`$
*Lean certificates: [`Bead142`](lean/Bead142_PracticalEstimator_SubfieldNTRU_And_UnifiedSolver.lean), [`Bead143`](lean/Bead143_GlobalGaloisRealForms_And_ProductionFHE.lean) · Scripts: [`bob_pqc_auditor.py`](bob_pqc_auditor.py), [`bob_struct_break.py`](bob_struct_break.py), [`phase20_practical_suite.py`](phase20_practical_suite.py), [`phase21_galois_and_fhe.py`](phase21_galois_and_fhe.py) · Logs: [`results/phase20_practical_suite.json`](results/phase20_practical_suite.json), [`results/phase21_galois_and_fhe.json`](results/phase21_galois_and_fhe.json)*

- **Phase XXI Pure-Math Constructive Galois Closure (`Bead143`, `phase21_galois_and_fhe.py`):**
  - **Constructive Moment Lift (Eliminating `[RS90]`):** Formally proves $`\mathrm{Tr}(W \, \mathrm{d}\rho(B) W^\top) \equiv 0`$ symbolically across all $`50 + 10`$ real variables (`real_moment_lift_skew_trace_zero` in [`Bead143`](lean/Bead143_GlobalGaloisRealForms_And_ProductionFHE.lean)), establishing $`\mu_{\mathbb{R}}(W)=0 \implies \mu_{\mathbb{C}}(W)=0`$ constructively without citing `[RS90]`, paired with a `100,001`-point Klein $`\mathbb{P}^1(\mathbb{R})`$ sweep (`5,725` $`(+,+)`$, `71,047` $`(+,-)`$, `23,228` $`(-,-)`$, `0` $`(-,+)`$).
  - **Exact Finite Stabilizers $`G \subset \mathrm{SU}(5)`$ & Galois $`H^1 = 2`$:** Reconstructs exact unitary stabilizers across all semistable strata (`24/24` tangent $`\mathfrak{sl}_5`$ rank): generic $`s=2`$ (`|G|=250`, `|Z^1|=50`, `25+25`), CM-$`i`$ (`|G|=500`, `250` non-monomial Weil elements, `|Z^1|=100`, `50+50`), and CM-$`\omega`$ (`|G|=750`, `500` non-monomial, `|Z^1|=150`, `75+75`), all in $`\mathrm{SU}(5)`$ within $`1.33\times 10^{-15}`$.
  - **Twisted Real Family $`W_u(s)`$ & Plücker Obstruction:** Explicit $`h_{\mathrm{ex}} \in \mathrm{SU}(5)`$ ($`\det=1`$, $`h_{\mathrm{ex}} R_{\mathrm{flip}} = \bar{h}_{\mathrm{ex}}`$) generates balanced $`W_u(s)`$ ($`G_V=2(1+s^2)I_5`$, $`J_4=H_{20}(s^5)`$, $`F_{12}=F_{12}(s^5)`$ across `61` integer points fixing degree $`\le 60`$), separated from $`W_{C_5}(0)`$ (`5` vs `1` real $`\mathbb{P}^1(\mathbb{R})`$ lines + isolated `[0:0:0:0:1]`, `tw0_plucker_real_lines_exact`).
- **`BOB-Estimate` v2 (`bob_pqc_auditor.py`, `29` profiles):** Fuses Paper 1 Prop 7.4 ($`R_{\mathrm{uncond}}`$), Wall 2 ($`\mathrm{Tr}(A)\mathrm{Tr}(A^{-1}) \ge m^2`$), Paper 4 Hybrid $`C_{\mathrm{LRR}} = 11/2 = 5.50`$, `KEM/Laws` $`a_{\min}`$, Wall 3 `ML-DSA-87` $`J \ge 97`$ ($`\lvert\mathrm{Gal}\rvert=2^8`$), Albrecht–Bai–Ducas subfield thresholds, and Chen–Nguyen Core-SVP + gate-bit estimates to audit **29 NIST PQC, production FHE, Round-2 Hawk, Overstretched NTRU/RLWE, structural-break, and TU challenge profiles** with live zero-warning Lean `v4.34.1` certificate export (`--export-lean --verify-lean`):
  - All 9 standardized PQC schemes (`ML-KEM-{512,768,1024}`, `ML-DSA-{44,65,87}`, `Falcon-{512,1024}`, `NTRU-HPS-2048-677`), both NIST Round-2 signatures (`Hawk-512-Round2` `beta=335` / `97.82 b` cl / `118.84 b` gate; `Hawk-1024-Round2` `beta=786` / `229.51 b` cl / `251.47 b` gate), and all 4 standardized FHE profiles (`OpenFHE-BFV-N4096-109b` `d=8,017, beta=327, 95.48 b cl`, `SEAL-CKKS-N8192-218b` `d=15,739, beta=325, 94.90 b cl`, `Lattigo-CKKS-N16384-438b` `d=32,023, beta=321, 93.73 b cl`, `TFHE-rs-LWE-742` `d=1,354, beta=354, 103.37 b cl` with zero-false-positive `BAI_GALBRAITH_ACCOUNTED`) verify cleanly as **`SECURE_BEHIND_WALLS`**.
  - All 10 mis-parameterized / algebraically vulnerable targets—including `FHE-Misconfig-N4096-Q220` (`HE_STD_OVERSTRETCHED_RLWE`, `beta=101`, `29.49 b` cl / `53.43 b` gate), `Overstretched-NTRU-*` down to $`\beta = 2, 0.58\,\mathrm{b}`$, `Unbalanced-LWE-128-Omega256`, `SubSmoothing-LWE-24-Q20`, and `Orthogonal-Hawk-Fragile-256`—trigger immediate **`STRUCTURAL_BREAK (CRITICAL)`** alerts (`Bead142`, `Bead143`).
- **`BOB-StructBreak` (`bob_struct_break.py`, `185.592 s`) — Empirical Calibration Harness (Not a Novel Attack):** Implements known classical structural reductions as a reproducible validation & calibration harness confirming `BOB-Estimate`'s `STRUCTURAL_BREAK` vs. `SECURE_BEHIND_WALLS` boundary (rather than claiming a new attack primitive or world record):
  - **Overstretched NTRU-FHE Subfield Calibration (`[ABD16]`) up to `dim = 2,048`:** Formally verifies the exact ring decryption trapdoor congruence $`u c - (v r + u m) = q(u t + k_q r)`$ and centered recovery window (`Bead142`), then runs the Albrecht–Bai–Ducas subfield reduction on $`b_n = 64`$ instances across **`dim = 512` ($`q = 40\,\mathrm{b}`$) in `2.293 s`**, **`dim = 1,024` ($`q = 80\,\mathrm{b}`$) in `21.458 s`**, and **`dim = 2,048` ($`n=1024, q \approx 2^{155}`$) in `51.359 s`** (`0.0684 s` norm descent + `51.096 s` MPFR-`100` subfield LLL; lifted norm $`7.0425 \times 10^{21} \ll \sqrt{q} = 2.1371 \times 10^{23}`$; `decrypt_trapdoor_exact = true`).
  - **Orthogonal Commutant Split (`dim = 256` = `50 + 206`):** Recovers exact commutant block dims `[50, 206]` and planted short vector **`b0 = 14.04`** in **`68.02 s`** (raw `BKZ-16` stalls at `251.00` in `5.48 s`).
  - **$`\omega`$-Balanced Kannan (`dim = 233`, $`q = 3329`$):** Rescaling $`w_s = \lceil \sigma_e/\sigma_s \rceil = 16`$ recovers the exact secret $`s`$ at **`b0 = 71.1`** in **`16.82 s`** (naive $`w_s = 1`$ stalls at `3329.0` in `18.87 s`).
  - **$`\Gamma(c)`$ Stein Decoder, Classical `DilateReduce`, & Regev `850`-Bit Post-Processing:** Scales multi-stage $`\Gamma(c)`$ Stein decoding to **`dim = 32, q = 31` in `0.159 s`** (`0.0` Babai snap error), classical `DilateReduce` ($`q = 4093 \ge 2^{n/2}`$, `n = 16`) in **`0.007 s`** (`0` quantum calls, `8/8` rank), and `850`-bit Regev (`d = 30, dim = 31`) in **`10.8 ms`** (`||v|| = 3.0`, clearly noting classical RSA-896 factoring without quantum period vectors remains infeasible).
- **Official TU Darmstadt Lattice Challenge Calibration (`83.457 s` total):**
  - **`LWE_40_005` (`n=40, m=1600, q=1601, alpha=0.005`):** Recovers the **exact planted secret** (`[451, 410, 1055, 253, ...]`) of this entry-level Hall-of-Fame instance in **`2.59 s`** (`m_sub = 129, BKZ-[15,22], b0 = 94.46, ||e||_full = 327.13` vs `320.2`).
  - **Reproduced `CoreSVP` / BKZ Walls (`LWE_45_010`, `Ajtai-850`, `Ideal-852/1024`):** Stalls cleanly on `LWE_45_010` (`BKZ-46` in `41.15 s` / `m_sub=165, BKZ-48 + 3000 Klein` in `142.24 s`), `Ajtai-850` (`sub=220, BKZ-36` in `39.40 s`, nontrivial `256.39 < 850` vs Hall-of-Fame `100.0`), and `Ideal-852/1024` (`8520`-/`10240`-bit HNF determinants requiring $`\beta \sim 150..180`$), directly validating `BOB-Estimate`'s $`\beta = 64 / 249 / 176`$ predictions.

---

## Chronological 21-Phase Research Arc (Phases I–XXI)

| Phase | Entry Script | JSON Log (`results/`) | Lean Certificates Added | Core Milestone |
|---|---|---|---|---|
| **I** | [`run_mala.py`](run_mala.py) | `ch1..ch9.json`, [`meru_synthesis.json`](results/meru_synthesis.json) | — | 108-bead single-laptop diagnostic audit (`108/108 PASS` in `108.944 s`) |
| **II** | [`phase2_deep_probes.py`](phase2_deep_probes.py) | [`phase2_probes.json`](results/phase2_probes.json) | [`Bead105`](lean/Bead105_Minkowski4.lean)–[`Bead109`](lean/Bead109_LRR26_GapSVP.lean) | Extremal André/Bost search, Prop 3.8 decoupling, BKZ Pareto guardrail |
| **III–IV** | [`phase3_breakthroughs.py`](phase3_breakthroughs.py) | [`phase3_breakthroughs.json`](results/phase3_breakthroughs.json) | [`Bead110`](lean/Bead110_Prop38_TightKappa.lean)–[`Bead115`](lean/Bead115_AndreAllDimK1.lean) | Rank-$`\le 4`$ zero-error André/Bost, `507.3x` $`R`$, all-dim rank-1, `Cor 1.4(b)`, Prob 23.2 |
| **V** | [`phase5_frontiers.py`](phase5_frontiers.py) | [`phase5_frontiers.json`](results/phase5_frontiers.json) | [`Bead116`](lean/Bead116_Delta5_Plucker.lean), [`Bead117`](lean/Bead117_Part3_WeylSlack.lean) | $`\delta=5`$ Plücker Hodge ($`k \in \{1,2,8,9,10\}`$), Bost $`2\times 3`$, Part 3 Weyl/Boot slack |
| **VI** | [`phase6_breakthroughs.py`](phase6_breakthroughs.py) | [`phase6_breakthroughs.json`](results/phase6_breakthroughs.json) | [`Bead118`](lean/Bead118_Delta5_All15HN_Frames.lean), [`Bead119`](lean/Bead119_Downstream_TheoremA.lean) | All 15 HN shapes, Vedic frames, $`\mathrm{Sym}^3`$, downstream `Theorem A` cascade (`19,673x`) |
| **VII** | [`phase7_frontiers.py`](phase7_frontiers.py) | [`phase7_frontiers.json`](results/phase7_frontiers.json) | [`Bead120`](lean/Bead120_Delta5_K4_Dichotomy.lean), [`Bead121`](lean/Bead121_KEM_LRR26_Bridge.lean) | Complete $`k=4`$ $`P_W\equiv 0`$ Galois dichotomy, $`W_{\min}`$ `1/6` floor, `[LRR26]->KEM` bridge |
| **VIII** | [`phase8_frontiers.py`](phase8_frontiers.py) | [`phase8_frontiers.json`](results/phase8_frontiers.json) | [`Bead122`](lean/Bead122_Rankin_Universal_AndreBost.lean), [`Bead123`](lean/Bead123_RS24_LRR26_130Collapse.lean) | Continuous $`\delta=5,6`$ Rankin–Hermite records, `RS24` $`130 \to 33`$ |
| **IX** | [`phase9_p02_p03_p04_audit.py`](phase9_p02_p03_p04_audit.py), [`phase9_frontiers.py`](phase9_frontiers.py) | [`phase9_forensics.json`](results/phase9_forensics.json), [`phase9_frontiers.json`](results/phase9_frontiers.json) | [`Bead124`](lean/Bead124_P03_AdviceBarrier_And_P01Rank4.lean)–[`Bead126`](lean/Bead126_P03_Blaschke_P04_Wallis32.lean) | Paper 2/3/4 forensics, all-$`p`$ Wallis `130 -> 32`, Taylor $`4e^2`$ barrier |
| **X** | [`phase10_bost2x5_git.py`](phase10_bost2x5_git.py) | [`phase10_bost2x5.json`](results/phase10_bost2x5.json) | [`Bead127`](lean/Bead127_Bost2x5_SingularPencil_DoubleAbel.lean) | Bost $`2\times 5`$ singular-pencil, arbitrary Double-Abel, Cauchy $`6+96+150=252`$ |
| **XI** | [`phase11_frontiers.py`](phase11_frontiers.py) | [`phase11_frontiers.json`](results/phase11_frontiers.json) | [`Bead128`](lean/Bead128_MehlerHermite_LRR26_Sub10Collapse.lean), [`Bead129`](lean/Bead129_FreudFloor2e_AdviceKCopy_RankinDelta78.lean) | Mehler–Hermite $`C_{\mathrm{LRR}} = 10, 9`$, Freud $`2e`$, all-$`k`$ advice, $`\delta=7,8`$ records |
| **XII** | [`phase12_frontiers.py`](phase12_frontiers.py) | [`phase12_frontiers.json`](results/phase12_frontiers.json) | [`Bead130`](lean/Bead130_DoubleContour_Sub7_2eLowerBound.lean), [`Bead131`](lean/Bead131_Cyclic_Prop74_TraceWall_And_C7Cascade.lean) | Double-Contour $`C_{\mathrm{LRR}} = 8, 7`$, `Prop 7.4` $`\Theta(m^2)`$ trace wall, Bost $`\mathrm{SL}_2`$ disc |
| **XIII** | [`phase13_frontiers.py`](phase13_frontiers.py) | [`phase13_frontiers.json`](results/phase13_frontiers.json) | [`Bead132`](lean/Bead132_DoubleContour_C6_And_575_All9NIST.lean), [`Bead133`](lean/Bead133_Bost2x5_MinDisc3_And_Prop74Breakdown.lean) | Critical $`C'=18 \implies C_{\mathrm{LRR}} = 6, 5.75`$, `9/9` NIST pass, Bost $`\lvert\Delta\rvert\ge 3`$ |
| **XIV** | [`phase14_frontiers.py`](phase14_frontiers.py) | [`phase14_frontiers.json`](results/phase14_frontiers.json) | [`Bead134`](lean/Bead134_Hybrid550_And_KEMLaws_PotentialWall.lean), [`Bead135`](lean/Bead135_SpechtLattice_Arakelov_Bost2x5_And_Andre.lean) | Hybrid $`C_{\mathrm{LRR}} = 5.50`$, `KEM/Laws`, `Potential`, **zero-error Specht Bost $`2\times 5`$** |
| **XV** | [`phase15_frontiers.py`](phase15_frontiers.py) | [`phase15_frontiers.json`](results/phase15_frontiers.json) | [`Bead136`](lean/Bead136_Delta5_K5_Split126_Q5_And_J4.lean), [`Bead137`](lean/Bead137_Specht3Row_Bost3x4_And_MLDSA87Wall.lean) | $`k=5`$ split-126 $`J_4`$, **zero-error Specht Bost $`3\times 4`$**, **`ML-DSA-87` $`J\ge 97`$ wall** |
| **XVI** | [`phase16_j4_grassmann.py`](phase16_j4_grassmann.py) | [`phase16_j4_grassmann.json`](results/phase16_j4_grassmann.json) | [`Bead138`](lean/Bead138_Delta5_K5_J4_GrassmannSharp.lean) | $`8000 \to 80`$, $`25\times 25`$ Hessian at $`W_{C_5}`$, sharp 5D Luna $`\lvert J_4\rvert`$, `520`-start search |
| **XVII** | [`phase17_j4_klein_universal.py`](phase17_j4_klein_universal.py) | [`phase17_j4_klein_universal.json`](results/phase17_j4_klein_universal.json) | [`Bead139`](lean/Bead139_Delta5_K5_UniversalIntegrality_And_KleinSyzygy.lean) | Universal $`\mathrm{Spec}\,\mathbb{Z}`$ $`(J_4, F_{12}, T_{30}^2)\in\mathbb{Z}^3`$, mod-`625` IFT, Klein syzygy & $`(5/27)^5`$ $`F_{12}`$ bound |
| **XVIII** | [`phase18_j4_t30_kempf_universal.py`](phase18_j4_t30_kempf_universal.py) | [`phase18_j4_t30_kempf_universal.json`](results/phase18_j4_t30_kempf_universal.json) | [`Bead140`](lean/Bead140_GlobalT30_Q6_KempfNess_AndreK5.lean) | Global $`T_{30}\in\mathbb{Z}`$, $`Q_6`$, Dual-Quintic, $`\frac{585}{16}`$, **Kempf–Ness $`(J_4,F_{12})\neq (0,0)`$ `0`-error**, `6/6` $`2`$-block Nullcone, $`\mathrm{Gr}(3/4,10)`$ |
| **XIX** | [`phase19_walls_and_multi_nullcone.py`](phase19_walls_and_multi_nullcone.py) | [`phase19_walls_and_multi_nullcone.json`](results/phase19_walls_and_multi_nullcone.json) | [`Bead141`](lean/Bead141_Walls_AnisotropicTrace_Cyclotomic_And_NullconeMultiBlock.lean) | **`13/26` strict / `26/26` weak Nullcone**, **all `252/252` coordinate $`5`$-planes (`6/6` $`S_5`$-orbits)**, **Walls 1–3** (`Weyl`, **general anisotropic `Width`**, `ML-DSA-87` Galois $`2^8`$ vs `VJ`) |
| **XX** | [`bob_pqc_auditor.py`](bob_pqc_auditor.py), [`bob_struct_break.py`](bob_struct_break.py), [`phase20_practical_suite.py`](phase20_practical_suite.py) | [`phase20_practical_suite.json`](results/phase20_practical_suite.json) | [`Bead142`](lean/Bead142_PracticalEstimator_SubfieldNTRU_And_UnifiedSolver.lean) | **`BOB-Estimate`** (`22` profiles + Lean export), calibrated by **`BOB-StructBreak`** harness (**`dim=2,048` `[ABD16]` NTRU-FHE `51.359 s`**, Orth `256`, Kannan `233`, TU `LWE_40_005` `2.59 s`), **37/37 Lean (`99.52 s`)** |
| **XXI** | [`phase21_galois_and_fhe.py`](phase21_galois_and_fhe.py), [`bob_pqc_auditor.py`](bob_pqc_auditor.py) | [`phase21_galois_and_fhe.json`](results/phase21_galois_and_fhe.json) | [`Bead143`](lean/Bead143_GlobalGaloisRealForms_And_ProductionFHE.lean) | **Constructive moment lift (`0` `[RS90]` reliance), `|G|=250/500/750 < SU(5)`, `|H^1|=2` real forms (`5` vs `1` $`\mathbb{P}^1`$ lines), `BOB-Estimate` v2 (`29` FHE/Hawk profiles)**, **38/38 Lean (`96.39 s`)** |

---

## Complete Repository Structure

```text
mala-research/
├── README.md                              # Complete start-to-end documentation & certificate registry
├── MALA_REPORT.md                         # Phase I 108-bead detailed chapter report
├── PHASE2_REPORT.md                       # Phase II deep-probe report & P2-E BKZ Pareto guardrail
├── requirements.txt                       # numpy>=1.24, scipy>=1.11 (optional: fpylll>=0.6)
├── run_mala.py                            # Phase I orchestrator (108 probes across Chapters 1-9)
├── phase2_deep_probes.py                  # Phase II probes
├── phase3_breakthroughs.py                # Phase III-IV breakthroughs
├── phase5_frontiers.py                    # Phase V frontiers
├── phase6_breakthroughs.py                # Phase VI breakthroughs
├── phase7_frontiers.py                    # Phase VII frontiers
├── phase8_frontiers.py                    # Phase VIII frontiers
├── phase9_p02_p03_p04_audit.py            # Phase IX upstream Papers 2-4 audit
├── phase9_frontiers.py                    # Phase IX frontiers
├── phase10_bost2x5_git.py                 # Phase X Bost 2x5 & GIT
├── phase11_frontiers.py                   # Phase XI Mehler-Hermite & Freud 2e
├── phase12_frontiers.py                   # Phase XII Double-Contour & Prop 7.4 trace wall
├── phase13_frontiers.py                   # Phase XIII C_LRR=6 & 5.75 + Shape/Bost disc
├── phase14_frontiers.py                   # Phase XIV Hybrid 5.50 & Specht Bost 2x5=0
├── phase15_frontiers.py                   # Phase XV J_4, Specht Bost 3x4=0, & ML-DSA-87 J>=97
├── phase16_j4_grassmann.py                # Phase XVI Grassmannian J_4 & 5D Klein Luna slice
├── phase17_j4_klein_universal.py          # Phase XVII universal Spec Z integrality & Klein syzygy
├── phase18_j4_t30_kempf_universal.py      # Phase XVIII global T_30, Q_6, Kempf-Ness semistable closure
├── phase19_walls_and_multi_nullcone.py    # Phase XIX multi-block Nullcone, 252 orbits, & Walls 1-3
├── bob_pqc_auditor.py                     # Phase XX-XXI BOB-Estimate v2: Lean-4-certifying 29-profile PQC/FHE/Hawk auditor
├── bob_struct_break.py                    # Phase XX BOB-StructBreak: classical validation & calibration harness
├── phase20_practical_suite.py             # Phase XX end-to-end suite (P20_A..D + Lean audit)
├── phase21_galois_and_fhe.py              # Phase XXI constructive Galois H^1 real forms & production FHE suite (38/38 Lean)
├── mala/                                  # Modular Phase I probe modules & shared utilities
│   ├── __init__.py
│   ├── common.py
│   ├── meru_synthesis.py
│   ├── ch1_class_states.py
│   ├── ch2_decoding.py
│   ├── ch3_weyl_modules.py
│   ├── ch4_slopes_filtrations.py
│   ├── ch5_mlwe_ntru.py
│   ├── ch6_ideals_isometries.py
│   ├── ch7_smoothing_regev.py
│   ├── ch8_dual_converse.py
│   └── ch9_bost_adaptive.py
├── lean/                                  # 38 standalone Mathlib-free Lean v4.34.1 certificates
│   └── Bead105_... .. Bead143_...         # (12,340 lines, 0 sorry, 0 admit, 0 axiom, 0 warnings)
├── results/                               # Machine-readable JSON logs
│   ├── ch1.json .. ch9.json
│   ├── meru_synthesis.json
│   ├── phase2_probes.json .. phase20_practical_suite.json
│   └── phase9_forensics.json
└── paper/                                 # Monograph & arXiv / ePrint release bundle
    ├── bob_lattice_audit.pdf              # Compiled 52-page PDF (0 warnings via Tectonic)
    ├── bob_lattice_audit.tex              # Full LaTeX source
    ├── bob_lattice_audit.bbl              # Precompiled bibliography for arXiv upload
    ├── references.bib                     # BibTeX references
    ├── arxiv_bob_lattice_audit.tar.gz     # Ready-to-upload arXiv tarball (.tex + .bbl)
    └── arxiv_submission.md                # arXiv metadata, plain-text abstract, & checklist
```

---

## Quick Reproduction & Verification Guide

**Prerequisites:** `Python 3.13` (`pip install -r requirements.txt`), standalone `lean v4.34.1` (no Mathlib download or `.lake/` build needed), and optionally `tectonic` (`0.17+`) to recompile the PDF.

```bash
# Enter research root (if cloned as div197/BOB-Lattice-Audit, run from the repo root)
# 1. Confirm upstream formal-math/ (if present alongside mala-research/) is untouched, and check zero sorry/admit/axiom in code of all 38 certs
rg -ni "\b(sorry|admit|axiom)\b" lean/Bead*.lean

# 2. Independently type-check all 38 standalone Mathlib-free Lean v4.34.1 certificates
#    (12,340 total lines, 96.39s elapsed, <= 1,206.7 MB peak RSS in Phase XXI benchmark)
for f in lean/Bead*.lean; do lean "$f" || exit 1; done

# 3. Run Phase XXI Galois H^1 & Production FHE / Hawk suite (~1.8 min, incl. 38/38 Lean)
python3.13 phase21_galois_and_fhe.py

# Or run Phase XX estimator & validation suite (~4.7-6.2 min; pass BOB_CHALLENGE_DIR to include TU Darmstadt files)
python3.13 phase20_practical_suite.py

# Or invoke the Phase XX-XXI BOB-Estimate v2 auditor and calibration harness directly:
python3.13 bob_pqc_auditor.py --all
python3.13 bob_pqc_auditor.py --profile OpenFHE-BFV-N4096-109b --export-lean /tmp/he_cert.lean --verify-lean
python3.13 bob_pqc_auditor.py --profile Overstretched-NTRU-1024-Q45 --export-lean /tmp/ntru_cert.lean --verify-lean
python3.13 bob_struct_break.py --mode ntru   # classical validation harness (or orthogonal, unbalanced, gamma_dilate, regev, tu_darmstadt)

# 4. Run flagship Phase XIX frontier audit (13/26 strict & 26/26 weak Nullcone, 252/252 S_5-orbits, Walls 1-3)
python3.13 phase19_walls_and_multi_nullcone.py

# 5. Run earlier suites as desired:
python3.13 run_mala.py --all                 # Phase I (108/108 PASS in ~109s)
python3.13 phase2_deep_probes.py             # Phase II (~7s)
python3.13 phase3_breakthroughs.py           # Phase III (~33s)
python3.13 phase5_frontiers.py               # Phase V (~8s)
python3.13 phase6_breakthroughs.py           # Phase VI (~44s)
python3.13 phase7_frontiers.py               # Phase VII (~19s)
python3.13 phase8_frontiers.py               # Phase VIII
python3.13 phase9_p02_p03_p04_audit.py       # Phase IX upstream Paper 2-4 forensics (~8.5s)
python3.13 phase9_frontiers.py               # Phase IX frontiers (~10s)
python3.13 phase10_bost2x5_git.py            # Phase X Bost 2x5 & GIT
python3.13 phase11_frontiers.py              # Phase XI Mehler-Hermite & Freud 2e
python3.13 phase12_frontiers.py              # Phase XII Double-Contour C_LRR=8/7
python3.13 phase13_frontiers.py              # Phase XIII C_LRR=6 & 5.75, 9/9 NIST
python3.13 phase14_frontiers.py              # Phase XIV Hybrid 5.50 & Specht Bost 2x5=0
python3.13 phase15_frontiers.py              # Phase XV J_4, Specht Bost 3x4=0, & ML-DSA-87 J>=97
python3.13 phase16_j4_grassmann.py           # Phase XVI J_4 Grassmannian & Klein 5D Luna (~106s)
python3.13 phase17_j4_klein_universal.py     # Phase XVII Spec Z Jacobians, mod-625 IFT, Klein syzygy (~111s)
python3.13 phase18_j4_t30_kempf_universal.py # Phase XVIII global T_30, Q_6, Kempf-Ness semistable closure (~221s)

# 6. Recompile the 52-page manuscript cleanly (0 warnings) and check logs
cd paper && tectonic -X compile -k --keep-logs bob_lattice_audit.tex
```

---

## Complete Registry of All 38 Standalone Lean `v4.34.1` Certificates

Every certificate compiles directly with standalone `lean <file>.lean` (`0 sorry`, `0 admit`, `0 axiom`, `0 warnings`, Mathlib-free). Phase XXI totals across all 38 files logged in [`results/phase21_galois_and_fhe.json`](results/phase21_galois_and_fhe.json): **`12,340` total lines**, **`96.39 s` total compile time**, peak RSS **`1,206.7 MB`**:

| # | Module | Headline Formalized Theorems | Lines | Time (s) | Peak RSS (MB) |
|---:|---|---|---:|---:|---:|
| 1 | [`Bead105_Minkowski4.lean`](lean/Bead105_Minkowski4.lean) | Paper 1 Prop 2.1 level-4 injectivity & $`\mathbb{Z}^2`$ model | 146 | 1.95 | 419.5 |
| 2 | [`Bead106_Parallelogram.lean`](lean/Bead106_Parallelogram.lean) | Lemma 10.10(a) parallelogram rule & $`\mathbb{Z}^3`$ Lagrange contraction | 104 | 0.38 | 416.4 |
| 3 | [`Bead107_Remark64.lean`](lean/Bead107_Remark64.lean) | Paper 4 Remark 6.4 exact rank-2 row-decoupling Frobenius bound | 193 | 0.38 | 424.1 |
| 4 | [`Bead109_LRR26_GapSVP.lean`](lean/Bead109_LRR26_GapSVP.lean) | Cor 1.4(a)/(b) `[LRR26]` factor laws; $`n=128`$ ($`k=4`$), $`2^{20}`$ ($`k=3`$) | 82 | 0.28 | 399.0 |
| 5 | [`Bead110_Prop38_TightKappa.lean`](lean/Bead110_Prop38_TightKappa.lean) | Subgaussian–Poisson $`< \frac{2}{3}dR`$ cutoff & $`m=1024`$ $`\ge 2^{160}`$ copy gain | 62 | 0.32 | 403.1 |
| 6 | [`Bead111_AndreRank4.lean`](lean/Bead111_AndreRank4.lean) | Hodge $`(3,3)`$ split, Bost $`2\times 2`$, PSD $`\det(A+B) \ge \lvert\det(A-B)\rvert`$, concavity | 236 | 0.53 | 434.6 |
| 7 | [`Bead112_Prop74_TightR.lean`](lean/Bead112_Prop74_TightR.lean) | Cond (7.1) subsumption, $`c=2.1`$ Prop 7.5 contraction, $`m=1024`$ $`\ge 500\times`$ $`R`$ gain | 64 | 0.28 | 403.8 |
| 8 | [`Bead113_P04_FullSharp.lean`](lean/Bead113_P04_FullSharp.lean) | Cor 1.4(b) $`n=2^{16}`$ all-$`k`$ `[RSD24]` failure vs `[LRR26]` $`k=14`$; Rem 7.17 | 57 | 0.24 | 405.4 |
| 9 | [`Bead114_Prob232_BlackBox.lean`](lean/Bead114_Prob232_BlackBox.lean) | Problem 23.2 disjoint-ball $`(2\alpha)^n`$ scaling & $`n=128`$, $`Q=2^{32}/2^{64}`$ bounds | 52 | 0.21 | 397.3 |
| 10 | [`Bead115_AndreAllDimK1.lean`](lean/Bead115_AndreAllDimK1.lean) | Arbitrary-rank polygon concavity $`2p_U(k) \le k p_U(2)`$, $`\delta=5, k=9`$ duality | 251 | 0.55 | 447.6 |
| 11 | [`Bead116_Delta5_Plucker.lean`](lean/Bead116_Delta5_Plucker.lean) | $`\delta=5`$ Plücker 2D/3D invariants, Klein $`k=2..4`$, $`k=2\to 8`$ duality | 396 | 1.77 | 555.5 |
| 12 | [`Bead117_Part3_WeylSlack.lean`](lean/Bead117_Part3_WeylSlack.lean) | `Constants.lean` $`\Delta^8`$, `Boot` `CM` decoupling, `root_le` $`\ge 168/68`$, `eStar` | 421 | 0.55 | 435.8 |
| 13 | [`Bead118_Delta5_All15HN_Frames.lean`](lean/Bead118_Delta5_All15HN_Frames.lean) | All-15 HN compositions, Vedic frames, $`\beta`$-plane $`k=4`$ zero-error | 204 | 0.55 | 430.7 |
| 14 | [`Bead119_Downstream_TheoremA.lean`](lean/Bead119_Downstream_TheoremA.lean) | `CD/CR/CA`, `Cz=5` cascade, `unitsA` (`3.85e8x`), `Secret` $`D^8 \to D^4`$ | 169 | 0.33 | 411.8 |
| 15 | [`Bead120_Delta5_K4_Dichotomy.lean`](lean/Bead120_Delta5_K4_Dichotomy.lean) | Complete $`k=4`$ $`P_W\equiv 0`$ Galois dichotomy, $`W_{\min}`$ `1/6` Bombieri floor, $`6^5 < 12^4`$ | 205 | 3.10 | 929.3 |
| 16 | [`Bead121_KEM_LRR26_Bridge.lean`](lean/Bead121_KEM_LRR26_Bridge.lean) | `[LRR26] -> KEM/Family` ($`a_0\colon 29..30 \to 17..20`$), $`a \ge 16`$ tail, `Minimal` $`64\times`$ $`q`$ drop | 129 | 1.04 | 403.5 |
| 17 | [`Bead122_Rankin_Universal_AndreBost.lean`](lean/Bead122_Rankin_Universal_AndreBost.lean) | Continuous $`\delta=5,6`$ Rankin–Hermite, `29/31` HN exact, Bost $`2\times 5`$ & $`3\times 4`$ margins | 89 | 0.36 | 422.6 |
| 18 | [`Bead123_RS24_LRR26_130Collapse.lean`](lean/Bead123_RS24_LRR26_130Collapse.lean) | `Approximation` `100->94` & $`b=51/50`$ shell collapse `130->33`, $`a_0 \le 15`$ | 126 | 0.91 | 416.3 |
| 19 | [`Bead124_P03_AdviceBarrier_And_P01Rank4.lean`](lean/Bead124_P03_AdviceBarrier_And_P01Rank4.lean) | 1-copy static advice vs Helstrom & Grover, universal $`2D^4 a^2 + 2D^8 < D^8 a^2`$ | 149 | 0.36 | 415.9 |
| 20 | [`Bead125_P02_TheoremAB_Remark311_Slack.lean`](lean/Bead125_P02_TheoremAB_Remark311_Slack.lean) | Paper 2 $`2^{14n} > 6400 n^3`$, `cAll`, `cPair` $`2^{18}\to 2^{16}`$, `Cor 9.1` | 223 | 0.43 | 420.9 |
| 21 | [`Bead126_P03_Blaschke_P04_Wallis32.lean`](lean/Bead126_P03_Blaschke_P04_Wallis32.lean) | All-$`p`$ Wallis `91->32`, Paper 3 Blaschke `FineJ` $`30^2`$, `cB` `1.28e15x` | 163 | 0.59 | 426.2 |
| 22 | [`Bead127_Bost2x5_SingularPencil_DoubleAbel.lean`](lean/Bead127_Bost2x5_SingularPencil_DoubleAbel.lean) | Arbitrary Double-Abel summation, Bost $`2\times 5`$ Kronecker `=5`, Cauchy `6+96+150` | 145 | 0.73 | 420.1 |
| 23 | [`Bead128_MehlerHermite_LRR26_Sub10Collapse.lean`](lean/Bead128_MehlerHermite_LRR26_Sub10Collapse.lean) | Symmetric binomial bound, Mehler–Chernoff $`C_{\mathrm{LRR}} = 10`$, `ML-DSA` $`n\le 256`$, `Par.lead` | 215 | 2.01 | 431.5 |
| 24 | [`Bead129_FreudFloor2e_AdviceKCopy_RankinDelta78.lean`](lean/Bead129_FreudFloor2e_AdviceKCopy_RankinDelta78.lean) | Freud $`4e^2 \to 2e`$, all-$`k`$ Bernoulli advice induction, Bost $`3\times 4`$, $`\delta=7`$ | 112 | 0.42 | 406.6 |
| 25 | [`Bead130_DoubleContour_Sub7_2eLowerBound.lean`](lean/Bead130_DoubleContour_Sub7_2eLowerBound.lean) | Parseval–CS $`C_{\mathrm{LRR}}=8`$, Double-Contour $`M=64`$ ($`C_{\mathrm{LRR}}=7`$), $`2e`$ floor, Bost disc | 237 | 2.54 | 518.9 |
| 26 | [`Bead131_Cyclic_Prop74_TraceWall_And_C7Cascade.lean`](lean/Bead131_Cyclic_Prop74_TraceWall_And_C7Cascade.lean) | `Prop 7.3-7.5` $`A = s^{-2}I_m`$ trace wall, Klein `1223x` vs `Bead112`, `C=8/7` cascade | 142 | 1.53 | 408.2 |
| 27 | [`Bead132_DoubleContour_C6_And_575_All9NIST.lean`](lean/Bead132_DoubleContour_C6_And_575_All9NIST.lean) | Uniform $`C'=18`$, $`C_{\mathrm{LRR}} = 6`$ & $`5.75`$, **`9/9` NIST $`n=256`$ pass**, `Ok.pow_le_n` | 447 | 15.50 | 1,251.3 |
| 28 | [`Bead133_Bost2x5_MinDisc3_And_Prop74Breakdown.lean`](lean/Bead133_Bost2x5_MinDisc3_And_Prop74Breakdown.lean) | Stickelberger + Minkowski $`\min \lvert\Delta(P)\rvert = 3`$ ($`\approx 0.23094`$), `Shape.lean` bloat | 152 | 0.64 | 433.1 |
| 29 | [`Bead134_Hybrid550_And_KEMLaws_PotentialWall.lean`](lean/Bead134_Hybrid550_And_KEMLaws_PotentialWall.lean) | Hybrid $`C_{\mathrm{LRR}} = 11/2 = 5.50`$, `KEM/Laws` exact $`a_{\min}`$, `Potential.lean` `0%` slack | 519 | 23.29 | 1,101.1 |
| 30 | [`Bead135_SpechtLattice_Arakelov_Bost2x5_And_Andre.lean`](lean/Bead135_SpechtLattice_Arakelov_Bost2x5_And_Andre.lean) | All-$`a`$ DGG/Catalan $`O(a^{-1/2}) \to 0`$ **Bost $`2\times 5`$ zero-error**, Schur–Brauer $`Q=6`$ | 395 | 0.82 | 462.1 |
| 31 | [`Bead136_Delta5_K5_Split126_Q5_And_J4.lean`](lean/Bead136_Delta5_K5_Split126_Q5_And_J4.lean) | $`\bigwedge^5(\bigwedge^2 \mathbb{Q}^5) = 126 \oplus 126`$, $`Q_5=0`$, $`J_4`$ (`<= (275/4)||w||^4`), $`0.2115 < \frac{1}{2}\ln 2`$ | 235 | 1.23 | 485.6 |
| 32 | [`Bead137_Specht3Row_Bost3x4_And_MLDSA87Wall.lean`](lean/Bead137_Specht3Row_Bost3x4_And_MLDSA87Wall.lean) | Reflected `bExpr` normalizer, **all-$`a`$ Bost $`3\times 4`$ zero-error**, **`ML-DSA-87` $`J \ge 97`$ wall** | 699 | 1.55 | 478.2 |
| 33 | [`Bead138_Delta5_K5_J4_GrassmannSharp.lean`](lean/Bead138_Delta5_K5_J4_GrassmannSharp.lean) | $`8000 \to 80`$, exact $`W_{C_5}`$ Hessian, reflected SOS 5D Luna $`\lvert H_{\mathrm{icos}}(t^5)\rvert \le (1+t^2)^{10}`$ | 908 | 3.45 | 623.6 |
| 34 | [`Bead139_Delta5_K5_UniversalIntegrality_And_KleinSyzygy.lean`](lean/Bead139_Delta5_K5_UniversalIntegrality_And_KleinSyzygy.lean) | First-principles Laplace `detList`, 3 $`25\times 25`$ $`\mathrm{Spec}\,\mathbb{Z}`$ Jacobians ($`\gcd=1`$, mod-`625` IFT), universal $`80 \mid \mathrm{val}_{80}`$ & $`76{,}250 \mid (10J_4^3+c_3)`$, Klein syzygy $`H_{20}^3 - 1728 F_{12} = T_{30}^2`$, $`R_4 \mid H_{20}(t^5)`$, sharp $`(5/27)^5`$ $`F_{12}`$ Luna bound, $`\{J_4=0, F_{12}\neq 0\} \implies \det G_W \ge 5`$ | 2,146 | 8.42 | 686.1 |
| 35 | [`Bead140_GlobalT30_Q6_KempfNess_AndreK5.lean`](lean/Bead140_GlobalT30_Q6_KempfNess_AndreK5.lean) | Global $`\mathbb{Z}[t]`$ SOS + 5-var AM–GM ($`H_{20}`$ Luna bound), 20/24-term $`Q_6`$ Bézout discriminant radical & slice factor $`\mu - 3125 s^2`$, prime-free Euclid–Bézout $`T_{30}\in\mathbb{Q}\Rightarrow\mathbb{Z}`$, global $`\{J_4=0,F_{12}\neq 0\}\implies F_{12}\le -3`$ & $`\det G_W\ge 5`$, Casimir $`\frac{585}{16}`$, `6/6` $`2`$-block Nullcone (`0`-error), $`\mathrm{Gr}(k,10)`$ ($`k\in\{3,4\}`$) rigidity | 1,135 | 4.93 | 640.6 |
| 36 | [`Bead141_Walls_AnisotropicTrace_Cyclotomic_And_NullconeMultiBlock.lean`](lean/Bead141_Walls_AnisotropicTrace_Cyclotomic_And_NullconeMultiBlock.lean) | Grassmann pigeonhole **`13/26` strict / `26/26` weak Nullcone**, lex $`\bigwedge^2 R`$ strict upper triangularity, structural $`N`$-var SOS closing **all `6` $`S_5`$-orbits ($`252/252`$ coordinate $`5`$-planes)**, general anisotropic **Wall 2** ($`\mathrm{Tr}(A)\mathrm{Tr}(A^{-1})\ge m^2`$ all $`H\in\mathrm{PD}_m(\mathbb{R})`$, $`m=256`$ gap), **Weyl Wall 1** & **`ML-DSA-87` Galois Wall 3** ($`2^8`$ vs $`2^{149.51}/2^{9604}/2^{1.3878\times 10^9}`$) | 882 | 10.25 | 1,206.7 |
| 37 | [`Bead142_PracticalEstimator_SubfieldNTRU_And_UnifiedSolver.lean`](lean/Bead142_PracticalEstimator_SubfieldNTRU_And_UnifiedSolver.lean) | Exact `Int` overstretched NTRU trapdoor congruence & centered window, norm-tower dim collapse, subfield vs Falcon gap, $`\omega`$-balanced Kannan SNR energy, orthogonal split `50+206`, sub-smoothing Prop 23.1, & `BOB-Estimate` separation | 137 | 0.27 | 403.6 |
| 38 | [`Bead143_GlobalGaloisRealForms_And_ProductionFHE.lean`](lean/Bead143_GlobalGaloisRealForms_And_ProductionFHE.lean) | Universal $`5\times 10`$ skew-bilinear lift ($`\mu_{\mathbb{R}}=0\Rightarrow\mu_{\mathbb{C}}=0`$, removing `[RS90]`), GIT strata $`|G|=250/500/750`$, $`W_{\mathrm{tw}}(0)`$ Plücker $`5`$ vs $`1`$ real $`\mathbb{P}^1(\mathbb{R})`$ lines, & `BOB-Estimate` v2 FHE/Hawk separation | 313 | 0.55 | 552.0 |

---

## Manuscript, arXiv Packaging, & Citation

- **Full 50-Page Paper:** [`paper/bob_lattice_audit.pdf`](paper/bob_lattice_audit.pdf) ([LaTeX source](paper/bob_lattice_audit.tex), [compiled bibliography](paper/bob_lattice_audit.bbl), [BibTeX file](paper/references.bib))
- **Preprint Bundles:** [IACR ePrint `xxxx/113777`](https://eprint.iacr.org/submit) · [`paper/arxiv_bob_lattice_audit.tar.gz`](paper/arxiv_bob_lattice_audit.tar.gz) · [`paper/arxiv_submission.md`](paper/arxiv_submission.md)
- **Upstream Target Audited:** Anthropic's November 2026 lattice papers and Lean 4 formalization `formal-math/lattices/` (all findings verified strictly without modifying upstream artifacts).

```bibtex
@misc{chouhan2026boblatticeaudit,
  author       = {Divyanshu Singh Chouhan},
  title        = {Sharpening and Auditing Anthropic's November 2026 Lattice Papers: Exact Rank-4, Rank-1, and Specht--Pl{\"u}cker--Bost Andr{\'e} Theorems, Unconditional 507$\times$ Dual-Norm Compression, Part 3 Slack Removal, [LRR26] $130 \to 5.50$ Collapse, Bost $3\times 4$ Zero-Error Closure, \& ML-DSA-87 List Wall in Lean 4},
  year         = {2026},
  howpublished = {Companion formalization and monograph: \url{https://github.com/div197/BOB-Lattice-Audit} (IACR ePrint submission xxxx/113777)}
}
```

---

## Nishkaam Dedication & Surrender of Fruits

> *“कर्मण्येवाधिकारस्ते मा फलेषु कदाचन।”*  
> *“ॐ पूर्णमदः पूर्णमिदं पूर्णात् पूर्णमुदच्यते। पूर्णस्य पूर्णमादाय पूर्णमेवावशिष्यते॥”*

All rights to the fruits of all actions, inquiries, theorems, code, formalizations, and discoveries in this repository are surrendered unconditionally at the lotus feet of **Paramatma Brahman Bhagawan Vasudev Shree Krishna**.
