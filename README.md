# BOB-Lattice Research Suite (`mala-research`)

**Author:** Divyanshu Singh Chouhan — CEO & Founder, ABC Steps Technologies Pvt Ltd ([ABCsteps.com](https://abcsteps.com)), Jodhpur, Rajasthan, India (`divyanshu@abcsteps.com`)  
**Repository:** [https://github.com/div197/BOB-Lattice-Audit](https://github.com/div197/BOB-Lattice-Audit) (`BOB-Lattice Research Program · mala-research/`)

Independent computational audit, mathematical sharpening, and **thirty-four standalone Mathlib-free Lean `v4.34.1` formal certificates** picking up directly at the theoretical, algorithmic, and formalization boundaries across **all four** of Anthropic's November 2026 lattice papers (`formal-math/lattices/`).

> **Zero upstream changes:** `formal-math/` remains completely unmodified (`0` dirty files). All probes run on a single MacBook (`Python 3.13`, `numpy`, `scipy`, `fpylll`, standalone `lean v4.34.1`).

---

## Headline Results

1. **Unconditional 507× Dual-Norm Compression, Part 5 Crossover at `m = 2,942`, Cyclic `Prop 7.4` Trace Wall, & `Shape.lean` Bloat Audit ([`Bead110`](lean/Bead110_Prop38_TightKappa.lean), [`Bead112`](lean/Bead112_Prop74_TightR.lean), [`Bead131`](lean/Bead131_Cyclic_Prop74_TraceWall_And_C7Cascade.lean), [`Bead133`](lean/Bead133_Bost2x5_MinDisc3_And_Prop74Breakdown.lean), [`phase3_breakthroughs.py`](phase3_breakthroughs.py), [`phase12_frontiers.py`](phase12_frontiers.py), [`phase13_frontiers.py`](phase13_frontiers.py)):**
   - Derives a Subgaussian–Poisson linear Chernoff tail (`B_SG <= (2/3) d R`), eliminates internal `16 lambda^2` / `512 lambda^2` bloat, and replaces the $m=1$-anchored relaxation in Paper 1 Propositions 7.4–7.5 with an exact $m$-dependent bound (`c = 2.1` geometric contraction).
   - Cuts Paper 1's dual squared-norm ceiling **with zero extra assumptions and zero BKZ preprocessing** from `145 m^2` to `0.2858 m^2` at `m = 1024` (`507.3x` reduction below Prop 7.4 and **`1,223x`** below Klein's classical `Classical.lean:125–128` bound `349.58 m^2`). `Bead133` decomposes the `m = 1024` bloat step by step (`0.406 m^2` Cond. (7.1) floor `->` `26.248 m` at `20.60x` `->` `36 m^2` at `88.62x` `->` `145 m^2` at `356.92x`), while `Bead131` proves from `Shape.lean` (`H = s^2 G`, $A = s^{-2} I_m$) and `Width.lean:272,332` (`Tr(A) = m / s^2`) that `[LRR26]` **cannot** drop Prop 7.4 below $\Theta(m^2)$ ($2 m s^2 \ge m^2 / \pi$).
   - Lowers `m = 1024` copy-count exponents unconditionally from `841.12 -> 541.08` bits (`Part 1`, $\kappa: 43 \to 28$) and from `545.89 -> 354.98` bits (`Part 5`, $\kappa: 31 \to 22$), pulling Part 5's quantum crossover against the classical $2^{0.146 m}$ ZLIP solver from `m = 4,700 -> 2,942` (and against QRAM $2^{0.1235 m}$ from `m = 5,900 -> 3,549`).
   - A Chen (2013) / BDGL16 hybrid BKZ Pareto audit (`P2-E`, `P3-B`) proves that forcing $R = 2m$ classically already consumes $\beta = 923$ ($2^{269.52}$) at $m = 1{,}900$ (`97.2%` of budget) and strictly exceeds $2^{0.146 m}$ by $m = 2{,}300$ (`336.38 > 335.80`). Once capped at `R_uncond(m)`, zero-BKZ preprocessing strictly outperforms conservative size-reduced hybrid BKZ (`2,942` vs `3,400`).

2. **Rank-4 Complete André, All-Dim Rank-1 André/Bost, $\delta=5..8$ Records, & Bost $2\times 5$, $3\times 4$ Arithmetic–Geometric Classification ([`Bead111_AndreRank4.lean`](lean/Bead111_AndreRank4.lean), [`Bead115_AndreAllDimK1.lean`](lean/Bead115_AndreAllDimK1.lean), [`Bead116_Delta5_Plucker.lean`](lean/Bead116_Delta5_Plucker.lean), [`Bead118_Delta5_All15HN_Frames.lean`](lean/Bead118_Delta5_All15HN_Frames.lean), [`Bead120_Delta5_K4_Dichotomy.lean`](lean/Bead120_Delta5_K4_Dichotomy.lean), [`Bead122_Rankin_Universal_AndreBost.lean`](lean/Bead122_Rankin_Universal_AndreBost.lean), [`Bead127_Bost2x5_SingularPencil_DoubleAbel.lean`](lean/Bead127_Bost2x5_SingularPencil_DoubleAbel.lean), [`Bead129`](lean/Bead129_FreudFloor2e_AdviceKCopy_RankinDelta78.lean), [`Bead130`](lean/Bead130_DoubleContour_Sub7_2eLowerBound.lean), [`Bead133`](lean/Bead133_Bost2x5_MinDisc3_And_Prop74Breakdown.lean), `P3-A`, `P5-A`, `P6-A`, `P7-A`, `P8-A`, `P10-A..C`, `P11-C`, `P12-C`, `P13-B`):**
   - Proves unconditionally (without semistability) that $\mu_{\max}(\wedge^c U) \le p_U(c)$ holds with **zero error term** for every Euclidean lattice of rank $\delta \le 4$—removing Gaudron–Rémond's $\frac{1}{2}\ln 12$—via the split signature-$(3,3)$ Hodge involution on $\wedge^2 \mathbb{R}^4$, $\det(A+B) \ge |\det(A-B)|$, Klein incidence geometry, and exact $(\wedge^2 U)^* \cong \wedge^2(U^*)$ duality, alongside Bost $2 \times 2$.
   - Extends to **all dimensions $\delta \ge 2$** at rank $1$: a Schur skew-normal-form Pfaffian and SVD rank induction proves $\mu(\mathbb{Z} w) \le p_U(2) - \frac{1}{2}\ln r$ unconditionally for every rank-$2r$ bivector $w \in \wedge^2 U_\delta$ and $\mu(\mathbb{Z} M) \le \mu_{\max}(U_m) + \mu_{\max}(U'_n) - \frac{1}{2}\ln r$ for arbitrary-rank Bost rank-1 tensors.
   - At $\delta=5, c=2$, hyperplane Hodge projection $G_W \succeq A_u + B_u$, Plücker quadratic-form classification, and `[BC13]` Theorem B resolve **$k \in \{1,2,8,9,10\}$ unconditionally** (all $U_5$, zero error), **all 15 non-semistable rank-5 Harder–Narasimhan filtration shapes** across $\wedge^2 U_5$ (`Bead118`), and Bost $2 \times 3$ ($\mu(W) \le \mu(U_2 \otimes U_3)$ for saturated $W \le U_2 \otimes U_3$ across $k \in \{1,2,4,5,6\}$, plus all $1..6$ via `[BC13]`).
   - **Phases VI–VII Frame, Dichotomy, & Plethysm Breakthroughs (`Bead118`, `Bead120`, `P6-A`, `P7-A`):** Vedic Frame Conservation lifts single-hyperplane $\mathbb{Z}^5$ obstructions (`0.3849 -> 5.2062`, `0.2500 -> 5.7112`); $\pi_{\mathrm{Sym}^3}$ satisfies $6\|P_W\|_{\mathrm{Bomb}}^2 \in \mathbb{Z}_{\ge 0}$ with sharp floor $W_{\min} = \operatorname{span}(e_{12}, e_{13}, e_{24}, e_{35})$ ($6\|P_{W_{\min}}\|^2 = 1$, $6^5 < 12^4$ beating GR by $>5\times$), incidence geometry + Galois descent close the entire $P_W \equiv 0$ locus unconditionally with zero error via $W \le \wedge^2 H_4$ or $\wedge^2 V_3 \le W$ (`Bead120`).
   - **Phases X, XII, XIII, & XIV Bost $2\times 5$ ($k=5$) Complete Closure (`Bead127`, `Bead130`, `Bead133`, `Bead135`, [`phase10_bost2x5_git.py`](phase10_bost2x5_git.py), [`phase12_frontiers.py`](phase12_frontiers.py), [`phase13_frontiers.py`](phase13_frontiers.py), [`phase14_frontiers.py`](phase14_frontiers.py)):** Kronecker canonical pencil balance, arbitrary-length discrete Double-Abel Matroid–HN summation, and Cauchy plethysm $\wedge^5(\mathbb{R}^2 \otimes \mathbb{R}^5) = 6 \oplus 96 \oplus 150 = 252$ close Bost $2\times 5$ at **zero error** on $P_W \equiv 0$ (`3,616` checks), $SL_5$-unstable sublattices, $SL_2$-unstable ($a \ge 3$) lines (`1,584` checks), and $2\times n$ blocks $d_i \le 4$ (`1,180` $2\times 6$ checks). On squarefree nonsingular integral quintics ($\Delta(P_W) \neq 0$), Stickelberger mod 4, $\mathbb{P}^1(\mathbb{F}_2)$ pigeonhole, and Minkowski bounds force $\min |\Delta(P)| = 3$ (witnessed by $P_3$ and $W_3$), upgrading the **semistability-free** continuous floor to $\frac{2}{5\sqrt{3}} \approx 0.23094$, whereas $P_1 = x_1^4 x_2$ ($\Delta=0$) collapses as $s^6 \to 0$ without $U_2$ semistability. **Phase XIV closes the remaining `0.05199` nonsingular Bost $2\times 5$ semistable gap unconditionally to zero additive error** across all $(U_2, U_5)$ via the 2-row rectangular Specht lattice $S^{(a,a)}_\mathbb{Z} \subset (\mathbb{Z}^2)^{\otimes 2a}$ ($\det G_{(a,a)} = \prod_{j=1}^a ((j+1)/j)^{\Delta_{a,j}}$, `DGG97` / Chen–Yuan `arXiv:2611.28474`: $a=1..5$ Bareiss dets `2, 12, 5184, 8358844170240, 4.205050e+45`; clearing `0.05199` at $a=260$ exact DGG `0.051525` and $a=1152, K=19$ elementary `1146/23040 = 0.04974`, `Bead135`), alongside 3-row $S^{(a,a,a)}_\mathbb{Z}$ (`Bost 3x4` slopes `0.89588 -> 0.814787 -> 0.755346 -> 0`) and our Schur–Brauer quotient-metric obstruction on André $\wedge^2 U_\delta$ (universal Bost corollary $\frac{1}{2}\ln 2 \approx 0.346574 < 0.43213$ vs. Brauer $Q=6$ and $(\wedge^2 \mathbb{Z}^5)^{\otimes 5}$ rank-6 `det = 180^6 * 500 = 1.7006e16`, `alt_vec = 0`).
   - **Phase XIV Closes `0.05199` Bost `2x5` Gap & Phase XV Closes `0.10299` Bost `3x4` Gap, Proves $k=5$ Invariant $J_4$, & Isolates `ML-DSA-87` $J \ge 97$ Wall ([`Bead135`](lean/Bead135_SpechtLattice_Arakelov_Bost2x5_And_Andre.lean), [`Bead136`](lean/Bead136_Delta5_K5_Split126_Q5_And_J4.lean), [`Bead137`](lean/Bead137_Specht3Row_Bost3x4_And_MLDSA87Wall.lean), [`phase14_frontiers.py`](phase14_frontiers.py), [`phase15_frontiers.py`](phase15_frontiers.py)):** Phase XIV closes Bost $2\times 5$ nonsingular (`0.05199`) unconditionally to zero additive error via the 2-row Specht lattice $S^{(a,a)}_\ZZ$ (`a=260` exact / `a=1152, K=19` elementary `0.04974`). **Phase XV (`Bead136`, `Bead137`) completes three further breakthroughs:** (i) decomposes $\wedge^5(\wedge^2\QQ^5) = 126 \oplus 126$ ($D_5 = 10$, $SO(5)$ $20+70+162$), falsifies $Q_5$ and moment matrix $M_{pq}$ identically on $\mathrm{Gr}(5,10)$ via Pl\"ucker degree $\le 4$, and establishes the degree-4 $SL(5)$ invariant $J_4(\omega)$ ($|J_4| \le \frac{275}{4}\|\omega\|^4$, $12$ Hamiltonian $C_5$ unit cycles, excess $\le \frac{1}{20}\ln\frac{275}{4} = 0.211524 < \frac{1}{2}\ln 2$ across all $J_4(\omega_W)\in\ZZ\setminus\{0\}$); (ii) proves all-$a \ge 1, 1 \le k \le a+1$ 3-row Specht $S^{(a,a,a)}_\ZZ$ positivity + $c_k \le 8k$ (`N(u+k,k)` SOS+positive witness & reflected kernel verification), unconditionally closing **Bost $3\times 4$ (`0.102991`) to zero additive error** (`a_0 = 552` conservative `0.102956`, `a_0 = 48` per-copy `0.102778`, `a = 2400, K = 30` elementary `61/620 = 0.098387`); and (iii) collapses `ML-DSA-87` ($n=256$) `FirstTerm` from `525.74` down to `0.00207` (`sum = 0.2609 < 1` at `eta = 0.098, delta = 0.01`), isolating the irreducible `SmallRate` ceiling (`gamma_0 <= 1.0731`) -> `VJ.lean` `leastListIndex` `J >= 97` (`2^{9604}`) wall in contrast to classical RSA-2048 GNFS ($2^{116.88}$) collapsing to Shor $2^{33}$ / Regev $2^{16.5}$.
   - **Phase XVI: Grassmannian $J_4$ Closure, Klein Icosahedral $5$D Luna Slice, `8000 -> 80`, & $2{,}357$-Plane Integrality Audit ([`Bead138`](lean/Bead138_Delta5_K5_J4_GrassmannSharp.lean), [`phase16_j4_grassmann.py`](phase16_j4_grassmann.py)):** Proves $T_{\mathrm{orig}} = 10 K$ and $K = K^T$ on $\mathrm{Gr}(5,10)$ ($\dim 275$ vs.\ $324$, odd traces $= 0$ and $\det(xI-A) = x\,Q_6(x^2)^2$), collapsing the $J_4$ denominator $100\times$ (`8000 -> 80`); certifies exact normal negative definiteness of the $25\times 25$ integer Grassmannian Hessian at $W_{C_5}$ ($\mathrm{Tr}(H)=-100$, $\|H\|_F^2=720$, spectrum $(-8)^{\times 10}, (-4)^{\times 5}, 0^{\times 10}$); and proves $|J_4(\omega_{W(\mathbf{t})})| = |H_{\mathrm{icos}}(\prod t_k)| \le \|\omega_{W(\mathbf{t})}\|^4$ universally on the $5$D $\mu\equiv 0$ Kempf–Ness Klein Luna slice (`Q_12`/`Bot_20` reflected SOS + 5-variable AM–GM in Lean 4, yielding $4$ $\mathrm{SL}(5)$-polystable $j=0$ real roots and conditional André $k=5$ zero-error closure wherever $J_4\neq 0$ and $|J_4|\le\|\omega\|^4$). Adversarially, `520`-start Riemannian optimization hits `260/260` maxima at `+1.0` (`2.22e-16`) and `260/260` minima at `-0.655098040283` (`max_klein_curve_dist = 0.002809`), and `2,357` integral/$\mathbb{Z}[i]$ planes + `100` $\mathbb{F}_2$ parity checks show **`0` fractional or parity exceptions**.
   - **Phase XVII: Universal $(J_4, F_{12})$ Integrality Across $\mathrm{Spec}\,\mathbb{Z}$, Formal IFT mod $625$, & Complete Klein Ring on $\mathrm{Gr}(5,\wedge^2\mathbb{R}^5)$ ([`Bead139`](lean/Bead139_Delta5_K5_UniversalIntegrality_And_KleinSyzygy.lean), [`phase17_j4_klein_universal.py`](phase17_j4_klein_universal.py)):** Closes universal integrality unconditionally across $\mathrm{Spec}\,\mathbb{Z}$ via three exact $25\times 25$ integral chart Jacobians with determinants `{-73205, -29282, -260642}` (`gcd = 1`, `(-29282)*457 == 1 (mod 625)` unit for Formal IFT), slice parity $K_{W(u,1,1,1,1)} \equiv 0 \pmod 2$ (`[60, 120, 60]` nonzeros, `0` odd entries), and Gauss's Content Lemma lifting `80 | val_80` and `76250 | (10 J_4^3 + c_3)` to *every* integral $5$-plane $W\in\mathbb{Z}^{5\times 10}$ and covolume-1 lattice $U_5 = g\mathbb{Z}^5$ (`J_4, F_{12}, T_{30}^2 in Z`, with `T_{30}^2 in Z_{>=0}` proved across the 5D Luna slice and verified on `50/50` dense integral planes and `20` Haar $\mathrm{SL}_5(\mathbb{R})$ trials to `3.491e-14` / `7.327e-13`). Proves Klein's complete syzygy $H_{20}^3 - 1728 F_{12} = T_{30}^2$, $R_4(t) = t^4 + 3 t^3 - t^2 - 3 t + 1 \mid H_{20}(t^5)$, the sharp $5$D Luna bound $|F_{12}(\omega_{W(\mathbf{t})})| \le (5/27)^5 \|\omega_{W(\mathbf{t})}\|^{12}$ (`3125/14348907 = 0.000217786623`, saturated at all $4$ real $j=0$ roots within `5.15e-19`), and $\{J_4 = 0, F_{12} \neq 0\}$ closure under $(5/27)^5$ ($|F_{12}| \ge 1 \implies \det G_W \ge 4.076882 \implies \det G_W \ge 5$, sharpened to $F_{12} \le -3$ and $\det G_W \ge 4.896078$ where $T_{30}^2 \ge 0$), while keeping off-slice global norm/`T_{30}^2 >= 0` proofs and $J_4 = F_{12} = 0$ strictly separated (`30`-start BFGS hits `max |F_{12}|/||w||^{12} = 4.41081e-07`, `min T_{30}^2/||w||^{12} = 2.145e-11`, `0` exceptions; `34/34` Lean certs pass in `86.90s`, `<= 1,053.3 MB` RSS).
   - **Phases VIII & XI Universal Continuous Records ([`Bead122`](lean/Bead122_Rankin_Universal_AndreBost.lean), [`Bead129`](lean/Bead129_FreudFloor2e_AdviceKCopy_RankinDelta78.lean), `P8-A`, `P11-C`):** $\mu_{\max}(\wedge^2 U_5) \le p_{U_5}(2) + 0.15335$ (`> 8.10x` vs.\ GR), $\mu_{\max}(\wedge^2 U_6) \le p_{U_6}(2) + 0.29706$ (`29/31` HN exact), $\mu_{\max}(\wedge^2 U_7) \le p_{U_7}(2) + 0.43213$ ($\gamma_8 = 2, \gamma_{10} < 2.374$, `2.875x` vs.\ GR), $\mu_{\max}(\wedge^2 U_8) \le p_{U_8}(2) + 0.53168$ ($\gamma_{14} \approx 2.896$, `2.337x` vs.\ GR), Bost $2 \times 5 \le 0.05199$ (now `0` via `Bead135`), and Bost $3 \times 4 \le 0.10299$ (now `0` via `Bead137`).

3. **Deconstructing Part 3 Lean Formalization Slack & Downstream `QL/P01` Cascade ([`Bead117_Part3_WeylSlack.lean`](lean/Bead117_Part3_WeylSlack.lean), [`Bead119_Downstream_TheoremA.lean`](lean/Bead119_Downstream_TheoremA.lean), [`Bead124_P03_AdviceBarrier_And_P01Rank4.lean`](lean/Bead124_P03_AdviceBarrier_And_P01Rank4.lean), `P5-B`, `P6-B`, `P9-B`):**
   - Audits `formal-math/lattices/proof/QL/P01/` (`Constants.lean`, `Boot/Params.lean`, `Boot/Slack.lean`, `Shape/Alpha.lean`, `Claims/SharpFirst.lean`, `Text/Abstract.lean`, `Exact/Numbers.lean`, `Approx/Output.lean`, `Square/Root.lean`, `Minimal/Secret.lean`, `KEM/Family.lean`).
   - Decoupling `B = 1,376` from `cQ` and eliminating `166` redundant $2^5 \le \Delta$ trades drops `CM = 27,700,000` to `122,558` (`226.02x`), `28,112` (`985.34x`), and `1,408` asymptotically on the `cQ` branch (`19,673.3x`), cascading quadratically through `CD`, `CR`, `CA` to compress `dimExp(256, 4)` from `194.02B -> 9.89M` and collapse the `unitsA^{33}` exponent by **`3.847e8x`** (`Bead119`).
   - Decomposes `Square/Root.lean`'s `Cz = 6` (`Cz: 6 -> 5` drops `CM` to `21,047,545`); lowers `root_le` (`4096 -> 163.00 / 168`); lifts `Shape/Alpha.lean` ($m^{1/4} \to m^{1/2}$); exposes `144*pi = 452.39x` scalar slack; cuts `Abstract.lean` `576 -> 256` and universally separates `2 D^4 (lg n)^2 + 2 D^8 < D^8 (lg n)^2` (`78.05x` at $D=4, a=20$; `412.84x` at $D=10, a=30$, `Bead124`).

4. **Constructive `[LRR26]` Crossovers, `KEM/Family`, `KEM/Laws`, `Potential`, & Hybrid Double-Contour `130 -> 5.50` (+1.17% of `2e`) ([`Bead109`](lean/Bead109_LRR26_GapSVP.lean), [`Bead113`](lean/Bead113_P04_FullSharp.lean), [`Bead121`](lean/Bead121_KEM_LRR26_Bridge.lean), [`Bead123`](lean/Bead123_RS24_LRR26_130Collapse.lean), [`Bead126`](lean/Bead126_P03_Blaschke_P04_Wallis32.lean), [`Bead128`](lean/Bead128_MehlerHermite_LRR26_Sub10Collapse.lean), [`Bead129`](lean/Bead129_FreudFloor2e_AdviceKCopy_RankinDelta78.lean), [`Bead130`](lean/Bead130_DoubleContour_Sub7_2eLowerBound.lean), [`Bead131`](lean/Bead131_Cyclic_Prop74_TraceWall_And_C7Cascade.lean), [`Bead132`](lean/Bead132_DoubleContour_C6_And_575_All9NIST.lean), [`Bead134`](lean/Bead134_Hybrid550_And_KEMLaws_PotentialWall.lean), `P3-C`, `P7-B`, `P8-B`, `P9-C`, `P11-A..B`, `P12-A..C`, `P13-A`, `P14-A`):**
   - Replacing `[RSD24]` ($\ln n$) with `[LRR26]` ($\sqrt{\ln n}$) drops Paper 4 `Corollary 1.4(a)` $k=4$ crossover against $\tilde{O}(n^{1.5})$ from $2.41 \times 10^7$ to `93` (`n = 128`), and pulls `Corollary 1.4(b)` optimal-$k^*(n)$ crossover $46.9\times$ down from `n = 399,000` (`[RSD24]`) to **`n = 8,500`** (`[LRR26]`), with all-$k$ separation at `n = 2^{16}`.
   - Wiring `RS24.rhoSet_div_le` ($t_{\mathrm{LRR}} = \sqrt{130\ln(n+1)}$) drops `KEM/Family` $a_0 \to 17..20$, Wallis + shells lower `130 -> 32`, and Phase XI Mehler–Hermite + universal symmetric binomial $\binom{n+d}{d} 2^d \le (d+1)(n+1)^d$ drops `130 -> 10 / 9`.
   - **Phases XII–XIV Double-Contour Cauchy Saddle, Hybrid `5.50`, `KEM/Laws`, & `2e` Wall (`Bead130`–`Bead132`, `Bead134`, `phase12_frontiers.py`, `phase13_frontiers.py`, `phase14_frontiers.py`):** Bypassing Mehler's $\sim 33\times$ prefactor via direct contour integration on $G_Y(z) = e^{-\tau_0^2/2}\exp(i Y z/\tau_0 + z^2/2)$ certifies:
     - **Closed-form Parseval–CS `C_LRR = 8`** ($C'=25, \mathrm{err}^2 \le 0.634435 < 2/3, \mathrm{mult}=3$, `b=501/500`, `16.25x` vs `130`),
     - **Taylor-bracket Double-Contour `C_LRR = 7`** ($C'=21, \alpha=28/25$, $M=64 \implies \mathrm{err}^2 \le 0.4869 < 1/2$, `mult=2`, all-$i$ `d_i >= i + 21` shell sum `3.95e-5 < 0.5`, `18.57x` vs `130`),
     - **Uniform-over-Shell-Band Critical Integer `C' = 18 = \lceil 2\pi e \rceil` (`Bead132`):** With $K = 48$ greedy dyadic intervals (`S = 10^5`, $\alpha = 1051/1000$, uniform across all $q \in [q_{\min}, q_0]$), `err^2 <= 0.983454 < 66/67` (`mult = 67`), certifying **integer `C_LRR = 6`** (`b=51/50`, gap-free shell sum `< 1/48 << 0.5`, `21.67x`) and **rational `C_LRR = 23/4 = 5.75`** (`b=1001/1000`, `22.61x`), driving **all `9/9`** NIST `KEM/Family` sets into $a_0 \le 8$.
     - **Phase XIV Hybrid Parseval–Poisson + Double-Contour `C_LRR = 11/2 = 5.50` (`Bead134`):** Removes `C'=18` via rational $C' = 431/25 = 17.24$, `b = 2001/2000`, finite fixed-point Poisson lower bound across $17 \le d \le 639$ ($\min\mathrm{CDF} = 0.476245 > 1/4$) + $K=40$ asymptotic Double-Contour for $D \ge 640$ ($\alpha = 1009/1000$, $\kappa(q_0) = 0.99999663$, $\kappa^{640} = 0.997849$, `err^2 = 0.919092 < 15/16`, `mult = 16`, gap-free 10-block sum `0.336152`, convergent `0.219476`), reaching **`C_LRR = 11/2 = 5.50`** (**`23.64x`** below `130`, **`+1.167%` (`1.0117x`)** above our exact Parseval–Poisson Gaussian floor **`2e = 5.4366`**)! `KEM/Family` drops to $a_0 \in \{1..7\}$ (`ML-DSA-87` $a_0 = 4$), Paper 4 `Par.lead` hits **`8`** (`25x` cut, unbeatable at `2e`), `Side.lean:95` drops `31 -> 3.4675 / 2.3652`, `KEM/Laws.lean` exact per-family `xi <= 1/2` thresholds lie at $a_{\min} = 11..16$ (and **`ML-DSA-87` clears `prob_not_oneSmall_le` at standard `n=256` with `0.288589^256 < 2^{-256}`** without `bound_le_xi_pow`'s $d \le m$ weakening!), and `Potential.lean:45-65` is proved optimal (`0%` constant slack at $u=\sqrt{e}$; 1D Gaussian damping $\mu_{\tau/2} = \frac{2\tau^2}{1+2\tau} < \tau$ blocked in $n$-D by isotropic $\beta=O(1/n)$).

5. **Problem 23.2 Classical Query Lower Bound & PQC Barrier Audit ([`Bead114_Prob232_BlackBox.lean`](lean/Bead114_Prob232_BlackBox.lean), `108/108` Phase I Beads):**
   - Proves unconditionally via pairwise disjoint $(\lambda_1/2)$-balls that $\mathrm{Vol}(B_n(\alpha\lambda_1(X^*)))/\det(X^*) \le (2\alpha)^n$ (and KL packing $2^{-0.599 n + o(n)}(2\alpha)^n$), forcing $Q = \Omega((2\alpha)^{-n})$ classical queries (`n=128, alpha=2/5`: $Q=2^{32} \implies < 2^{-8}$, KL $Q=2^{64} \implies < 2^{-32}$).
   - Quantifies why ML-KEM (`FIPS 203`), ML-DSA (`FIPS 204`: Prop 12.7 explosion `476.548 > 1` needing $n > 558.9$; $\Phi_{kn} q^{d/k} > q$), Falcon (`5.5%` Cor 13.8 coverage), and NTRU Prime ($p \in \{7,11,13\}$) remain unbroken.

6. **Forensic Audit of Papers 2–3 & Arbitrary-$k$ Advice Barriers ([`Bead124`](lean/Bead124_P03_AdviceBarrier_And_P01Rank4.lean), [`Bead125`](lean/Bead125_P02_TheoremAB_Remark311_Slack.lean), [`Bead126`](lean/Bead126_P03_Blaschke_P04_Wallis32.lean), [`Bead129`](lean/Bead129_FreudFloor2e_AdviceKCopy_RankinDelta78.lean), `phase9_p02_p03_p04_audit.py`, `P9-A..B`, `P11-C`):**
   - **Paper 2 (`QL/P02/`):** Proves `dilation(n) = 2^{14n}` > `6400 n^3` for all $n \ge 1$, inflating `cAll` (`nZero=1000`) above **$2^{28,000,021}$** (`8.43M` digits) vs. $2^{30} < 2^{32}$ at $n=1$; cuts `cPair` $4\times$ ($2^{18} \to 2^{16}$), Cor 9.1 $2C+2c+8 \to C+2c+6$, and Rem 3.11 $5.1\times$–$6.9\times$ (`13.0x`–`14.44x` inside the radical at `C=10, 9`).
   - **Paper 3 (`QL/P03/`):** Proves **arbitrary $k \ge 1$** static advice non-amplification via Bernoulli's induction (`1 - (1-p)^k <= k*p`) and Helstrom $\le\sqrt{1-(1-2p)^{2k}}$ vs. coherent Grover $\sin^2((2k+1)\theta)$ (`8.76x..16.24x` for $k=1..5$ at $p=0.01$; `38.17x` at $k=10, p=10^{-3}$); tightens `FineJ` $70^2 \to 30^2$ (`5.44x`), `mbar` $40 \to 12\,n\ell$, Theorem 5.1 $\to\sqrt{32\ln(r+1)}$, and decouples `normA` (`78`) from `callsA` ($10^{16}$) stripping `1.2821e15x` bloat in `cLv` and `cB` ($2.2528\times 10^{27} \to 1.7572\times 10^{12}$).

---

## Repository Structure

```text
mala-research/
├── run_mala.py                  # Phase I: 108-bead suite across Chapters 1–9 (108/108 PASS in 108.944s)
├── phase2_deep_probes.py        # Phase II: Extremal Andre/Bost, Prop 3.8 decomposition, [LRR26], BKZ Pareto
├── phase3_breakthroughs.py      # Phase III: Rank-4/All-dim Andre, Prop 7.4+7.5 R, Cor 1.4(b), Prob 23.2, 10 Lean runs
├── phase5_frontiers.py          # Phase V: delta=5 Plucker, Bost 2x3, k=3,4 obstructions, Part 3 slack, 12 Lean runs
├── phase6_breakthroughs.py      # Phase VI: All-15 HN shapes, Vedic frames, Sym^3/plethysms, Theorem A cascade, 14 Lean runs
├── phase7_frontiers.py          # Phase VII: W_min dichotomy, skewed HN, A5/D5 SL_5(R), KEM [LRR26] bridge, 16 Lean runs
├── phase8_frontiers.py          # Phase VIII: Continuous Rankin/Hermite delta=5,6, Bost 2x5/3x4, 130->33 RS24 collapse, 18 Lean runs
├── phase9_p02_p03_p04_audit.py  # Phase IX audit: Paper 2, Paper 3, Par.lean, Density.lean forensics (19 Lean runs)
├── phase9_frontiers.py          # Phase IX frontiers: Wallis 130->32, 4e^2 wall, Papers 2-3 slacks, 21 Lean runs
├── phase10_bost2x5_git.py       # Phase X: Bost 2x5 singular-pencil closure, Double-Abel, Sym^5 plethysm, Bead127
├── phase11_frontiers.py         # Phase XI: Mehler-Hermite C_LRR=9..10, Freud 2e, all-k advice, delta=7..8, 24 Lean runs
├── phase12_frontiers.py         # Phase XII: Double-Contour C_LRR=8,7, 2e floor, Bost SL_2 disc, Prop 7.4 wall, 26 Lean runs
├── phase13_frontiers.py         # Phase XIII: Uniform-Band C_LRR=6 & 5.75, 9/9 NIST crossover, Bost |Delta|>=3, 28 Lean runs
├── phase14_frontiers.py         # Phase XIV: Hybrid C_LRR=5.50 (+1.17% of 2e), KEM/Laws & Potential audits, Specht Bost 2x5=0, 30 Lean runs
├── phase15_frontiers.py         # Phase XV: k=5 split-126 J_4, universal all-a 3-row Specht Bost 3x4=0, ML-DSA-87 J>=97 wall, 32 Lean runs
├── phase16_j4_grassmann.py      # Phase XVI: J_4 Grassmannian 8000->80, W_C5 Hessian, Klein 5D Luna slice, 520-opt, 2,357 int/Z[i], 33 Lean runs
├── phase17_j4_klein_universal.py # Phase XVII: Spec Z Jacobians, mod-625 IFT, universal (J_4, F_12) in Z, Klein syzygy & (5/27)^5 bound, 34 Lean runs
├── requirements.txt             # Python dependencies (numpy, scipy; optional fpylll)
├── mala/                        # Modular probe implementations (ch1..ch9, common.py, meru_synthesis.py)
├── lean/                        # 34 standalone Mathlib-free Lean v4.34.1 certificates (0 sorry, 0 warnings)
│   ├── Bead105_Minkowski4.lean
│   ├── Bead106_Parallelogram.lean
│   ├── Bead107_Remark64.lean
│   ├── Bead109_LRR26_GapSVP.lean
│   ├── Bead110_Prop38_TightKappa.lean
│   ├── Bead111_AndreRank4.lean
│   ├── Bead112_Prop74_TightR.lean
│   ├── Bead113_P04_FullSharp.lean
│   ├── Bead114_Prob232_BlackBox.lean
│   ├── Bead115_AndreAllDimK1.lean
│   ├── Bead116_Delta5_Plucker.lean
│   ├── Bead117_Part3_WeylSlack.lean
│   ├── Bead118_Delta5_All15HN_Frames.lean
│   ├── Bead119_Downstream_TheoremA.lean
│   ├── Bead120_Delta5_K4_Dichotomy.lean
│   ├── Bead121_KEM_LRR26_Bridge.lean
│   ├── Bead122_Rankin_Universal_AndreBost.lean
│   ├── Bead123_RS24_LRR26_130Collapse.lean
│   ├── Bead124_P03_AdviceBarrier_And_P01Rank4.lean
│   ├── Bead125_P02_TheoremAB_Remark311_Slack.lean
│   ├── Bead126_P03_Blaschke_P04_Wallis32.lean
│   ├── Bead127_Bost2x5_SingularPencil_DoubleAbel.lean
│   ├── Bead128_MehlerHermite_LRR26_Sub10Collapse.lean
│   ├── Bead129_FreudFloor2e_AdviceKCopy_RankinDelta78.lean
│   ├── Bead130_DoubleContour_Sub7_2eLowerBound.lean
│   ├── Bead131_Cyclic_Prop74_TraceWall_And_C7Cascade.lean
│   ├── Bead132_DoubleContour_C6_And_575_All9NIST.lean
│   ├── Bead133_Bost2x5_MinDisc3_And_Prop74Breakdown.lean
│   ├── Bead134_Hybrid550_And_KEMLaws_PotentialWall.lean
│   ├── Bead135_SpechtLattice_Arakelov_Bost2x5_And_Andre.lean
│   ├── Bead136_Delta5_K5_Split126_Q5_And_J4.lean
│   ├── Bead137_Specht3Row_Bost3x4_And_MLDSA87Wall.lean
│   ├── Bead138_Delta5_K5_J4_GrassmannSharp.lean
│   └── Bead139_Delta5_K5_UniversalIntegrality_And_KleinSyzygy.lean
├── results/                     # Machine-readable JSON logs (ch1..ch9, meru_synthesis, phase2..phase17, phase9_forensics)
├── paper/
│   ├── bob_lattice_audit.tex    # arXiv-ready LaTeX manuscript (0 warnings under Tectonic)
│   ├── bob_lattice_audit.pdf    # Compiled PDF (Tectonic)
│   ├── bob_lattice_audit.bbl    # Generated bibliography for arXiv source upload
│   ├── references.bib           # BibTeX bibliography
│   └── arxiv_submission.md      # arXiv abstract, metadata, and submission checklist
├── MALA_REPORT.md               # Phase I 108-bead detailed report
└── PHASE2_REPORT.md             # Phase II summary & P2-E BKZ Pareto guardrail
```

---

## Quick Reproduction

Requirements: Python 3.13 (`numpy`, `scipy`, optional `fpylll` for `mala/` BKZ tests), standalone Lean `v4.34.1` (no Mathlib build needed).

```bash
cd mala-research

# 1. Verify all 34 standalone Lean v4.34.1 certificates (86.90s total elapsed, <= 1,053.3 MB peak RSS)
for f in lean/Bead*.lean; do lean "$f"; done

# 2. Run the 108-bead Phase I suite (~109s on MacBook)
python3.13 run_mala.py --all

# 3. Run Phase II deep probes & BKZ Pareto audit (~7s)
python3.13 phase2_deep_probes.py

# 4. Run Phase III breakthrough verifications (~33.4s)
python3.13 phase3_breakthroughs.py

# 5. Run Phase V Plucker, Part 3 slack, & 12-cert Lean suite (~8.3s)
python3.13 phase5_frontiers.py

# 6. Run Phase VI frame conservation, plethysm, Theorem A cascade (~43.7s)
python3.13 phase6_breakthroughs.py

# 7. Run Phase VII k=4 dichotomy, [LRR26]->KEM bridge, & 16-cert Lean verification (~18.9s)
python3.13 phase7_frontiers.py

# 8. Run Phase VIII continuous Rankin/Bost, 130->33 RS24 collapse, & 18-cert Lean verification
python3.13 phase8_frontiers.py

# 9. Run Phase IX upstream Paper 2/3/4 forensics & 21-cert Lean verification (~10.2s)
python3.13 phase9_p02_p03_p04_audit.py
python3.13 phase9_frontiers.py

# 10. Run Phase X Bost 2x5 singular-pencil, Double-Abel, Sym^5 plethysm, & Bead127 verification
python3.13 phase10_bost2x5_git.py

# 11. Run Phase XI Mehler-Hermite sub-10 collapse, Freud 2e, 4-paper cascade, & 24 Lean certs
python3.13 phase11_frontiers.py

# 12. Run Phase XII Double-Contour C_LRR=8/7, 2e floor, Bost SL_2 disc, Prop 7.4 wall, & 26 Lean certs
python3.13 phase12_frontiers.py

# 13. Run Phase XIII Uniform-Band C_LRR=6 & 5.75, 9/9 NIST crossover, Bost |Delta|>=3, Shape.lean audit, & 28 Lean certs
python3.13 phase13_frontiers.py

# 14. Run Phase XIV Hybrid C_LRR=5.50 (+1.17% of 2e), KEM/Laws & Potential audits, Specht Bost 2x5 closure, & 30 Lean certs
python3.13 phase14_frontiers.py

# 15. Run Phase XV k=5 J_4 invariant, all-a 3-row Specht Bost 3x4 closure, ML-DSA-87 J>=97 wall, & 32 Lean certs
python3.13 phase15_frontiers.py

# 16. Run Phase XVI J_4 Grassmannian audit (520-opt, 2,357 int/Z[i], Klein Luna slice) & 33 Lean certs (47.42s Lean suite)
python3.13 phase16_j4_grassmann.py

# 17. Run Phase XVII universal Spec Z integrality, mod-625 IFT, Klein syzygy & (5/27)^5 sharp F_12 audit & all 34 Lean certs (86.90s Lean suite)
python3.13 phase17_j4_klein_universal.py
```

---

## Standalone Lean `v4.34.1` Certificates (`0` `sorry`, `0` Warnings)

| Module | Theorems Verified | Non-empty Lines | Peak RSS |
|---|---:|---:|---:|
| [`Bead105_Minkowski4.lean`](lean/Bead105_Minkowski4.lean) | Paper 1 Prop 2.1 level-4 injectivity & Z² model | 130 | 419.6 MB |
| [`Bead106_Parallelogram.lean`](lean/Bead106_Parallelogram.lean) | Lemma 10.10(a) parallelogram rule & Z³ Lagrange contraction | 95 | 416.7 MB |
| [`Bead107_Remark64.lean`](lean/Bead107_Remark64.lean) | Paper 4 Remark 6.4 exact rank-2 row-decoupling Frobenius bound | 177 | 423.2 MB |
| [`Bead109_LRR26_GapSVP.lean`](lean/Bead109_LRR26_GapSVP.lean) | Cor 1.4(a)/(b) `[LRR26]` factor laws & `n=128` (`k=4`), `2^20` (`k=3`) witnesses | 70 | 399.3 MB |
| [`Bead110_Prop38_TightKappa.lean`](lean/Bead110_Prop38_TightKappa.lean) | Subgaussian–Poisson `< (2/3) d R` cutoff & `m=1024` `>= 2^160` copy gain | 57 | 402.8 MB |
| [`Bead111_AndreRank4.lean`](lean/Bead111_AndreRank4.lean) | Hodge `(3,3)` split, Bost `2x2` bound, `2x2` PSD `det(A+B) >= |det(A-B)|`, concavity | 215 | 433.9 MB |
| [`Bead112_Prop74_TightR.lean`](lean/Bead112_Prop74_TightR.lean) | Cond (7.1) subsumption, `c=2.1` Prop 7.5 contraction, `m=1024` `>= 500x` R gain | 59 | 403.2 MB |
| [`Bead113_P04_FullSharp.lean`](lean/Bead113_P04_FullSharp.lean) | Cor 1.4(b) `n=2^16` all-`k` `[RSD24]` failure vs `[LRR26]` `k=14` speedup & Bost Remark 7.17 | 52 | 405.4 MB |
| [`Bead114_Prob232_BlackBox.lean`](lean/Bead114_Prob232_BlackBox.lean) | Problem 23.2 disjoint-ball `(2*alpha)^n` scaling, query union bound, `n=128` `Q=2^32`/`2^64` proofs | 48 | 397.3 MB |
| [`Bead115_AndreAllDimK1.lean`](lean/Bead115_AndreAllDimK1.lean) | Arbitrary-rank polygon concavity `2*p_U(k) <= k*p_U(2)`, `delta=5 k=9` duality, `am_gm_2..4` | 234 | 446.2 MB |
| [`Bead116_Delta5_Plucker.lean`](lean/Bead116_Delta5_Plucker.lean) | `delta=5` Plücker 2D/3D invariants (`det = 4(det M)^2`), Klein `k=2..4`, `k=2->8` duality, cubic `27a^2b <= 4(a+b)^3` | 357 | 534.4 MB |
| [`Bead117_Part3_WeylSlack.lean`](lean/Bead117_Part3_WeylSlack.lean) | `Constants.lean` `Delta^8`, `Boot` `CM` decoupling, `root_le >= 168 / 68`, `eStar = 8t+16`, `SharpFirst` / `Abstract` slack | 390 | 435.1 MB |
| [`Bead118_Delta5_All15HN_Frames.lean`](lean/Bead118_Delta5_All15HN_Frames.lean) | All-15 HN compositions (`[BC13]` + `Bead111`), Vedic frames (`3G`/`2G`), `beta`-plane `k=4` zero-error, `6||P_W||^2` in Z (`11 > 6`) | 184 | 430.2 MB |
| [`Bead119_Downstream_TheoremA.lean`](lean/Bead119_Downstream_TheoremA.lean) | Published `CD/CR/CA`, `Cz=5` cascade, `unitsA` quadratic collapse (`3.85e8x`), `Abstract` `576->256`, `Secret` `D^8->D^4`, `KEM` `a0>=29` | 153 | 412.1 MB |
| [`Bead120_Delta5_K4_Dichotomy.lean`](lean/Bead120_Delta5_K4_Dichotomy.lean) | Complete `k=4` $P_W \equiv 0$ dichotomy + Galois uniqueness, $W_{\min}$ exact `1/6` Bombieri floor, $6^5 < 12^4$ ($>5\times$ vs GR), `H4` / `alpha3` / `beta` cubics | 182 | 935.5 MB |
| [`Bead121_KEM_LRR26_Bridge.lean`](lean/Bead121_KEM_LRR26_Bridge.lean) | `[LRR26]` $\to$ `KEM/Family.lean` (`a0: 29..30 -> 17..20`), `a >= 16` tail match, `n=256` failure proof, `Minimal d=m=1` $64\times$ prime $q$ drop | 114 | 403.4 MB |
| [`Bead122_Rankin_Universal_AndreBost.lean`](lean/Bead122_Rankin_Universal_AndreBost.lean) | Universal continuous `delta=5,6` Rankin–Hermite bounds (`3^5<2^8`, `2^10<3^7`), `29/31` HN exact, Bost `2x5` (`6.667x`) & `3x4` (`>5.2x`) | 79 | 421.9 MB |
| [`Bead123_RS24_LRR26_130Collapse.lean`](lean/Bead123_RS24_LRR26_130Collapse.lean) | `Approximation` `100->94` & geometric shell `b=51/50` collapse `130->33`, all `i<=35` & `i>=36` induction, `KEM` `a0<=15`, `Minimal` `1024x` `q` drop | 110 | 416.1 MB |
| [`Bead124_P03_AdviceBarrier_And_P01Rank4.lean`](lean/Bead124_P03_AdviceBarrier_And_P01Rank4.lean) | 1-copy equivariant advice ceiling `p` vs Helstrom & Grover `p(3-4p)^2`, universal `2D^4 a^2 + 2D^8 < D^8 a^2` (`D>=2,a>=2`) | 136 | 413.0 MB |
| [`Bead125_P02_TheoremAB_Remark311_Slack.lean`](lean/Bead125_P02_TheoremAB_Remark311_Slack.lean) | Paper 2 `2^{14n} > 6400 n^3`, `cAll > 2^{28M}` (`nZero=1000`), `cPair` `2^18->2^16`, Cor 9.1 `2C+2c+8 -> C+2c+6` | 206 | 419.3 MB |
| [`Bead126_P03_Blaschke_P04_Wallis32.lean`](lean/Bead126_P03_Blaschke_P04_Wallis32.lean) | All-`p` Wallis `(2p+1)((2p)!)^2 <= 16^p (p!)^4`, `91 -> C=32`, Paper 3 Blaschke `K=30`, `Thm 5.1`, `cB` `1.28e15x`, Paper 4 `2^35->2^14` | 148 | 423.4 MB |
| [`Bead127_Bost2x5_SingularPencil_DoubleAbel.lean`](lean/Bead127_Bost2x5_SingularPencil_DoubleAbel.lean) | Arbitrary-length Double-Abel summation, Bost `2x5` Kronecker cancellation `=5`, `SL_2`-line & `2xn` block safety, Cauchy `6+96+150=252`, `delta=5` GIT | 129 | 420.2 MB |
| [`Bead128_MehlerHermite_LRR26_Sub10Collapse.lean`](lean/Bead128_MehlerHermite_LRR26_Sub10Collapse.lean) | All-`n,d` symmetric binomial bound, Mehler–Chernoff (`C'=31 -> C_LRR=10`), `ML-DSA` `n<=256` crossover on `LargeModulus`, `Minimal` `16,384x`, `Par.lead` `200->14/13` | 198 | 435.9 MB |
| [`Bead129_FreudFloor2e_AdviceKCopy_RankinDelta78.lean`](lean/Bead129_FreudFloor2e_AdviceKCopy_RankinDelta78.lean) | Freud `4e^2 -> 2e` floor shift, all-`k` Bernoulli advice induction & Grover witnesses, Bost `3x4` Double-Abel safety, continuous `delta=7` (`gamma_10 < 2.374`) | 102 | 406.9 MB |
| [`Bead130_DoubleContour_Sub7_2eLowerBound.lean`](lean/Bead130_DoubleContour_Sub7_2eLowerBound.lean) | Parseval–CS `C_LRR=8` (`< 2/3`), Taylor-bracket Double-Contour `M=64` (`< 1/2`, `C_LRR=7`), universal `d_i >= i+21`, `2*e` floor, Bost `2x5` quintic discriminant (`3125/16`, `16875/16`) | 208 | 545.8 MB |
| [`Bead131_Cyclic_Prop74_TraceWall_And_C7Cascade.lean`](lean/Bead131_Cyclic_Prop74_TraceWall_And_C7Cascade.lean) | `Prop 7.3-7.5` `A = s^{-2} I_m` trace wall (`2ms^2 >= m^2/pi`), Klein `Classical.lean:125-128` `1223x` vs `Bead112`, `C=8/7` `KEM` `8/9` `n=256`, `Minimal` `2^14`, `Par.lead` `200->10`, `Side` `31->3`, `Ok.pow_le_n` `2^35->2^12` | 128 | 404.3 MB |
| [`Bead132_DoubleContour_C6_And_575_All9NIST.lean`](lean/Bead132_DoubleContour_C6_And_575_All9NIST.lean) | Uniform-band `C'=18` (`err^2 < 66/67`, `mult=67`), `C_LRR = 6` (`b=51/50`, `d_i >= i/2 + 18`), `C_LRR = 23/4 = 5.75` (`1.0577x` of `2e`), **`9/9` All-NIST `n=256` `LargeModulus` pass** (`ML-DSA-65` `a_0=1`), `Par.lead` `200->9/8`, `Ok.pow_le_n` radical wall | 397 | 1,053.3 MB |
| [`Bead133_Bost2x5_MinDisc3_And_Prop74Breakdown.lean`](lean/Bead133_Bost2x5_MinDisc3_And_Prop74Breakdown.lean) | Stickelberger + `P^1(F_2)` + Minkowski `min |Delta(P)| = 3` (`P_3`, `W_3`, upgrading semistability-free floor to `2/(5*sqrt(3)) = 0.23094`), repeated-root `s^6->0` wall, Paper 1 `Shape.lean:62-75` step-by-step bloat | 133 | 432.0 MB |
| [`Bead134_Hybrid550_And_KEMLaws_PotentialWall.lean`](lean/Bead134_Hybrid550_And_KEMLaws_PotentialWall.lean) | Hybrid `C'=431/25` (`17<=d<=639` Poisson `> 1/4`, `D>=640` `K=40` DC `< 15/16`, gap-free 10-block + doubling) $\to$ **`C_LRR = 11/2 = 5.50`** (`+1.17%` of `2e`), `Paper 4` `Par.lead=8` / `Side=3.47/2.37`, `KEM/Laws` exact `a_min=11..16` & `ML-DSA-87` `n=256` pass, `Potential.lean:47` `0%` slack + 1D vs `n`-D `2e` wall | 461 | 939.5 MB |
| [`Bead135_SpechtLattice_Arakelov_Bost2x5_And_Andre.lean`](lean/Bead135_SpechtLattice_Arakelov_Bost2x5_And_Andre.lean) | All-$a$ DGG/Catalan induction & 3-line $O(1/\sqrt{a})\to 0$ closure of **Bost `2x5` `0.05199` gap** (`a=260` exact / `a=1152,K=19` `1146/23040=0.04974`), `a=1..4` Gram dets `2, 12, 5184, 8358844170240`, 3-row `S^{(a,a,a)}_Z` `6`, `11943936`, Andr\'e `0.3466 < 0.4321` vs Brauer `Q=6` & `(Wedge^2 Z^5)^{\otimes 5}` `det=180^6*500` | 366 | 461.9 MB |
| [`Bead136_Delta5_K5_Split126_Q5_And_J4.lean`](lean/Bead136_Delta5_K5_Split126_Q5_And_J4.lean) | `C_3` splitting `252 = 126 + 126` (`D_5 = 10`, $SO(5)$ `20+70+162`), Pl\"ucker degree-4 vanishing of `Q_5`/`M_pq`, universal $K_5$ graph weight (`<= 6`) & skew-Cartan (`<= 10`), degree-4 `J_4` (`\|J_4\| <= (275/4)\|w\|^4`, `12` $C_5$ units), Andr\'e $k=5$ margin `0.2115 < (7/20) ln 2 < (1/2) ln 2` | 205 | 508.4 MB |
| [`Bead137_Specht3Row_Bost3x4_And_MLDSA87Wall.lean`](lean/Bead137_Specht3Row_Bost3x4_And_MLDSA87Wall.lean) | Reflected ring normalizer (`bExpr_eq_of_norm`), all-$a$ 3-row Specht `N(u+k,k) >= 240` SOS+pos witness, inductive truncation + `c_k <= 8k` polynomial certificate (`40320`), `Bost 3x4` zero-error closure (`a=2400`: `61/620 < 1/10 < eps_34`), `ML-DSA-87` $n=256$ `FirstTerm` collapse vs `J >= 97` (`2^{9604}`) wall & `RSA-2048` contrast | 635 | 496.5 MB |
| [`Bead138_Delta5_K5_J4_GrassmannSharp.lean`](lean/Bead138_Delta5_K5_J4_GrassmannSharp.lean) | Reflected `(t, t^2-1)` SOS proof of `\|H_icos(t^5)\| <= (1+t^2)^{10}`, exact $25\times 25$ $W_{C_5}$ Hessian (`(-8)^{10}, (-4)^5, 0^{10}`), exhaustive 252-plane `K_5` check + `8000->80` collapse, $5$-var AM--GM + equianharmonic $j=0$ discriminant `50^2*5`, conditional André $k=5$ zero-error closure | 820 | 628.6 MB |
| [`Bead139_Delta5_K5_UniversalIntegrality_And_KleinSyzygy.lean`](lean/Bead139_Delta5_K5_UniversalIntegrality_And_KleinSyzygy.lean) | First-principles Laplace reduction (`detList`), 3 exact `25x25` chart Jacobians (`-73205, -29282, -260642`, `gcd=1`, `(-29282)*457 == 1 mod 625`), `W(u,1,1,1,1)` mod-2 parity + universal `80 | val80` & `76250 | (10 J_4^3 + c_3)`, Klein syzygy `H_20^3 - 1728 F_12 = T_30^2`, `R_4 | H_20(t^5)`, reflected SOS + AM--GM sharp `(5/27)^5` $F_{12}$ Luna bound, `{J_4=0, F_12 != 0} => |F_12|>=1 (<= -3 if T_30^2 >= 0), det G_W >= 5` | 2,003 | 703.3 MB |
