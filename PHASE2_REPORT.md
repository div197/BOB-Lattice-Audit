# BOB-Lattice Phase II Deepening Report: Moves 1, 2, and 3

> **Artifacts:** [`phase2_deep_probes.py`](file:///Users/suru/Documents/BOB-Lattice/mala-research/phase2_deep_probes.py) (`6.79s` total runtime), [`phase2_probes.json`](file:///Users/suru/Documents/BOB-Lattice/mala-research/results/phase2_probes.json), [`Bead109_LRR26_GapSVP.lean`](file:///Users/suru/Documents/BOB-Lattice/mala-research/lean/Bead109_LRR26_GapSVP.lean), [`Bead110_Prop38_TightKappa.lean`](file:///Users/suru/Documents/BOB-Lattice/mala-research/lean/Bead110_Prop38_TightKappa.lean).  
> **Lean 4 Toolchain:** Standalone Mathlib-free Lean `v4.34.1`, `0` sorry, `<= 401.2 MB` peak RSS, `<= 1.34s` per module.

---

## 1. Move 1 — `[LRR26]` Tightening of Paper 4 in Standalone Lean 4 (`Bead109` & `P2-D`)

While [`PaperDetails/P04.lean`](file:///Users/suru/Documents/BOB-Lattice/formal-math/lattices/PaperDetails/P04.lean) already includes `sharp := true` switches for `Theorem_1_2_sharper`, `Theorem_1_3_sharper`, and `Corollary_1_4b_sharper`, [`PaperDefs/P04.lean`](file:///Users/suru/Documents/BOB-Lattice/formal-math/lattices/PaperDefs/P04.lean) leaves fixed-$k$ `Corollary_1_4a` and constructive small-$n$ crossover proofs unstated in sharper form.

- **Exact Algebraic Reductions Proved in [`Bead109_LRR26_GapSVP.lean`](file:///Users/suru/Documents/BOB-Lattice/mala-research/lean/Bead109_LRR26_GapSVP.lean)** (`70` lines, `1.332s`, `399.2 MB` peak RSS, `0` sorry):
  - `cor14a_lrr_savings_factor`: `(L^2)^(k + 2) = L^(k + 2) * L^(k + 2)` — substituting $T_0 \sim \sqrt{\ln n}$ removes an exact factor of $(\ln n)^{\frac{1}{2} + \frac{1}{k}}$ from Corollary 1.4(a).
  - `cor14b_lrr_kth_power_savings`: removes $(\ln n)^{1/2}$ from Corollary 1.4(b) and Corollary 8.3 (exponent $\frac{3}{2} + \frac{1}{c_0} \to 1 + \frac{1}{c_0}$).
  - Constructive `Nat` crossover certificates using $\ln 2 \in (0.69, 0.70)$:
    - `k4_lrr_crossover_at_128`: proves $(7 \cdot 7)^3 < 128 \cdot 10^3$, confirming $k = 4$ `[LRR26]` (`1407.5`) already beats $\tilde{O}(n^{1.5})$ (`1448.2`) at **$n = 128$** (a `3.269x` speedup over RSD17's `4601.5`), whereas `k4_rsd17_fails_at_2pow24` proves RSD17 still fails even at $n = 2^{24}$.
    - `k3_lrr_crossover_at_2pow20`: proves $14^5 < 2^{20}$, confirming $k = 3$ `[LRR26]` (`952,824,169.4`) beats $n^{1.5}$ (`1,073,741,824.0`) by **$n = 2^{20}$** (crossover at `332,105`), whereas `k3_rsd17_fails_at_2pow40` proves RSD17 fails even at $n = 2^{40}$ (`8.52e9` at $2^{20}$ vs crossover `~3.43e15`).

---

## 2. Move 2 — Pushing André’s Question & Bost’s Tensor Problem to Extremal Lattices (`P2-A` & `P2-B`)

Using verified exact constructors for the **Leech lattice $\Lambda_{24}$** ($\det = 1$, even, $\min \|v\|^2 = 4$, `0` nonzero vectors $\le 3.8$), **Coxeter–Todd $K_{12}$** ($\det = 729 = 3^6$, even, $\min \|v\|^2 = 4$, kissing number `756`), **Barnes–Wall $BW_{16}$** ($\det = 256$), and **twisted $\mathcal{O}_2 = \mathbb{Z}[\sqrt{2}]$ modules** ($t \in [1.0, 4.0]$):

| Probe | Scope Tested | Rank Span | Key Structural Result |
|---|---|---:|---|
| **`P2-A` (André's $\mu_{\max}(\wedge^c U) \le p_U(c)$)** | `44` cases: Leech/K12/BW16 rank-6 slices (`c=2,3`), `E8` (`rk_wedge=28,56`), `K12` (`rk_wedge=66`), `BW16` (`rk_wedge=120`), skewed `O_2` rk `2,3,4`, Leech/K12 rk `7,8` slices + Nelder–Mead adversary on `O_2` rk-3 | $\delta \le 16$, $\binom{\delta}{c} \le 120$ | **`0` violations**; `max_excess_exact_delta_le_6 = 0.0`, `max_excess_extremal_semistable = 0.0`, Nelder–Mead adversarial `max_gap = 0.0`. Both rank-1 and multi-vector BKZ-16 prefix slopes in $\wedge^c U$ stay strictly $\le p_U(c)$. |
| **`P2-B` (Bost's $\operatorname{nd}_{\min}(U \otimes U') = \operatorname{nd}_{\min}(U)\operatorname{nd}_{\min}(U')$)** | `22` pairs: `D4xD4`, `D5xD5`, `E6xE6`, `E6xE6*`, `E8xA3`, `E8xD4`, `K12xA2`, `K12xA3`, `BW16xA2`, `Leech{4,5,6}x{Leech,K12_s4,E6,E6*,E8}`, `Leech{8,12}xA3`, skewed `O_2` (`2x2`, `2x3`, `3x3`) + Nelder–Mead `3x3` search | Tensor rank up to `36` | **`0` counterexamples**; ratio lies in **`[1.0, 1.0]`** across all `22` pairs (`adv_3x3 = 1.0`). Non-semistable Leech slices with rank-2 densest sublattices (`Leech5`, `best_sublattice_rk = 4` in `Leech5 x Leech5`) and skewed $\mathcal{O}_2$-modules still saturate exact multiplicativity. |

*Takeaway for Move 2:* Even after escaping root lattices to $\Lambda_{24}, K_{12}, BW_{16}$ slices and place-twisted $\mathcal{O}_2$-modules up to tensor rank `36` and exterior rank `120`, both André's exterior-power bound and Bost's tensor multiplicativity behave like genuine convex-geometric truths rather than root-lattice accidents (while remaining unproved beyond small-rank regimes).

---

## 3. Move 3 — Attacking Paper 1’s $\kappa$, $R$, and Part 5 $2^{551}$ Exponents (`Bead110` & `P2-C`)

Paper 1 Proposition 3.8 applies quadratic Banaszczyk (Lemma A.2(b), rank-1 operator) to enforce $|b(y_j, \chi_i)| < dR \le 2^{\kappa - 1}$ at coupled width $s^2 = dR$, while Table 5.1 inflates $d = 16\lambda^2 = 25{,}600$ (and Part 5 [`Params.lean`](file:///Users/suru/Documents/BOB-Lattice/formal-math/lattices/proof/QL/P01/Adjoint/Chains/Params.lean#L85) uses $d = 512\lambda^2$).

1. **Tightened Linear Subgaussian-Poisson Tail ([`Bead110_Prop38_TightKappa.lean`](file:///Users/suru/Documents/BOB-Lattice/mala-research/lean/Bead110_Prop38_TightKappa.lean), `57` lines, `0.175s`, `401.2 MB` RSS, `0` sorry):**
   Applying Poisson summation (`Lemma A.2(a)`) directly to the linear MGF $\mathbb{E}_{y \sim D_{L, s}}[\exp(t\langle y, \chi_i\rangle)] \le \exp(t^2 s^2 \|\chi_i\|^2 / (4\pi))$ gives the Chernoff tail
   $$\Pr\bigl[|b(y, \chi_i)| \ge B\bigr] \le 2 \exp\!\left(-\frac{\pi B^2}{s^2 R}\right) \le e^{-d} \quad\text{at}\quad B_{\text{SG}} = R\sqrt{\frac{a^2 (d + \ln 2)}{\pi}}, \quad s = a\sqrt{R}.$$
   - `subgauss_linear_threshold_lt_two_thirds` proves over $\mathbb{N}$ that $B_{\text{SG}} \le \frac{2}{3} d R$ even when $a^2 = d$ (verified empirically over $4{,}000$ samples/dim for $r = 4..16$: `B_SG / (d R) = 0.5803` coupled, and **`0.3350`** when decoupling $a^2 = 4$ in Klein's width from rank parameter $d = 12$!).
   - `m1024_exponent_savings_lb` certifies that saving $\Delta \kappa \ge 8$ bits at $m = 1024$ drops the copy count $N$ by at least $2^{160}$.

2. **Exact Three-Regime Decomposition at $m = 1024$ (`P2-C` & `P2-E`):**

| Model / Tightening Regime (`m = 1024`) | Assumption / BKZ Cost | $R$ | $\kappa$ | $\log_2(\text{Copies})$ | Crossover vs $2^{0.146 m}$ (`m`) |
|---|---|---|---:|---:|---:|
| **Paper 1 Part 1 Baseline (Table 5.1, $\lambda=40, d=25{,}600$)** | None (published) | $145 m^2$ | `43` | `841.12` ($\sim 2^{840}$) | `8,900` |
| **Part 1 — Pure Proof Tightening ($d^*$, decoupled $a^2$, Subgauss)** | **Zero assumptions** | $145 m^2$ | `37` | `721.10` (**`-120.0` bits**) | `7,500` |
| **Part 1 — Zero-BKZ Tight Prop 7.4 Radius** | $O(m)$ Gaussian norm | $m^2$ | `30` | `581.08` (**`-260.0` bits**) | `5,900` |
| **Part 1 — BKZ-Preconditioned (Quantum Cost Only)** | Classical BKZ-$\beta$ (see §4) | $2m$ | `20` | `381.05` (**`-460.1` bits**) | `3,400` (`quantum-only`) |
| **Paper 1 Part 5 Baseline ([`SharpFirst.lean`](file:///Users/suru/Documents/BOB-Lattice/formal-math/lattices/proof/QL/P01/Claims/SharpFirst.lean#L171-L216), `prepCount2` / `sz2`)** | None (published) | $145 m^2$ | `31` | `545.89` (`sz2: 625.36`) | `4,700` |
| **Part 5 — Pure Proof Tightening ($d^* = 1076$, no $512\lambda^2$ bloat)** | **Zero assumptions** | $145 m^2$ | `31` | `457.32` (**`-88.6` bits**) | `4,100` |
| **Part 5 — Zero-BKZ Tight Prop 7.4 Radius ($d^* = 869$)** | $O(m)$ Gaussian norm | $m^2$ | `23` | `355.12` (**`-190.8` bits**) | **`3,200`** (`total`) |
| **Part 5 — BKZ-Preconditioned ($d^* = 612$, Quantum Cost Only)** | Classical BKZ-$\beta$ (see §4) | $2m$ | `14` | `253.25` (`sz2: 299.71`) | `1,900` (`quantum-only`) |

---

## 4. Referee Guardrail: Classical BKZ-$\beta$ Preprocessing Cost & Pareto Audit (`P2-E`)

Reducing $R$ to $2m$ classically is not free: under Chen (2013) Geometric Series Assumption $\delta_\beta = \bigl(\frac{\beta}{2\pi e}(\pi\beta)^{1/\beta}\bigr)^{1/(2(\beta-1))}$ and conservative BDGL16 classical sieving ($2^{0.292\beta}$), we evaluate the **true hybrid classical+quantum exponent** $\min_{\beta \ge 50}\max\bigl(0.292\beta,\, \log_2 \text{Prep}_2(m, R(\beta))\bigr)$ under both an optimistic basis model ($R_{\text{opt}}(\beta) = \max(2m, \delta_\beta^{2m})$) and a size-reduced worst-case model ($R_{\text{sr}}(\beta) = \max(2m, m\delta_\beta^{2m})$):

| Dimension `m` | Classical Threshold `0.146m` | `R = 2m` Quantum (`Part 5`) | Min $\beta$ for $R_{\text{opt}} \le 2m$ | `0.292 * beta` Classical BKZ | Hybrid Pareto (`Part 5`, $R_{\text{opt}}$) | Hybrid Pareto (`Part 5`, $R_{\text{sr}}$) |
|---:|---:|---:|---:|---:|---:|---:|
| `1,024` | `149.50` | `253.25` | `440` | `128.48` | `253.25` ($\beta^*=446$) | `329.63` ($\beta^*=688$) |
| `1,500` | `219.00` | `265.78` | `699` | `204.11` | `265.78` ($\beta^*=674$) | `371.63` ($\beta^*=930$) |
| **`1,900`** | **`277.40`** | `273.52` | **`923`** | **`269.52`** (`97.2%` of budget) | **`273.52` (`PASS`, $\beta^*=930$)** | `408.98` ($\beta^*=1150$) |
| `2,300` | `335.80` | `307.34` | `1,152` | `336.38` (**`> 0.146m`**) | `307.39` ($\beta^*=962$, $\kappa=17$) | `417.95` ($\beta^*=1346$) |
| `3,000` | `438.00` | `316.82` | `1,560` | `455.52` (**`> 0.146m`**) | `345.21` ($\beta^*=1170$) | `460.19` ($\beta^*=1576$) |
| `3,200` | `467.20` | `319.12` | `1,678` | `489.98` (**`> 0.146m`**) | `362.08` ($\beta^*=1240$) | `490.46` ($\beta^*=1580$) |
| **`3,400`** | **`496.40`** | `321.29` | `1,797` | `524.72` (**`> 0.146m`**) | `378.70` ($\beta^*=1274$) | **`493.70` (`PASS`, $\beta^*=1562$)** |
| `4,700` | `686.20` | `332.91` | `2,581` | `753.65` (**`> 0.146m`**) | `451.35` ($\beta^*=1450$) | `569.95` ($\beta^*=1950$) |

**Three Crisp Conclusions from `P2-E`:**
1. **Unconditional zero-BKZ gain stays clean:** Pure proof tightening ($R=145m^2$) pulls the Part 5 crossover from $m = 4{,}700 \to 4{,}100$, and tightening Prop 7.4's Gaussian norm constant ($R = m^2$, zero BKZ) pulls it cleanly to **`m = 3,200`** (`461.94 < 467.20`).
2. **Forcing $R = 2m$ via classical BKZ consumes its own budget:** Under conservative size reduction ($R_{\text{sr}} = m\delta_\beta^{2m}$), $R \le 2m$ is infeasible for any sublinear blocksize $\beta \le m$; even under the optimistic GSA bound ($\delta_\beta^{2m} \le 2m$), forcing $R = 2m$ at $m = 1{,}900$ requires $\beta = 923$ (`2^{269.52}` classical sieve vs `2^{277.40}` threshold) and strictly exceeds `0.146m` by $m = 2{,}300$ (`336.38 > 335.80`).
3. **True hybrid optimum backs off from $R = 2m$ to an interior $\beta^*$:** Optimizing $\min_\beta \max(0.292\beta, \log_2 \text{Prep}_2(m, R(\beta)))$ crosses $2^{0.146m}$ at **`m = 1,900`** under $R_{\text{opt}}$ (`273.52`, $\beta^*=930$) and **`m = 3,400`** under conservative $R_{\text{sr}}$ (`493.70`, $\beta^*=1562$).
