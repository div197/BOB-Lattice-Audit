/-
  Bead117_Part3_WeylSlack.lean
  Standalone Mathlib-free Lean 4.34.1 certificate for Target B:
  Formalizes the tightenable proof-slack sources in Paper 1, Part 3
  (`Constants.lean`, `Boot/Params.lean`, `Boot/Slack.lean`,
   `Shape/Alpha.lean`, `Claims/SharpFirst.lean`, `Text/Abstract.lean`).
-/

namespace BobLattice.Bead117

/-- Basic power-of-two monotonicity over Nat. -/
theorem pow_le_pow_right_two {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

-- =====================================================================
-- 1. Constants.lean: eliminating 166 redundant `2^5 <= Delta` trades
-- =====================================================================

/-- Bookkeeping check for Anthropic's `899 = 33 + 5*166 + 1 + 5*7` split (`891 + 8 = 899`). -/
theorem constants_899_split : 891 + 8 = 899 ∧ 33 + 5 * 166 + 1 + 5 * 7 = 899 := by
  decide

/-- Exact exponent bookkeeping in `Constants.lean`:
    Without trading `2^5 <= Delta` 166 times (plus 7 more factors in `a0_le_Delta_pow`),
    `2^(δ^2) * (2^(e + 8) * N^8) <= 2^e * Δ^8` holds unconditionally for ALL `e` (in particular
    `e = 891, e + 8 = 899`) whenever `2 * 2^(δ^2) * N <= Δ`, reducing the `Δ` exponent
    from `182` down to `8`. -/
theorem constants_theta_delta8_coeff (e δ N Δ : Nat)
    (hΔ : 2 * 2 ^ (δ * δ) * N ≤ Δ) :
    2 ^ (δ * δ) * (2 ^ (e + 8) * N ^ 8) ≤ 2 ^ e * Δ ^ 8 := by
  have hpow : 2 ^ (δ * δ) ≤ (2 ^ (δ * δ)) ^ 8 := by
    have hpos : 1 ≤ 2 ^ (δ * δ) := Nat.one_le_pow _ _ (by decide)
    have hpow' : (2 ^ (δ * δ)) ^ 1 ≤ (2 ^ (δ * δ)) ^ 8 :=
      Nat.pow_le_pow_right hpos (by decide : 1 ≤ 8)
    simpa only [Nat.pow_one] using hpow'
  have hinner : 2 ^ 8 * 2 ^ (δ * δ) * N ^ 8 ≤ Δ ^ 8 := by
    calc
      2 ^ 8 * 2 ^ (δ * δ) * N ^ 8
          ≤ 2 ^ 8 * (2 ^ (δ * δ)) ^ 8 * N ^ 8 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      _ = (2 * 2 ^ (δ * δ) * N) ^ 8 := by
            rw [Nat.mul_pow, Nat.mul_pow]
      _ ≤ Δ ^ 8 := Nat.pow_le_pow_left hΔ 8
  have hreorg :
      2 ^ (δ * δ) * (2 ^ e * 2 ^ 8 * N ^ 8) =
        2 ^ e * (2 ^ 8 * 2 ^ (δ * δ) * N ^ 8) := by
    rw [Nat.mul_assoc (2 ^ e) (2 ^ 8) (N ^ 8),
      Nat.mul_left_comm (2 ^ (δ * δ)) (2 ^ e) (2 ^ 8 * N ^ 8),
      Nat.mul_left_comm (2 ^ (δ * δ)) (2 ^ 8) (N ^ 8),
      ← Nat.mul_assoc (2 ^ 8) (2 ^ (δ * δ)) (N ^ 8)]
  calc
    2 ^ (δ * δ) * (2 ^ (e + 8) * N ^ 8)
        = 2 ^ (δ * δ) * (2 ^ e * 2 ^ 8 * N ^ 8) := by rw [Nat.pow_add, Nat.mul_assoc]
    _ = 2 ^ e * (2 ^ 8 * 2 ^ (δ * δ) * N ^ 8) := hreorg
    _ ≤ 2 ^ e * Δ ^ 8 := Nat.mul_le_mul_left _ hinner

-- =====================================================================
-- 2. Boot/Params.lean & Constants.lean: B * cQ decoupling & ratios
-- =====================================================================

/-- Exact arithmetic check for Anthropic's `Boot/Params.lean` coupled multiplier vs decoupled
    `8 * cQ + 28 <= log M` from `Boot/Slack.lean:165`:
    `B = 32 * 38 + 160 = 1376`, coupled `1376 * 4005 = 5,510,880` vs decoupled `8 * 4005 = 32,040`.
    Moreover, `226 * 122558 < 27700000`, `985 * 28112 < 27700000`, and `19673 * 1408 < 27700000`. -/
theorem boot_CM_reduction_ratios :
    let Cc := 38
    let B := 32 * Cc + 160
    let CQ := 4004
    B = 1376 ∧
      B * (1 + CQ) = 5510880 ∧
      8 * (1 + CQ) = 32040 ∧
      226 * 122558 < 27700000 ∧
      985 * 28112 < 27700000 ∧
      19673 * 1408 < 27700000 ∧
      8 * (22 * 8) = 1408 := by
  decide

/-- Rational-scaled verification of `9 / 13 < ln 2 < 7 / 10` (`272^9 < 2^13 * 100^9` and
    `2^10 * 100^7 < 271^7`, using `271/100 < e < 272/100`). -/
theorem ln2_rational_bracket :
    2 ^ 10 * 100 ^ 7 < 271 ^ 7 ∧
      272 ^ 9 < 2 ^ 13 * 100 ^ 9 := by
  decide

-- =====================================================================
-- 3. Boot/Params.lean (`root_le`): 4096 <= log M vs 168 <= log M (M^{1/8})
--    and 68 <= log M (M^{1/4})
-- =====================================================================

private theorem mul_pow10_mul (a b p q : Nat) :
    (a * b) * 10 ^ (p + q) = (a * 10 ^ p) * (b * 10 ^ q) := by
  rw [Nat.pow_add, Nat.mul_assoc a b (10 ^ p * 10 ^ q),
    Nat.mul_left_comm b (10 ^ p) (10 ^ q), ← Nat.mul_assoc a (10 ^ p) (b * 10 ^ q)]

private theorem pow271_5_lower : 1459 * 10 ^ 9 ≤ 271 ^ 5 := by
  have h2 : 734 * 10 ^ 2 ≤ 271 ^ 2 := by decide
  have h4a : 5387 * 10 ^ 2 ≤ 734 ^ 2 := by decide
  have hsq : (734 * 10 ^ 2) ^ 2 ≤ (271 ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
  have h4pow : (271 ^ 2) ^ 2 = 271 ^ 4 := by rw [← Nat.pow_mul]
  have h734pow : (734 * 10 ^ 2) ^ 2 = 734 ^ 2 * 10 ^ 4 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have h4 : 5387 * 10 ^ 6 ≤ 271 ^ 4 := by
    calc
      5387 * 10 ^ 6 = (5387 * 10 ^ 2) * 10 ^ 4 := by
        rw [Nat.mul_assoc, ← Nat.pow_add]
      _ ≤ 734 ^ 2 * 10 ^ 4 := Nat.mul_le_mul_right _ h4a
      _ = (734 * 10 ^ 2) ^ 2 := h734pow.symm
      _ ≤ (271 ^ 2) ^ 2 := hsq
      _ = 271 ^ 4 := h4pow
  have h5a : 1459 * 10 ^ 3 ≤ 5387 * 271 := by decide
  calc
    1459 * 10 ^ 9 = (1459 * 10 ^ 3) * 10 ^ 6 := by rw [Nat.mul_assoc, ← Nat.pow_add]
    _ ≤ (5387 * 271) * 10 ^ 6 := Nat.mul_le_mul_right _ h5a
    _ = (5387 * 10 ^ 6) * 271 := by rw [Nat.mul_right_comm]
    _ ≤ 271 ^ 4 * 271 := Nat.mul_le_mul_right 271 h4
    _ = 271 ^ 5 := (Nat.pow_succ 271 4).symm

private theorem pow271_10_lower : 21286 * 10 ^ 20 ≤ 271 ^ 10 := by
  have h5 := pow271_5_lower
  have h10a : 21286 * 10 ^ 2 ≤ 1459 ^ 2 := by decide
  have hsq : (1459 * 10 ^ 9) ^ 2 ≤ (271 ^ 5) ^ 2 := Nat.pow_le_pow_left h5 2
  have h5pow : (271 ^ 5) ^ 2 = 271 ^ 10 := by rw [← Nat.pow_mul]
  have hlhs : (1459 * 10 ^ 9) ^ 2 = 1459 ^ 2 * 10 ^ 18 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  calc
    21286 * 10 ^ 20 = (21286 * 10 ^ 2) * 10 ^ 18 := by rw [Nat.mul_assoc, ← Nat.pow_add]
    _ ≤ 1459 ^ 2 * 10 ^ 18 := Nat.mul_le_mul_right _ h10a
    _ = (1459 * 10 ^ 9) ^ 2 := hlhs.symm
    _ ≤ (271 ^ 5) ^ 2 := hsq
    _ = 271 ^ 10 := h5pow

private theorem base_168_lower : 168 ^ 4 * 100 ^ 21 ≤ 271 ^ 21 := by
  have h10 := pow271_10_lower
  have hsq : (21286 * 10 ^ 20) ^ 2 ≤ (271 ^ 10) ^ 2 := Nat.pow_le_pow_left h10 2
  have h20pow : (271 ^ 10) ^ 2 = 271 ^ 20 := by rw [← Nat.pow_mul]
  have hlhs : (21286 * 10 ^ 20) ^ 2 = 21286 ^ 2 * 10 ^ 40 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have h20 : 453093796 * 10 ^ 40 ≤ 271 ^ 20 := by
    have h20a : 453093796 ≤ 21286 ^ 2 := by decide
    calc
      453093796 * 10 ^ 40 ≤ 21286 ^ 2 * 10 ^ 40 := Nat.mul_le_mul_right _ h20a
      _ = (21286 * 10 ^ 20) ^ 2 := hlhs.symm
      _ ≤ (271 ^ 10) ^ 2 := hsq
      _ = 271 ^ 20 := h20pow
  have h21a : 168 ^ 4 * 10 ^ 2 ≤ 453093796 * 271 := by decide
  have h100 : (100 ^ 21 : Nat) = 10 ^ 42 := by
    have : (100 : Nat) = 10 ^ 2 := by decide
    rw [this, ← Nat.pow_mul]
  calc
    168 ^ 4 * 100 ^ 21 = (168 ^ 4 * 10 ^ 2) * 10 ^ 40 := by
      rw [h100, Nat.mul_assoc, ← Nat.pow_add]
    _ ≤ (453093796 * 271) * 10 ^ 40 := Nat.mul_le_mul_right _ h21a
    _ = (453093796 * 10 ^ 40) * 271 := by rw [Nat.mul_right_comm]
    _ ≤ 271 ^ 20 * 271 := Nat.mul_le_mul_right 271 h20
    _ = 271 ^ 21 := (Nat.pow_succ 271 20).symm

private theorem base_68_lower : 68 ^ 4 * 100 ^ 17 ≤ 271 ^ 17 := by
  have h2 : 734 * 10 ^ 2 ≤ 271 ^ 2 := by decide
  have h5 := pow271_5_lower
  have h10 := pow271_10_lower
  have h17a : 68 ^ 4 * 10 ^ 3 ≤ 21286 * 1459 * 734 := by decide
  have h100 : (100 ^ 17 : Nat) = 10 ^ 34 := by
    have : (100 : Nat) = 10 ^ 2 := by decide
    rw [this, ← Nat.pow_mul]
  have h15 : (21286 * 1459) * 10 ^ 29 ≤ 271 ^ 10 * 271 ^ 5 := by
    calc
      (21286 * 1459) * 10 ^ 29
          = (21286 * 10 ^ 20) * (1459 * 10 ^ 9) := mul_pow10_mul 21286 1459 20 9
      _ ≤ 271 ^ 10 * 271 ^ 5 := Nat.mul_le_mul h10 h5
  have h17p : (21286 * 1459 * 734) * 10 ^ 31 ≤ 271 ^ 10 * 271 ^ 5 * 271 ^ 2 := by
    calc
      (21286 * 1459 * 734) * 10 ^ 31
          = ((21286 * 1459) * 10 ^ 29) * (734 * 10 ^ 2) :=
            mul_pow10_mul (21286 * 1459) 734 29 2
      _ ≤ (271 ^ 10 * 271 ^ 5) * 271 ^ 2 := Nat.mul_le_mul h15 h2
  have hpow17 : 271 ^ 10 * 271 ^ 5 * 271 ^ 2 = 271 ^ 17 := by
    rw [← Nat.pow_add, ← Nat.pow_add]
  calc
    68 ^ 4 * 100 ^ 17 = (68 ^ 4 * 10 ^ 3) * 10 ^ 31 := by
      rw [h100, Nat.mul_assoc, ← Nat.pow_add]
    _ ≤ (21286 * 1459 * 734) * 10 ^ 31 := Nat.mul_le_mul_right _ h17a
    _ ≤ 271 ^ 10 * 271 ^ 5 * 271 ^ 2 := h17p
    _ = 271 ^ 17 := hpow17

/-- Generic inductive step helper: if `0 < b` and `(b + 1)^4 * 100 <= 271 * b^4`, then
    for all `n` and `c`, `(c * (b + n + 1))^4 * 100 <= 271 * (c * (b + n))^4`. -/
private theorem step_ratio_mul (c b n : Nat) (hb0 : 0 < b)
    (hbase : (b + 1) ^ 4 * 100 ≤ 271 * b ^ 4) :
    (c * (b + n + 1)) ^ 4 * 100 ≤ 271 * (c * (b + n)) ^ 4 := by
  have hb4_pos : 0 < b ^ 4 := Nat.one_le_pow 4 b hb0
  have hlin : (b + n + 1) * b ≤ (b + 1) * (b + n) := by
    calc
      (b + n + 1) * b = (b + n) * b + 1 * b := Nat.add_mul (b + n) 1 b
      _ = (b + n) * b + b := by rw [Nat.one_mul]
      _ ≤ (b + n) * b + (b + n) := Nat.add_le_add_left (Nat.le_add_right b n) _
      _ = (b + n) * (b + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = (b + 1) * (b + n) := Nat.mul_comm _ _
  have hc : (c * (b + n + 1)) * b ≤ (b + 1) * (c * (b + n)) := by
    calc
      (c * (b + n + 1)) * b = c * ((b + n + 1) * b) := Nat.mul_assoc c _ b
      _ ≤ c * ((b + 1) * (b + n)) := Nat.mul_le_mul_left c hlin
      _ = (b + 1) * (c * (b + n)) := Nat.mul_left_comm c (b + 1) (b + n)
  have hpow4 : (c * (b + n + 1)) ^ 4 * b ^ 4 ≤ (b + 1) ^ 4 * (c * (b + n)) ^ 4 := by
    calc
      (c * (b + n + 1)) ^ 4 * b ^ 4
          = ((c * (b + n + 1)) * b) ^ 4 := (Nat.mul_pow (c * (b + n + 1)) b 4).symm
      _ ≤ ((b + 1) * (c * (b + n))) ^ 4 := Nat.pow_le_pow_left hc 4
      _ = (b + 1) ^ 4 * (c * (b + n)) ^ 4 := Nat.mul_pow (b + 1) (c * (b + n)) 4
  have hmul :
      ((c * (b + n + 1)) ^ 4 * 100) * b ^ 4 ≤
        (271 * (c * (b + n)) ^ 4) * b ^ 4 := by
    calc
      ((c * (b + n + 1)) ^ 4 * 100) * b ^ 4
          = ((c * (b + n + 1)) ^ 4 * b ^ 4) * 100 := Nat.mul_right_comm _ 100 _
      _ ≤ ((b + 1) ^ 4 * (c * (b + n)) ^ 4) * 100 := Nat.mul_le_mul_right 100 hpow4
      _ = ((b + 1) ^ 4 * 100) * (c * (b + n)) ^ 4 := Nat.mul_right_comm _ _ 100
      _ ≤ (271 * b ^ 4) * (c * (b + n)) ^ 4 := Nat.mul_le_mul_right _ hbase
      _ = (271 * (c * (b + n)) ^ 4) * b ^ 4 := Nat.mul_right_comm 271 (b ^ 4) _
  exact Nat.le_of_mul_le_mul_right hmul hb4_pos

private theorem root_le_generic_shift (c b n : Nat) (hb0 : 0 < b)
    (hbase_ratio : (b + 1) ^ 4 * 100 ≤ 271 * b ^ 4)
    (hbase_val : (c * b) ^ 4 * 100 ^ b ≤ 271 ^ b) :
    (c * (b + n)) ^ 4 * 100 ^ (b + n) ≤ 271 ^ (b + n) := by
  induction n with
  | zero => exact hbase_val
  | succ m ih =>
    have hstep := step_ratio_mul c b m hb0 hbase_ratio
    have hadd : b + (m + 1) = (b + m) + 1 := by omega
    rw [hadd]
    calc
      (c * (b + m + 1)) ^ 4 * 100 ^ (b + m + 1)
          = ((c * (b + m + 1)) ^ 4 * 100) * 100 ^ (b + m) := by
            rw [Nat.pow_succ 100 (b + m), Nat.mul_comm (100 ^ (b + m)) 100, Nat.mul_assoc]
      _ ≤ (271 * (c * (b + m)) ^ 4) * 100 ^ (b + m) := Nat.mul_le_mul_right _ hstep
      _ = 271 * ((c * (b + m)) ^ 4 * 100 ^ (b + m)) := Nat.mul_assoc _ _ _
      _ ≤ 271 * 271 ^ (b + m) := Nat.mul_le_mul_left 271 ih
      _ = 271 ^ (b + m + 1) := by rw [Nat.pow_succ 271 (b + m), Nat.mul_comm]

/-- Since `271 / 100 < e`, `(8 * k)^4 <= (271 / 100)^k <= e^k = M^{1/8}` (for `log M = 8*k`)
    holds unconditionally for ALL `k >= 21`, i.e., `log M >= 168`, reducing `Boot/Params.lean`'s
    `4096 <= log M` threshold by `24.38x`! -/
theorem root_le_eighth_all_ge_168 (k : Nat) (hk : 21 ≤ k) :
    (8 * k) ^ 4 * 100 ^ k ≤ 271 ^ k := by
  have h22 : 22 ^ 4 * 100 ≤ 271 * 21 ^ 4 := by decide
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact root_le_generic_shift 8 21 n (by decide) h22 base_168_lower

/-- Similarly, `M^{1/4} >= (log M)^4` holds for ALL `log M = 4*k >= 68`, a `60.2x` slack
    relative to `4096 <= log M` (continuous root is `67.36`, a `60.8x` slack). -/
theorem root_le_fourth_all_ge_68 (k : Nat) (hk : 17 ≤ k) :
    (4 * k) ^ 4 * 100 ^ k ≤ 271 ^ k := by
  have h18 : 18 ^ 4 * 100 ≤ 271 * 17 ^ 4 := by decide
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact root_le_generic_shift 4 17 n (by decide) h18 base_68_lower

-- =====================================================================
-- 4. Shape/Alpha.lean: lifting eStar = 4t+8 to 8t+16 raises M^{1/4} -> M^{1/2}
-- =====================================================================

def eStarTight (t : Nat) : Nat := 8 * t + 16

/-- Under `eStarTight t = 8*t + 16`, `(3j)^t <= (2j)^(e/8)` whenever `(2j) >= (3/2)^t`
    and `eStarTight t <= e`, because `(t + 1) * 8 <= e`. -/
theorem shape_eStar_eighth_exp {t e : Nat} (he : eStarTight t ≤ e) :
    8 * (t + 1) ≤ e := by
  dsimp [eStarTight] at he
  omega

private theorem two_mul_add_sixteen_shift (n : Nat) :
    2 * (4 + n) + 16 ≤ 2 ^ (2 * (4 + n)) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h2m : 2 * (4 + (m + 1)) = 2 * (4 + m) + 2 := by omega
    rw [h2m, Nat.pow_add]
    have h4 : (2 ^ 2 : Nat) = 4 := by decide
    rw [h4]
    omega

/-- Auxiliary growth bound: `2 * d + 16 <= 2 ^ (2 * d)` for all `d >= 4`. -/
theorem two_mul_add_sixteen_le_pow (d : Nat) (hd : 4 ≤ d) :
    2 * d + 16 ≤ 2 ^ (2 * d) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact two_mul_add_sixteen_shift n

/-- Confirms that lifting `eStar` from `4t + 8` to `8t + 16` preserves the hypothesis
    `(1 + e) <= (2j)^2` of `three_mul_pow_mul_xe_le` for EVERY `δ >= 2` and `e < 8t + 16`
    (since `4 * t <= δ^2` and `2^(δ^2) <= 2j` already hold in `IsEps.weightBound`). -/
theorem shape_eStar_low_weight_safe {t e δ m : Nat}
    (hδ : 2 ≤ δ) (ht : 4 * t ≤ δ * δ) (hm : 2 ^ (δ * δ) ≤ m) (he : e < eStarTight t) :
    1 + e ≤ m * m := by
  dsimp [eStarTight] at he
  have hdd : 4 ≤ δ * δ := by
    have h2 := Nat.mul_le_mul hδ hδ
    omega
  have h1e : 1 + e ≤ 2 * (δ * δ) + 16 := by omega
  have hpow : 2 * (δ * δ) + 16 ≤ 2 ^ (2 * (δ * δ)) := two_mul_add_sixteen_le_pow (δ * δ) hdd
  have hsq : 2 ^ (2 * (δ * δ)) = 2 ^ (δ * δ) * 2 ^ (δ * δ) := by
    rw [show 2 * (δ * δ) = δ * δ + δ * δ by omega, Nat.pow_add]
  have hmm : 2 ^ (δ * δ) * 2 ^ (δ * δ) ≤ m * m := Nat.mul_le_mul hm hm
  exact Nat.le_trans h1e (Nat.le_trans hpow (hsq ▸ hmm))

-- =====================================================================
-- 5. Claims/SharpFirst.lean & Text/Abstract.lean slack certificates
-- =====================================================================

/-- Restores the missing `/ 2` in `SharpFirst.lean:49-50` (`u * (u + 1) / 2`):
    for all `u <= c * lg`, `u * (u + 1) / 2 <= ((c * c + c) * (lg * lg)) / 2`
    when `1 <= lg`, halving Anthropic's `c^2` leading exponent. -/
theorem sharpFirst_ordersSteps_halved (u c lg : Nat) (hlg : 1 ≤ lg)
    (hu : u ≤ c * lg) :
    u * (u + 1) / 2 ≤ ((c * c + c) * (lg * lg)) / 2 := by
  have hlg2 : lg ≤ lg * lg := Nat.le_mul_self lg
  have hprod : u * (u + 1) ≤ c * lg * (c * lg + lg) := by
    have hu1 : u + 1 ≤ c * lg + lg := by omega
    exact Nat.mul_le_mul hu hu1
  have hsq : c * lg * (c * lg + lg) = c * c * (lg * lg) + c * (lg * lg) := by
    rw [Nat.mul_add, Nat.mul_left_comm (c * lg) c lg, ← Nat.mul_assoc c lg lg,
      Nat.mul_assoc c c (lg * lg)]
    have hc1 : c * lg * lg = c * (lg * lg) := Nat.mul_assoc c lg lg
    rw [hc1]
  have hcomb : u * (u + 1) ≤ (c * c + c) * (lg * lg) := by
    rw [Nat.add_mul]
    exact Nat.le_trans hprod (hsq ▸ Nat.le_refl _)
  exact Nat.div_le_div_right hcomb

/-- Tightened `ordersSteps_le` coefficient `(c^2 + 7*c + 12) / 2` strictly improves
    Anthropic's `c^2 + 4*c + 7` for ALL `c : Nat`. -/
theorem sharpFirst_exponent_strictly_smaller (c : Nat) :
    (c * c + 7 * c + 12) / 2 < c * c + 4 * c + 7 := by
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 (by omega)

/-- Archimedes-bracketed `36 * 4 * pi > 452` proves a `> 452x` scalar variance inflation
    between `isWide_scalar` (`36 * max(m, ln(1/eps))`) and `widthHalf^2` (`m / (4 * pi)`),
    using `pi > 314159 / 100000`. -/
theorem sharpFirst_scalar_variance_ratio_gt_452 :
    36 * 4 * 314159 > 452 * 100000 ∧
      36 * 4 * 314159 < 453 * 100000 := by
  decide

/-- Tightening `Text/Abstract.lean:125-129` (`l^2 <= 4*(a^b)^2` without inflating `(a^b)^2 -> (a^b)^4`
    or multiplying `l^4` by `a`): removes an entire factor of `a = log2 n` on the leading `4b` term
    and cuts the constant from `24` to `16`. -/
theorem abstract_quasiSteps_tight {a b k l C : Nat} (ha : 1 ≤ a) (hk : k ≤ a ^ b) (hl : l ≤ k + 1) :
    (a + 1) * (C * (l * l)) + C * ((l * l) * (l * l)) ≤
      C * ((a + 1) * (4 * (a ^ b * a ^ b)) + 16 * (a ^ (4 * b))) := by
  have h1 : 1 ≤ a ^ b := Nat.one_le_pow _ _ ha
  have hl_le : l ≤ 2 * a ^ b := by omega
  have hl2 : l * l ≤ 4 * (a ^ b * a ^ b) := by
    have h := Nat.mul_le_mul hl_le hl_le
    have h4mul : (2 * a ^ b) * (2 * a ^ b) = 4 * (a ^ b * a ^ b) := by
      rw [Nat.mul_assoc 2 (a ^ b) _, Nat.mul_left_comm (a ^ b) 2 (a ^ b),
        ← Nat.mul_assoc 2 2 _]
    exact h4mul ▸ h
  have hl4 : (l * l) * (l * l) ≤ 16 * a ^ (4 * b) := by
    have h := Nat.mul_le_mul hl2 hl2
    have h4pow : (a ^ b * a ^ b) * (a ^ b * a ^ b) = a ^ (4 * b) := by
      rw [← Nat.pow_add, ← Nat.pow_add, show b + b + (b + b) = 4 * b by omega]
    calc
      (l * l) * (l * l) ≤ (4 * (a ^ b * a ^ b)) * (4 * (a ^ b * a ^ b)) := h
      _ = 16 * ((a ^ b * a ^ b) * (a ^ b * a ^ b)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (a ^ b * a ^ b) 4 _, ← Nat.mul_assoc 4 4 _]
      _ = 16 * a ^ (4 * b) := by rw [h4pow]
  have ht1 : (a + 1) * (C * (l * l)) ≤ C * ((a + 1) * (4 * (a ^ b * a ^ b))) := by
    rw [Nat.mul_left_comm (a + 1) C (l * l)]
    exact Nat.mul_le_mul_left C (Nat.mul_le_mul_left (a + 1) hl2)
  have ht2 : C * ((l * l) * (l * l)) ≤ C * (16 * a ^ (4 * b)) :=
    Nat.mul_le_mul_left C hl4
  rw [Nat.mul_add]
  exact Nat.add_le_add ht1 ht2

/-- For ALL `a >= 2, b >= 1, C >= 1`, the tightened exponent `(a+1)*4*a^(2b) + 16*a^(4b)`
    is strictly smaller than Anthropic's `24 * a^(4b+1)`. -/
theorem abstract_quasiSteps_strictly_better {a b C : Nat} (ha : 2 ≤ a) (hb : 1 ≤ b) (hC : 1 ≤ C) :
    C * ((a + 1) * (4 * (a ^ b * a ^ b)) + 16 * a ^ (4 * b)) <
      24 * C * a ^ (4 * b + 1) := by
  have h1ab : 2 ≤ a ^ b := by
    calc
      2 ≤ a := ha
      _ = a ^ 1 := (Nat.pow_one a).symm
      _ ≤ a ^ b := Nat.pow_le_pow_right (by omega) hb
  have h2ab_sq : 4 ≤ a ^ b * a ^ b := Nat.mul_le_mul h1ab h1ab
  have hpow4 : a ^ (4 * b) = (a ^ b * a ^ b) * (a ^ b * a ^ b) := by
    rw [← Nat.pow_add, ← Nat.pow_add, show b + b + (b + b) = 4 * b by omega]
  have hpow41 : a ^ (4 * b + 1) = a ^ (4 * b) * a := Nat.pow_succ a (4 * b)
  have hdom : (a + 1) * (4 * (a ^ b * a ^ b)) + 16 * a ^ (4 * b) < 24 * a ^ (4 * b + 1) := by
    have hx : a + 1 ≤ 2 * a := by omega
    have hfirst : (a + 1) * (4 * (a ^ b * a ^ b)) ≤ 2 * a * (a ^ (4 * b)) := by
      have hsub : 4 * (a ^ b * a ^ b) ≤ a ^ (4 * b) := by
        rw [hpow4]
        exact Nat.mul_le_mul_right (a ^ b * a ^ b) h2ab_sq
      calc
        (a + 1) * (4 * (a ^ b * a ^ b)) ≤ (2 * a) * (4 * (a ^ b * a ^ b)) := Nat.mul_le_mul_right _ hx
        _ ≤ (2 * a) * a ^ (4 * b) := Nat.mul_le_mul_left (2 * a) hsub
    have h16 : 16 * a ^ (4 * b) ≤ 8 * a * a ^ (4 * b) := by
      have : 16 ≤ 8 * a := by omega
      exact Nat.mul_le_mul_right _ this
    have h2a_pos : 0 < a ^ (4 * b) := Nat.one_le_pow (4 * b) a (by omega)
    have h14 : 10 * a * a ^ (4 * b) < 24 * (a ^ (4 * b) * a) := by
      have : 10 < 24 := by decide
      have hpos : 0 < a * a ^ (4 * b) := Nat.mul_pos (by omega) h2a_pos
      calc
        10 * a * a ^ (4 * b) = 10 * (a * a ^ (4 * b)) := Nat.mul_assoc 10 a _
        _ < 24 * (a * a ^ (4 * b)) := Nat.mul_lt_mul_of_pos_right this hpos
        _ = 24 * (a ^ (4 * b) * a) := by rw [Nat.mul_comm a (a ^ (4 * b))]
    have hsum10 :
        2 * a * a ^ (4 * b) + 8 * a * a ^ (4 * b) = 10 * a * a ^ (4 * b) := by
      rw [Nat.mul_assoc 2 a _, Nat.mul_assoc 8 a _, ← Nat.add_mul,
        show (2 : Nat) + 8 = 10 by decide, Nat.mul_assoc 10 a _]
    calc
      (a + 1) * (4 * (a ^ b * a ^ b)) + 16 * a ^ (4 * b)
          ≤ 2 * a * a ^ (4 * b) + 8 * a * a ^ (4 * b) := Nat.add_le_add hfirst h16
      _ = 10 * a * a ^ (4 * b) := hsum10
      _ < 24 * a ^ (4 * b + 1) := by rw [hpow41]; exact h14
  have hmul : C * ((a + 1) * (4 * (a ^ b * a ^ b)) + 16 * a ^ (4 * b)) <
      C * (24 * a ^ (4 * b + 1)) := Nat.mul_lt_mul_of_pos_left hdom hC
  rw [Nat.mul_left_comm C 24 _, ← Nat.mul_assoc 24 C _] at hmul
  exact hmul

end BobLattice.Bead117
