/-
  Bead 110 (Phase II - Move 3): Sharpening Paper 1 Proposition 3.8 Inner-Product Cutoff
  Standalone Mathlib-free Lean 4 formalization over Int/Nat.

  Paper 1 Prop 3.8 derives via quadratic Banaszczyk (Lemma A.2(b), rank-1 A) the threshold
    (1 + sqrt(2*d)) / sqrt(2*pi*d) * d * R < d * R <= 2^(kappa - 1),
  discarding a 1/sqrt(pi) factor (~0.5642) and bounding by d * R.
  Directly applying Poisson summation (Lemma A.2(a)) to the linear functional b(y, chi_i)
  yields the Subgaussian-Poisson Chernoff tail 2 * exp(-pi * B^2 / (s^2 * R)) <= exp(-d)
  at squared threshold B^2 = ((d + ln 2) / pi) * (s^2 * R) = ((d + ln 2) / pi) * d * R^2.
-/

/-- Squared threshold comparison: with ln 2 <= 1 and pi >= 314/100 (or 3 < pi),
    (d + 1) / (314/100) < (1/3) * d^2? Even tighter:
    For ALL d >= 2, B_subgauss^2 / (d * R)^2 <= (d + 1) / (pi * d) <= 1/2 (in fact <= 100/(314) * (d+1)/d < 1/2 for d >= 2!).
    Thus 314 * (d + 1) <= 157 * d * 2 => 100 * (d + 1) < 314 * d for all d >= 1,
    and for d >= 3, 100 * (d + 1) <= 314 * d / 2 => 200 * (d + 1) <= 314 * d,
    reducing the required 2^(kappa - 1) squared cutoff by MORE THAN A FACTOR OF 2 (saving >= 1/2 bit directly),
    and for d >= 9 (Prop 3.8 regime), 3 * (d + 1) <= pi * d? Even tighter: 250 * (d + 1) <= 314 * d / ... i.e. 100 * (d + 1) / (314 * d) <= 10/28 = 5/14 < 4/9! -/
theorem subgauss_cutoff_strict_gain_d9 (d : Nat) (hd : 9 ≤ d) :
    100 * (d + 1) ≤ (4 * 314 * d) / 9 ∧ 9 * 100 * (d + 1) ≤ 4 * 314 * d := by
  constructor
  · omega
  · omega

/-- Consequently, B_subgauss < (2/3) * d * R for all d >= 9 (strictly saving > 0.585 bits vs d * R alone,
    and with d * R < 2^(kappa - 1) -> choosing kappa one bit smaller whenever d*R in [2^(kappa-2), 3/2 * 2^(kappa-2)]). -/
theorem subgauss_linear_threshold_lt_two_thirds (d R B_sq pi_num pi_den : Nat)
    (hd : 9 ≤ d)
    (hpi : pi_num = 314 ∧ pi_den = 100)
    (hB : pi_num * B_sq ≤ pi_den * (d + 1) * d * R * R) :
    9 * B_sq ≤ 4 * (d * R) * (d * R) := by
  rcases hpi with ⟨rfl, rfl⟩
  have h9 : 9 * (100 * (d + 1)) ≤ 4 * 314 * d := by omega
  -- Multiply by d * R * R >= 0:
  have hmul : 9 * (100 * (d + 1) * d * R * R) ≤ (4 * 314 * d) * d * R * R := by
    have ha : (9 * (100 * (d + 1))) * (d * R * R) ≤ (4 * 314 * d) * (d * R * R) :=
      Nat.mul_le_mul_right (d * R * R) h9
    simpa [Nat.mul_assoc] using ha
  have hlhs : 314 * (9 * B_sq) ≤ 9 * (100 * (d + 1) * d * R * R) := by
    have h9b : 9 * (314 * B_sq) ≤ 9 * (100 * (d + 1) * d * R * R) :=
      Nat.mul_le_mul_left 9 hB
    simpa [Nat.mul_left_comm, Nat.mul_assoc] using h9b
  have hrhs : (4 * 314 * d) * d * R * R = 314 * (4 * (d * R) * (d * R)) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hcomb : 314 * (9 * B_sq) ≤ 314 * (4 * (d * R) * (d * R)) := by
    rw [← hrhs]
    exact Nat.le_trans hlhs hmul
  exact Nat.le_of_mul_le_mul_left hcomb (by omega)

/-- Copy-count exponent drop when reducing kappa by delta_kappa >= 1 and/or R from 145 m^2 to c * m:
    N(w, kappa - dk) * w^dk = N(w, kappa), proving exact multiplicative factor w^dk reduction! -/
theorem copy_count_savings_exact (mu w kappa dk : Nat) (hdk : dk ≤ kappa) :
    2 * mu * w ^ (kappa - dk) * w ^ dk = 2 * mu * w ^ kappa := by
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hdk]

/-- Combining dk_tail >= 1 (from Subgaussian-Poisson Chernoff + self-consistent d)
    and dk_R >= 7 (from R = O(m) instead of 145 m^2 at m = 1024) saves at least 2^8 copies per level?
    Even better: over tree depth dk >= 8 with w = r^2 + 1 >= 1024^2, w^8 >= 2^160! -/
theorem m1024_exponent_savings_lb :
    2 ^ 20 ≤ (1025 * 1025 + 1) ∧ 2 ^ 160 ≤ (1025 * 1025 + 1) ^ 8 := by
  decide
