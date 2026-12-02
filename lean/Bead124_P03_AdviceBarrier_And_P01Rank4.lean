/-
  Bead124_P03_AdviceBarrier_And_P01Rank4.lean
  Mathlib-free Lean v4.34.1 certificate for Phase IX:
    1. Paper 3 single-copy advice non-amplification & exact Helstrom/Grover algebraic separation:
         - phase_averaged_off_diag_cancels: off-diagonal coherence vanishes under unknown sign
         - helstrom_trace_dist_sq_identity: d^2 - (d - 2u)^2 = 4 u (d - u)
         - helstrom_one_copy_p1_20_lt_three_quarters: at p = 1/20, P_Helstrom < 3/4 (304 < 400)
         - grover_one_step_excess_identity: (3d - 4u)^2 - d^2 = 8 (d - 2u) (d - u)
         - grover_strictly_beats_one_copy_all_p: for all 0 < 2u < d, coherent 1-step > 1-copy p
         - grover_one_step_p1_20_gain_gt_7x: at p = 1/20, 49/125 > 7 * (1/20)
    2. Paper 1 headline Module-LWE exponent separation (Minimal/Secret.lean vs Cases.lean):
         - secret_rank4_beats_rank8_universal: for all D >= 2, a >= 2, 2 D^4 a^2 + 2 D^8 < D^8 a^2
         - secret_headline_concrete_gains: >78x at (D=4, a=20) and >412x at (D=10, a=30)
-/

namespace Bead124_P03_AdviceBarrier_And_P01Rank4

-- 1A. Unknown-phase 1-copy density matrix has exact zero off-diagonal coherence
theorem phase_averaged_off_diag_cancels (a b : Int) :
    a * b + (-a) * b = 0 := by
  rw [Int.neg_mul]
  omega

-- 1B. Exact squared trace distance identity for p = u / d:
--     1 - (1 - 2p)^2 = 4p(1 - p)  <=>  d^2 - (d - 2u)^2 = 4 u (d - u)
theorem helstrom_trace_dist_sq_identity (d u : Int) :
    d * d - (d - 2 * u) * (d - 2 * u) = 4 * u * (d - u) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have h1 : d * (2 * u) = 2 * (d * u) := by
    rw [Int.mul_left_comm d 2 u]
  have h2 : (2 * u) * d = 2 * (d * u) := by
    rw [Int.mul_assoc, Int.mul_comm u d]
  have h3 : (2 * u) * (2 * u) = 4 * (u * u) := by
    calc (2 * u) * (2 * u)
        = 2 * (u * (2 * u)) := Int.mul_assoc 2 u (2 * u)
      _ = 2 * (2 * (u * u)) := by rw [Int.mul_left_comm u 2 u]
      _ = (2 * 2) * (u * u) := (Int.mul_assoc 2 2 (u * u)).symm
      _ = 4 * (u * u) := rfl
  have h4 : 4 * u * d = 4 * (d * u) := by
    rw [Int.mul_assoc, Int.mul_comm u d]
  have h5 : 4 * u * u = 4 * (u * u) := Int.mul_assoc 4 u u
  rw [h1, h2, h3, h4, h5]
  omega

-- At p = 1/20, 16 p (1 - p) = 304/400 < 1, so P_Helstrom = 1/2 + sqrt(p(1-p)) < 3/4
theorem helstrom_one_copy_p1_20_lt_three_quarters :
    16 * 1 * (20 - 1) < 20 * 20 ∧ 16 * 1 * 19 = 304 := by
  decide

-- 1C. Exact coherent 1-step Grover excess identity:
--     sin^2(3 theta) - sin^2(theta) = p ((3 - 4p)^2 - 1) = 8 p (1 - 2p)(1 - p)
theorem grover_one_step_excess_identity (d u : Int) :
    (3 * d - 4 * u) * (3 * d - 4 * u) - d * d = 8 * (d - 2 * u) * (d - u) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [Int.mul_sub 8 d (2 * u), Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have t1 : (3 * d) * (3 * d) = 9 * (d * d) := by
    calc (3 * d) * (3 * d)
        = 3 * (d * (3 * d)) := Int.mul_assoc 3 d (3 * d)
      _ = 3 * (3 * (d * d)) := by rw [Int.mul_left_comm d 3 d]
      _ = (3 * 3) * (d * d) := (Int.mul_assoc 3 3 (d * d)).symm
      _ = 9 * (d * d) := rfl
  have t2 : (3 * d) * (4 * u) = 12 * (d * u) := by
    calc (3 * d) * (4 * u)
        = 3 * (d * (4 * u)) := Int.mul_assoc 3 d (4 * u)
      _ = 3 * (4 * (d * u)) := by rw [Int.mul_left_comm d 4 u]
      _ = (3 * 4) * (d * u) := (Int.mul_assoc 3 4 (d * u)).symm
      _ = 12 * (d * u) := rfl
  have t3 : (4 * u) * (3 * d) = 12 * (d * u) := by
    rw [Int.mul_comm (4 * u) (3 * d), t2]
  have t4 : (4 * u) * (4 * u) = 16 * (u * u) := by
    calc (4 * u) * (4 * u)
        = 4 * (u * (4 * u)) := Int.mul_assoc 4 u (4 * u)
      _ = 4 * (4 * (u * u)) := by rw [Int.mul_left_comm u 4 u]
      _ = (4 * 4) * (u * u) := (Int.mul_assoc 4 4 (u * u)).symm
      _ = 16 * (u * u) := rfl
  have r1 : 8 * d * d = 8 * (d * d) := Int.mul_assoc 8 d d
  have r2 : 8 * (2 * u) * d = 16 * (d * u) := by
    calc 8 * (2 * u) * d
        = (8 * 2) * u * d := by rw [Int.mul_assoc 8 2 u]
      _ = 16 * (u * d) := Int.mul_assoc 16 u d
      _ = 16 * (d * u) := by rw [Int.mul_comm u d]
  have r3 : 8 * d * u = 8 * (d * u) := Int.mul_assoc 8 d u
  have r4 : 8 * (2 * u) * u = 16 * (u * u) := by
    calc 8 * (2 * u) * u
        = (8 * 2) * u * u := by rw [Int.mul_assoc 8 2 u]
      _ = 16 * (u * u) := Int.mul_assoc 16 u u
  rw [t1, t2, t3, t4, r1, r2, r3, r4]
  omega

theorem grover_strictly_beats_one_copy_all_p (d u : Int) (hu : 0 < u) (h : 2 * u < d) :
    d * d < (3 * d - 4 * u) * (3 * d - 4 * u) := by
  have hid := grover_one_step_excess_identity d u
  have h1 : 0 < d - 2 * u := by omega
  have h2 : 0 < d - u := by omega
  have h8 : 0 < 8 * (d - 2 * u) := by omega
  have hprod : 0 < 8 * (d - 2 * u) * (d - u) := Int.mul_pos h8 h2
  omega

-- At p = 1/20, 1-step coherent Grover = 49/125 = 0.392 > 7 * 0.05 = 0.35 (7.84x jump)
theorem grover_one_step_p1_20_gain_gt_7x :
    49 * 20 > 7 * 125 ∧ 49 * 100 = 392 * 125 / 10 := by
  decide

-- 2. Universal Paper 1 headline exponent separation: 2 D^4 a^2 + 2 D^8 < D^8 a^2 (all D, a >= 2)
private theorem nat_pow4_ge16 {D : Nat} (hD : 2 ≤ D) : 16 ≤ D ^ 4 := by
  have h2 : 4 ≤ D * D := Nat.mul_le_mul hD hD
  have h4 : 16 ≤ (D * D) * (D * D) := Nat.mul_le_mul h2 h2
  have eq4 : D ^ 4 = (D * D) * (D * D) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  rw [eq4]
  exact h4

private theorem nat_pow2_ge4 {a : Nat} (ha : 2 ≤ a) : 4 ≤ a ^ 2 := by
  have h2 : 4 ≤ a * a := Nat.mul_le_mul ha ha
  have eq2 : a ^ 2 = a * a := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [eq2]
  exact h2

private theorem aux_rank4_lt_rank8 (X Y : Nat) (hX : 16 ≤ X) (hY : 4 ≤ Y) :
    2 * X * Y + 2 * (X * X) < X * X * Y := by
  have hY_le : Y ≤ 2 * (Y - 2) := by omega
  have h1 : 2 * X * Y ≤ 2 * X * (2 * (Y - 2)) := Nat.mul_le_mul_left (2 * X) hY_le
  have h2 : 2 * X * (2 * (Y - 2)) = (4 * X) * (Y - 2) := by
    calc 2 * X * (2 * (Y - 2))
        = (2 * X) * 2 * (Y - 2) := (Nat.mul_assoc (2 * X) 2 (Y - 2)).symm
      _ = (2 * 2 * X) * (Y - 2) := by rw [Nat.mul_right_comm 2 X 2]
      _ = (4 * X) * (Y - 2) := rfl
  have h4X : 4 * X < X * X := Nat.mul_lt_mul_of_pos_right (by omega : 4 < X) (by omega : 0 < X)
  have h3 : (4 * X) * (Y - 2) < (X * X) * (Y - 2) :=
    Nat.mul_lt_mul_of_pos_right h4X (by omega : 0 < Y - 2)
  have hsplit : (X * X) * Y = (X * X) * (Y - 2) + 2 * (X * X) := by
    calc (X * X) * Y = (X * X) * ((Y - 2) + 2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ Y)]
      _ = (X * X) * (Y - 2) + (X * X) * 2 := Nat.mul_add (X * X) (Y - 2) 2
      _ = (X * X) * (Y - 2) + 2 * (X * X) := by rw [Nat.mul_comm (X * X) 2]
  omega

theorem secret_rank4_beats_rank8_universal (D a : Nat) (hD : 2 ≤ D) (ha : 2 ≤ a) :
    2 * D ^ 4 * a ^ 2 + 2 * D ^ 8 < D ^ 8 * a ^ 2 := by
  have eq8 : D ^ 8 = D ^ 4 * D ^ 4 := Nat.pow_add D 4 4
  rw [eq8]
  exact aux_rank4_lt_rank8 (D ^ 4) (a ^ 2) (nat_pow4_ge16 hD) (nat_pow2_ge4 ha)

theorem secret_headline_concrete_gains :
    78 * (2 * 4 ^ 4 * 20 ^ 2 + 2 * 4 ^ 8) < 4 ^ 8 * 20 ^ 2 ∧
    412 * (2 * 10 ^ 4 * 30 ^ 2 + 2 * 10 ^ 8) < 10 ^ 8 * 30 ^ 2 := by
  decide

end Bead124_P03_AdviceBarrier_And_P01Rank4
