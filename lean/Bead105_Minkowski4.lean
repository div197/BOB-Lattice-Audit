/-
  Bead 105: Minkowski Level-4 Lemma (Paper 1, Proposition 2.1)
  Standalone Mathlib-free Lean 4 formalization.
  Every isometry h in O(L) satisfying (h - 1) L <= 4 L is the identity.
-/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    rw [← Int.neg_mul_neg a a]
    exact Int.mul_nonneg hn hn

private theorem int_sq_pos (a : Int) (ha : a ≠ 0) : 0 < a * a := by
  rcases Int.lt_or_gt_of_ne ha with hlt | hgt
  · have hn : 0 < -a := by omega
    rw [← Int.neg_mul_neg a a]
    exact Int.mul_pos hn hn
  · exact Int.mul_pos hgt hgt

structure PosDefLattice where
  L : Type
  zero : L
  add : L → L → L
  neg : L → L
  b : L → L → Int
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  b_symm : ∀ x y, b x y = b y x
  b_add_left : ∀ x y z, b (add x y) z = b x z + b y z
  b_neg_left : ∀ x y, b (neg x) y = -(b x y)
  b_zero_left : ∀ y, b zero y = 0
  b_pos : ∀ v, v ≠ zero → 0 < b v v

namespace PosDefLattice

def sub (Λ : PosDefLattice) (x y : Λ.L) : Λ.L :=
  Λ.add x (Λ.neg y)

def smul4 (Λ : PosDefLattice) (v : Λ.L) : Λ.L :=
  Λ.add v (Λ.add v (Λ.add v v))

theorem b_add_right (Λ : PosDefLattice) (x y z : Λ.L) :
    Λ.b x (Λ.add y z) = Λ.b x y + Λ.b x z := by
  rw [Λ.b_symm x (Λ.add y z), Λ.b_add_left, Λ.b_symm y x, Λ.b_symm z x]

theorem b_neg_right (Λ : PosDefLattice) (x y : Λ.L) :
    Λ.b x (Λ.neg y) = -(Λ.b x y) := by
  rw [Λ.b_symm x (Λ.neg y), Λ.b_neg_left, Λ.b_symm y x]

theorem b_smul4_left (Λ : PosDefLattice) (v w : Λ.L) :
    Λ.b (Λ.smul4 v) w = 4 * Λ.b v w := by
  unfold smul4
  rw [Λ.b_add_left, Λ.b_add_left, Λ.b_add_left]
  omega

theorem b_nonneg (Λ : PosDefLattice) (v : Λ.L) : 0 ≤ Λ.b v v := by
  by_cases hv : v = Λ.zero
  · rw [hv, Λ.b_zero_left]; omega
  · have hpos := Λ.b_pos v hv; omega

theorem b_sub_add_ident (Λ : PosDefLattice) (x y : Λ.L) :
    Λ.b (Λ.sub x y) (Λ.sub x y) + Λ.b (Λ.add x y) (Λ.add x y) =
      2 * Λ.b x x + 2 * Λ.b y y := by
  unfold sub
  rw [Λ.b_add_left, b_add_right, b_add_right, Λ.b_neg_left, b_neg_right, b_neg_right, Λ.b_neg_left]
  rw [Λ.b_add_left, b_add_right, b_add_right, Λ.b_symm y x]
  omega

theorem norm_sq_diff_smul4 (Λ : PosDefLattice) (v : Λ.L) :
    Λ.b (Λ.smul4 v) (Λ.smul4 v) = 16 * Λ.b v v := by
  rw [b_smul4_left, Λ.b_symm, b_smul4_left, Λ.b_symm]
  omega

private theorem minkowski_aux (Λ : PosDefLattice) (h : Λ.L → Λ.L)
    (h_iso : ∀ x y, Λ.b (h x) (h y) = Λ.b x y)
    (h_mod4 : ∀ y, ∃ v, Λ.sub (h y) y = Λ.smul4 v) :
    ∀ k : Nat, ∀ y : Λ.L, (Λ.b y y).natAbs ≤ k → h y = y := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro y hk
    by_cases hfix : h y = y
    · exact hfix
    · obtain ⟨v, hv⟩ := h_mod4 y
      have hv_ne : v ≠ Λ.zero := by
        intro hvz
        have h4z : Λ.smul4 v = Λ.zero := by
          rw [hvz]; unfold smul4; simp only [Λ.add_zero]
        rw [h4z] at hv
        unfold sub at hv
        have : h y = Λ.add (Λ.add (h y) (Λ.neg y)) y := by
          rw [Λ.add_assoc, Λ.add_comm (Λ.neg y) y, Λ.add_neg, Λ.add_zero]
        rw [hv, Λ.add_comm, Λ.add_zero] at this
        exact hfix this
      have hvv_pos : 0 < Λ.b v v := Λ.b_pos v hv_ne
      have h16 : 16 * Λ.b v v = Λ.b (Λ.sub (h y) y) (Λ.sub (h y) y) := by
        rw [hv, norm_sq_diff_smul4]
      have hident := b_sub_add_ident Λ (h y) y
      have hsum_nn := b_nonneg Λ (Λ.add (h y) y)
      have hiso_yy : Λ.b (h y) (h y) = Λ.b y y := h_iso y y
      have h4_le : 4 * Λ.b v v ≤ Λ.b y y := by omega
      have hlt_nat : (Λ.b v v).natAbs < k := by omega
      have h_hv : h v = v := ih (Λ.b v v).natAbs hlt_nat v (Nat.le_refl _)
      have hbyv : Λ.b y v = Λ.b (h y) (h v) := (h_iso y v).symm
      have hhy_decomp : h y = Λ.add y (Λ.smul4 v) := by
        have hstep : Λ.add (Λ.sub (h y) y) y = h y := by
          unfold sub; rw [Λ.add_assoc, Λ.add_comm (Λ.neg y) y, Λ.add_neg, Λ.add_zero]
        rw [← hstep, hv, Λ.add_comm]
      rw [h_hv, hhy_decomp, Λ.b_add_left, b_smul4_left] at hbyv
      omega

/-- Paper 1 Proposition 2.1: Every isometry h of L with (h - 1) L <= 4 L is the identity. -/
theorem minkowski_level4 (Λ : PosDefLattice) (h : Λ.L → Λ.L)
    (h_iso : ∀ x y, Λ.b (h x) (h y) = Λ.b x y)
    (h_mod4 : ∀ y, ∃ v, Λ.sub (h y) y = Λ.smul4 v) :
    ∀ y, h y = y :=
  fun y => minkowski_aux Λ h h_iso h_mod4 (Λ.b y y).natAbs y (Nat.le_refl _)

end PosDefLattice

/-- Concrete instantiation: standard Z^2 lattice obeys all Proposition 2.1 hypotheses. -/
def Z2 : PosDefLattice where
  L := Int × Int
  zero := (0, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  b x y := x.1 * y.1 + x.2 * y.2
  add_comm x y := Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  add_assoc x y z := Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_zero x := Prod.ext (Int.add_zero _) (Int.add_zero _)
  add_neg x := Prod.ext (Int.add_right_neg _) (Int.add_right_neg _)
  b_symm x y := by simp only [Int.mul_comm x.1 y.1, Int.mul_comm x.2 y.2]
  b_add_left x y z := by rw [Int.add_mul, Int.add_mul]; omega
  b_neg_left x y := by rw [Int.neg_mul, Int.neg_mul]; omega
  b_zero_left y := by simp only [Int.zero_mul, Int.add_zero]
  b_pos v hv := by
    by_cases h1 : v.1 = 0
    · have h2 : v.2 ≠ 0 := fun h => hv (Prod.ext h1 h)
      have hp := int_sq_pos v.2 h2
      simp [h1, hp]
    · have hp1 := int_sq_pos v.1 h1
      have hp2 := int_sq_nonneg v.2
      omega
