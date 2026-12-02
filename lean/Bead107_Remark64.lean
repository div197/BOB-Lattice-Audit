/-
  Bead 107: Linear-Algebraic Core of Remark 6.4 (Paper 4)
  Standalone Mathlib-free Lean 4 formalization.
  When one row of x : Fin n -> Fin f -> Int changes from u to v (all other rows fixed),
  x'^T x' - x^T x = v v^T - u u^T (rank <= 2) and its squared Frobenius norm obeys:
  ||x'^T x' - x^T x||_F^2 = ||v||^4 + ||u||^4 - 2 <u, v>^2 <= (||v||^2 + ||u||^2)^2.
-/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    rw [← Int.neg_mul_neg a a]
    exact Int.mul_nonneg hn hn

def sumFin {k : Nat} (g : Fin k → Int) : Int :=
  match k with
  | 0 => 0
  | k' + 1 => sumFin (fun i : Fin k' => g i.castSucc) + g ⟨k', Nat.lt_succ_self k'⟩

theorem sumFin_eq_zero {k : Nat} (d : Fin k → Int) (hd : ∀ i, d i = 0) :
    sumFin d = 0 := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [sumFin]
    rw [ih (fun i => d i.castSucc) (fun i => hd i.castSucc), hd ⟨k', Nat.lt_succ_self k'⟩]
    omega

theorem sumFin_add {k : Nat} (g h : Fin k → Int) :
    sumFin (fun i => g i + h i) = sumFin g + sumFin h := by
  induction k with
  | zero => simp [sumFin]
  | succ k' ih =>
    simp only [sumFin]
    rw [ih (fun i => g i.castSucc) (fun i => h i.castSucc)]
    omega

theorem sumFin_sub {k : Nat} (g h : Fin k → Int) :
    sumFin (fun i => g i - h i) = sumFin g - sumFin h := by
  induction k with
  | zero => simp [sumFin]
  | succ k' ih =>
    simp only [sumFin]
    rw [ih (fun i => g i.castSucc) (fun i => h i.castSucc)]
    omega

theorem sumFin_mul_left {k : Nat} (c : Int) (g : Fin k → Int) :
    sumFin (fun i => c * g i) = c * sumFin g := by
  induction k with
  | zero => simp [sumFin]
  | succ k' ih =>
    simp only [sumFin]
    rw [ih (fun i => g i.castSucc), Int.mul_add]

theorem sumFin_mul_right {k : Nat} (g : Fin k → Int) (c : Int) :
    sumFin (fun i => g i * c) = sumFin g * c := by
  induction k with
  | zero => simp [sumFin]
  | succ k' ih =>
    simp only [sumFin]
    rw [ih (fun i => g i.castSucc), Int.add_mul]

theorem sumFin_nonneg {k : Nat} (g : Fin k → Int) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ sumFin g := by
  induction k with
  | zero => simp [sumFin]
  | succ k' ih =>
    simp only [sumFin]
    have h1 := ih (fun i => g i.castSucc) (fun i => hg i.castSucc)
    have h2 := hg ⟨k', Nat.lt_succ_self k'⟩
    omega

theorem sumFin_single_diff {k : Nat} (g g' : Fin k → Int) (i0 : Fin k)
    (hother : ∀ i, i ≠ i0 → g' i = g i) :
    sumFin g' - sumFin g = g' i0 - g i0 := by
  rw [← sumFin_sub]
  induction k with
  | zero => exact Fin.elim0 i0
  | succ k' ih =>
    simp only [sumFin]
    by_cases hlast : i0 = ⟨k', Nat.lt_succ_self k'⟩
    · subst hlast
      have hzero : sumFin (fun i : Fin k' => g' i.castSucc - g i.castSucc) = 0 :=
        sumFin_eq_zero _ (fun i => by
          have hne : i.castSucc ≠ ⟨k', Nat.lt_succ_self k'⟩ := by
            intro h
            have hlt := i.isLt
            have hv := congrArg Fin.val h
            dsimp [Fin.castSucc] at hv
            omega
          rw [hother i.castSucc hne]; omega)
      omega
    · have hlt : i0.val < k' := by
        have hi := i0.isLt
        have hne : i0.val ≠ k' := fun hv => hlast (Fin.ext hv)
        omega
      let j0 : Fin k' := ⟨i0.val, hlt⟩
      have htail : g' ⟨k', Nat.lt_succ_self k'⟩ - g ⟨k', Nat.lt_succ_self k'⟩ = 0 := by
        have hne : (⟨k', Nat.lt_succ_self k'⟩ : Fin (k' + 1)) ≠ i0 := fun h => hlast h.symm
        rw [hother ⟨k', Nat.lt_succ_self k'⟩ hne]; omega
      have ihstep := ih (fun i => g i.castSucc) (fun i => g' i.castSucc) j0
        (fun i hne => hother i.castSucc (fun h => hne (Fin.ext (by simpa [j0, Fin.castSucc] using congrArg Fin.val h))))
      have hj0 : (j0.castSucc : Fin (k' + 1)) = i0 := Fin.ext rfl
      rw [hj0] at ihstep
      omega

def dotVec {f : Nat} (u v : Fin f → Int) : Int :=
  sumFin (fun a => u a * v a)

def gramMat {n f : Nat} (x : Fin n → Fin f → Int) (a b : Fin f) : Int :=
  sumFin (fun i => x i a * x i b)

def frobSq {f : Nat} (M : Fin f → Fin f → Int) : Int :=
  sumFin (fun a => sumFin (fun b => M a b * M a b))

theorem gram_row_replace {n f : Nat} (x x' : Fin n → Fin f → Int) (i0 : Fin n)
    (hother : ∀ i, i ≠ i0 → x' i = x i) (a b : Fin f) :
    gramMat x' a b - gramMat x a b = x' i0 a * x' i0 b - x i0 a * x i0 b :=
  sumFin_single_diff (fun i => x i a * x i b) (fun i => x' i a * x' i b) i0
    (fun i hi => by simp only [hother i hi])

private theorem entry_sq_expand (va vb ua ub : Int) :
    (va * vb - ua * ub) * (va * vb - ua * ub) =
      (va * va) * (vb * vb) + ((ua * ua) * (ub * ub) - (2 * (ua * va)) * (ub * vb)) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have e1 : (va * vb) * (va * vb) = (va * va) * (vb * vb) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have e2 : (ua * ub) * (ua * ub) = (ua * ua) * (ub * ub) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have e3 : (va * vb) * (ua * ub) = (ua * va) * (ub * vb) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have e4 : (ua * ub) * (va * vb) = (ua * va) * (ub * vb) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  rw [e1, e2, e3, e4, Int.mul_assoc 2 (ua * va) (ub * vb)]
  omega

/-- Exact Frobenius norm of a rank-<=2 difference v v^T - u u^T. -/
theorem frobSq_rank2 {f : Nat} (u v : Fin f → Int) :
    frobSq (fun a b => v a * v b - u a * u b) =
      dotVec v v * dotVec v v + dotVec u u * dotVec u u - 2 * (dotVec u v * dotVec u v) := by
  unfold frobSq dotVec
  have hinner : ∀ a : Fin f,
      sumFin (fun b => (v a * v b - u a * u b) * (v a * v b - u a * u b)) =
        (v a * v a) * sumFin (fun b => v b * v b) +
        ((u a * u a) * sumFin (fun b => u b * u b) -
          (2 * (u a * v a)) * sumFin (fun b => u b * v b)) := by
    intro a
    have hpt : (fun b => (v a * v b - u a * u b) * (v a * v b - u a * u b)) =
        (fun b => (v a * v a) * (v b * v b) +
          ((u a * u a) * (u b * u b) - (2 * (u a * v a)) * (u b * v b))) := by
      funext b
      exact entry_sq_expand (v a) (v b) (u a) (u b)
    rw [hpt, sumFin_add, sumFin_sub, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
  rw [congrArg sumFin (funext hinner)]
  rw [sumFin_add, sumFin_sub, sumFin_mul_right, sumFin_mul_right]
  have hlhs : sumFin (fun a => (2 * (u a * v a)) * sumFin (fun b => u b * v b)) =
      2 * (sumFin (fun a => u a * v a) * sumFin (fun b => u b * v b)) := by
    have hfac : (fun a => (2 * (u a * v a)) * sumFin (fun b => u b * v b)) =
        (fun a => 2 * ((u a * v a) * sumFin (fun b => u b * v b))) := by
      funext a; exact Int.mul_assoc 2 (u a * v a) _
    rw [hfac, sumFin_mul_left, sumFin_mul_right]
  rw [hlhs]
  omega

/-- Remark 6.4 quantitative core: ||x'^T x' - x^T x||_F^2 <= (||v||^2 + ||u||^2)^2. -/
theorem remark64_row_decoupling_bound {n f : Nat}
    (x x' : Fin n → Fin f → Int) (i0 : Fin n)
    (hother : ∀ i, i ≠ i0 → x' i = x i) :
    frobSq (fun a b => gramMat x' a b - gramMat x a b) ≤
      (dotVec (x' i0) (x' i0) + dotVec (x i0) (x i0)) *
      (dotVec (x' i0) (x' i0) + dotVec (x i0) (x i0)) := by
  have hdiff : (fun a b => gramMat x' a b - gramMat x a b) =
      (fun a b => x' i0 a * x' i0 b - x i0 a * x i0 b) := by
    funext a b
    exact gram_row_replace x x' i0 hother a b
  rw [hdiff, frobSq_rank2]
  have hcs : 0 ≤ dotVec (x i0) (x' i0) * dotVec (x i0) (x' i0) := int_sq_nonneg _
  have hv_nn : 0 ≤ dotVec (x' i0) (x' i0) :=
    sumFin_nonneg _ (fun a => int_sq_nonneg _)
  have hu_nn : 0 ≤ dotVec (x i0) (x i0) :=
    sumFin_nonneg _ (fun a => int_sq_nonneg _)
  have hcross : 0 ≤ 2 * (dotVec (x' i0) (x' i0) * dotVec (x i0) (x i0)) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg hv_nn hu_nn)
  have hsq : (dotVec (x' i0) (x' i0) + dotVec (x i0) (x i0)) *
      (dotVec (x' i0) (x' i0) + dotVec (x i0) (x i0)) =
      dotVec (x' i0) (x' i0) * dotVec (x' i0) (x' i0) +
      dotVec (x i0) (x i0) * dotVec (x i0) (x i0) +
      2 * (dotVec (x' i0) (x' i0) * dotVec (x i0) (x i0)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    rw [Int.mul_comm (dotVec (x i0) (x i0)) (dotVec (x' i0) (x' i0))]
    omega
  omega
