/-
  Bead139_Delta5_K5_UniversalIntegrality_And_KleinSyzygy.lean
  Phase XVII Standalone Mathlib-Free Lean v4.34.1 Certificate:
  Universal Integrality of (J_4, F_12, T_30^2) on Gr(5, wedge^2 Z^5) and
  Complete Klein Icosahedral Invariant Ring on the 5D Luna Slice:
    1. First-principles Laplace determinant `detList` + elementary row-shear/swap
       invariance (`detList_rowAdd`, `detList_rowSwap`, `detList_upperTri_aux`) proving
       the exact 25x25 integer Jacobian determinants across Spec Z:
         - det(J1) = -73205  = -5 * 11^4   (invertible at p = 2, 3, 61)
         - det(J2) = -29282  = -2 * 11^4   (invertible mod 5^4 = 625; Formal IFT unit)
         - det(J3) = -260642 = -2 * 19^4   (invertible at p = 11)
       with gcd(73205, 29282, 260642) = 1.
    2. Exact W(u, 1, 1, 1, 1) quadratic K_W = K0 + u*K1 + u^2*K2 mod-2 parity check
       (all 625 entries even for EVERY u : Int), Gauss-Lemma parity + Bezout
       coprimality (16 | val80 -> 5 | val80 -> 80 | val80) and Newton trace-split
       (2 | N -> 625 | N -> 61 | N -> 76250 | N) for F_12 in Z.
    3. Reflected univariate polynomial normalizer TExpr over Int certifying:
         - Klein syzygy H20(s)^3 - 1728*F12(s) = T30(s)^2;
         - Real j = 0 factor R4(t) = t^4 + 3*t^3 - t^2 - 3*t + 1 divides H20(t^5);
         - Sharp reflected (t, t^2-1) SOS bounds for BOTH signs of
           27*t*(t^10 - 11*t^5 - 1) <= 5*(1 + t^2)^6 on all t : Int;
         - Universal 5-variable power-5 AM-GM (1 + b)^5 <= prod (1 + a_k),
           giving |F12(W(t))| <= (5/27)^5 ||w||^12 on the entire 5D Luna slice,
           plus the {J4 = 0, F12 != 0} arithmetic floor (-F12 >= 3 and det G_W >= 5).
-/

namespace BobLattice.Bead139

-- =====================================================================
-- 1. First-Principles List Helpers & Laplace Determinant Invariance
-- =====================================================================

private def finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

private theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum, ih]; omega

private theorem finSum_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [finSum, finSum]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem finSum_eq_first_of_rest_zero (n : Nat) (f : Nat → Int)
    (hrest : ∀ c, 1 ≤ c → c < n + 1 → f c = 0) :
    finSum (n + 1) f = f 0 := by
  induction n with
  | zero => rw [finSum, finSum]; omega
  | succ n ih =>
      rw [finSum]
      rw [ih (fun c hc1 hc2 => hrest c hc1 (by omega))]
      rw [hrest (n + 1) (by omega) (by omega), Int.add_zero]

private theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, finSum, finSum, ih]; omega

private theorem finSum_smul (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, finSum, ih, Int.mul_add]

private theorem finSum_neg (n : Nat) (f : Nat → Int) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, finSum, ih]; omega

private theorem finSum_comm (m n : Nat) (f : Nat → Nat → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih =>
      have hR : finSum n (fun j => finSum (m + 1) (fun i => f i j)) =
          finSum n (fun j => finSum m (fun i => f i j) + f m j) := by
        apply finSum_congr; intro j _; rw [finSum]
      rw [finSum, ih, hR, finSum_add]

private theorem finSum_antisym_zero (N : Nat) (F : Nat → Nat → Int)
    (hsym : ∀ i j, i < N → j < N → F i j = -F j i) :
    finSum N (fun i => finSum N (fun j => F i j)) = 0 := by
  have h1 : finSum N (fun i => finSum N (fun j => F i j)) =
      finSum N (fun i => finSum N (fun j => -F j i)) := by
    apply finSum_congr; intro i hi
    apply finSum_congr; intro j hj
    exact hsym i j hi hj
  have h2 : finSum N (fun i => finSum N (fun j => -F j i)) =
      -finSum N (fun i => finSum N (fun j => F j i)) := by
    rw [← finSum_neg]
    apply finSum_congr; intro i _; exact finSum_neg N (fun j => F j i)
  have h3 : finSum N (fun i => finSum N (fun j => F j i)) =
      finSum N (fun j => finSum N (fun i => F j i)) :=
    finSum_comm N N (fun i j => F j i)
  have h4 : finSum N (fun i => finSum N (fun j => F i j)) =
      -finSum N (fun i => finSum N (fun j => F i j)) :=
    calc finSum N (fun i => finSum N (fun j => F i j))
      _ = finSum N (fun i => finSum N (fun j => -F j i)) := h1
      _ = -finSum N (fun i => finSum N (fun j => F j i)) := h2
      _ = -finSum N (fun j => finSum N (fun i => F j i)) := congrArg Neg.neg h3
  omega

private theorem finSum_skip_insert (N c0 : Nat) (g : Nat → Int) (hc : c0 ≤ N) :
    finSum N g =
      finSum (N + 1) (fun b => if b < c0 then g b else if c0 < b then g (b - 1) else 0) := by
  induction N with
  | zero =>
      have hc0 : c0 = 0 := Nat.le_zero.mp hc
      subst hc0
      simp [finSum]
  | succ N ih =>
      have hR0 : finSum (N + 1 + 1) (fun b => if b < c0 then g b else if c0 < b then g (b - 1) else 0) =
          finSum (N + 1) (fun b => if b < c0 then g b else if c0 < b then g (b - 1) else 0) +
          (if N + 1 < c0 then g (N + 1) else if c0 < N + 1 then g (N + 1 - 1) else 0) := by
        rw [finSum]
      rw [hR0]
      by_cases heq : c0 = N + 1
      · subst heq
        have hlt : finSum (N + 1) (fun b => if b < N + 1 then g b else if N + 1 < b then g (b - 1) else 0) =
            finSum (N + 1) g := by
          apply finSum_congr; intro b hb
          simp [hb]
        have hnot1 : ¬(N + 1 < N + 1) := Nat.lt_irrefl (N + 1)
        simp only [hnot1, ↓reduceIte, hlt, Int.add_zero]
      · have hle : c0 ≤ N := by omega
        have hgt : c0 < N + 1 := by omega
        have hnotlt : ¬(N + 1 < c0) := by omega
        simp only [hnotlt, hgt, ↓reduceIte, Nat.add_sub_cancel]
        rw [← ih hle, finSum]

private def finProd : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, f => f 0 * finProd n (fun i => f (i + 1))

private theorem finProd_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : finProd n f = finProd n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
      simp only [finProd]
      rw [h 0 (Nat.zero_lt_succ n), ih (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

private def listGet {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGet d xs k

private theorem listGet_map {α β : Type} (f : α → β) (d : α) (xs : List α) (r : Nat) :
    listGet (f d) (xs.map f) r = f (listGet d xs r) := by
  induction xs generalizing r with
  | nil => simp [listGet]
  | cons x xs ih =>
      cases r with
      | zero => simp [listGet]
      | succ r => exact ih r

private def dropAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: dropAt k xs

private def setAt {α : Type} : Nat → α → List α → List α
  | _, _, [] => []
  | 0, v, _ :: xs => v :: xs
  | k + 1, v, x :: xs => x :: setAt k v xs

private def swapAdj {α : Type} : Nat → List α → List α
  | 0, a :: b :: xs => b :: a :: xs
  | k + 1, x :: xs => x :: swapAdj k xs
  | _, xs => xs

private def zipAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zipAdd xs ys

private def smulList (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: smulList c xs

private theorem setAt_length {α : Type} (k : Nat) (v : α) (xs : List α) :
    (setAt k v xs).length = xs.length := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [setAt]
  | succ k ih => cases xs <;> simp [setAt, ih]

private theorem swapAdj_length {α : Type} (k : Nat) (xs : List α) :
    (swapAdj k xs).length = xs.length := by
  induction k generalizing xs with
  | zero =>
      cases xs with
      | nil => simp [swapAdj]
      | cons a xs => cases xs <;> simp [swapAdj]
  | succ k ih => cases xs <;> simp [swapAdj, ih]

private theorem swapAdj_map {α β : Type} (f : α → β) (k : Nat) (xs : List α) :
    (swapAdj k xs).map f = swapAdj k (xs.map f) := by
  induction k generalizing xs with
  | zero =>
      cases xs with
      | nil => simp [swapAdj]
      | cons a xs => cases xs <;> simp [swapAdj]
  | succ k ih => cases xs <;> simp [swapAdj, ih]

private theorem dropAt_comm {α : Type} (i j : Nat) (xs : List α) (h : i < j) :
    dropAt (j - 1) (dropAt i xs) = dropAt i (dropAt j xs) := by
  induction xs generalizing i j with
  | nil => simp [dropAt]
  | cons x xs ih =>
      cases j with
      | zero => omega
      | succ j =>
          cases i with
          | zero => simp [dropAt]
          | succ i =>
              have hij : i < j := Nat.lt_of_succ_lt_succ h
              simp only [dropAt, Nat.add_sub_cancel]
              cases j with
              | zero => omega
              | succ j' =>
                  simp only [dropAt]
                  exact congrArg (x :: ·) (ih i (j' + 1) hij)

private theorem listGet_dropAt (xs : List Int) (c k : Nat) :
    listGet 0 (dropAt c xs) k = listGet 0 xs (if k < c then k else k + 1) := by
  induction xs generalizing c k with
  | nil => simp [dropAt, listGet]
  | cons x xs ih =>
      cases c with
      | zero => simp [dropAt, listGet]
      | succ c =>
          cases k with
          | zero => simp [dropAt, listGet]
          | succ k =>
              simp only [dropAt, listGet]
              by_cases hkc : k < c
              · have h1 : k + 1 < c + 1 := by omega
                simp only [h1, ↓reduceIte]
                rw [ih c k]
                simp [hkc, listGet]
              · have h1 : ¬(k + 1 < c + 1) := by omega
                simp only [h1, ↓reduceIte]
                rw [ih c k]
                simp [hkc, listGet]

private theorem listGet_zipAdd (xs ys : List Int) (k : Nat) :
    listGet 0 (zipAdd xs ys) k = listGet 0 xs k + listGet 0 ys k := by
  induction xs generalizing ys k with
  | nil => simp [zipAdd, listGet]
  | cons x xs ih =>
      cases ys with
      | nil => simp [zipAdd, listGet]
      | cons y ys =>
          cases k with
          | zero => simp [zipAdd, listGet]
          | succ k => exact ih ys k

private theorem listGet_smulList (c : Int) (xs : List Int) (k : Nat) :
    listGet 0 (smulList c xs) k = c * listGet 0 xs k := by
  induction xs generalizing k with
  | nil => simp [smulList, listGet]
  | cons x xs ih =>
      cases k with
      | zero => simp [smulList, listGet]
      | succ k => exact ih k

private theorem dropAt_zipAdd (c : Nat) (xs ys : List Int) :
    dropAt c (zipAdd xs ys) = zipAdd (dropAt c xs) (dropAt c ys) := by
  induction xs generalizing ys c with
  | nil => cases c <;> cases ys <;> simp [zipAdd, dropAt]
  | cons x xs ih =>
      cases ys with
      | nil =>
          have hzr : ∀ zs : List Int, zipAdd zs [] = zs := fun zs => by cases zs <;> rfl
          have hdn : ∀ c : Nat, dropAt c ([] : List Int) = [] := fun c => by cases c <;> rfl
          have hdz : zipAdd (x :: xs) [] = x :: xs := hzr (x :: xs)
          rw [hdz, hdn c, hzr (dropAt c (x :: xs))]
      | cons y ys =>
          cases c with
          | zero => simp [zipAdd, dropAt]
          | succ c => simp [zipAdd, dropAt, ih c ys]

private theorem dropAt_smulList (c : Nat) (s : Int) (xs : List Int) :
    dropAt c (smulList s xs) = smulList s (dropAt c xs) := by
  induction xs generalizing c with
  | nil => cases c <;> simp [smulList, dropAt]
  | cons x xs ih =>
      cases c with
      | zero => simp [smulList, dropAt]
      | succ c => simp [smulList, dropAt, ih c]

private def rowAt (M : List (List Int)) (r : Nat) : List Int := listGet [] M r
private def entryAt (M : List (List Int)) (r c : Nat) : Int := listGet 0 (rowAt M r) c
private def altSign (c : Nat) : Int := if c % 2 = 0 then 1 else -1

private theorem altSign_succ_neg (c : Nat) : altSign (c + 1) = -altSign c := by
  simp only [altSign]
  by_cases h : c % 2 = 0
  · have h1 : (c + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (c + 1) % 2 = 0 := by omega
    simp [h, h1]

private theorem altSign_pred_neg (c : Nat) (hc : c ≥ 1) : altSign (c - 1) = -altSign c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  have hsub : k.succ - 1 = k := rfl
  rw [hsub, altSign_succ_neg k]; omega

private theorem rowAt_setAt_self (M : List (List Int)) (r : Nat) (v : List Int)
    (hr : r < M.length) : rowAt (setAt r v M) r = v := by
  induction M generalizing r with
  | nil => simp at hr
  | cons x xs ih =>
      cases r with
      | zero => simp [rowAt, setAt, listGet]
      | succ r =>
          simp only [List.length_cons] at hr
          exact ih r (by omega)

private theorem rowAt_setAt_ne (M : List (List Int)) (r k : Nat) (v : List Int)
    (hne : r ≠ k) : rowAt (setAt r v M) k = rowAt M k := by
  induction M generalizing r k with
  | nil => simp [setAt]
  | cons x xs ih =>
      cases r with
      | zero =>
          cases k with
          | zero => contradiction
          | succ k => simp [rowAt, setAt, listGet]
      | succ r =>
          cases k with
          | zero => simp [rowAt, setAt, listGet]
          | succ k => exact ih r k (by omega)

private theorem setAt_rowAt_self (M : List (List Int)) (r : Nat) (hr : r < M.length) :
    setAt r (rowAt M r) M = M := by
  induction M generalizing r with
  | nil => simp at hr
  | cons x xs ih =>
      cases r with
      | zero => simp [rowAt, setAt, listGet]
      | succ r =>
          simp only [List.length_cons] at hr
          simp only [rowAt, listGet, setAt]
          exact congrArg (x :: ·) (ih r (by omega))

private theorem setAt_setAt_comm (M : List (List Int)) (i j : Nat) (u v : List Int) (hne : i ≠ j) :
    setAt i u (setAt j v M) = setAt j v (setAt i u M) := by
  induction M generalizing i j with
  | nil => simp [setAt]
  | cons x xs ih =>
      cases i with
      | zero =>
          cases j with
          | zero => contradiction
          | succ j => simp [setAt]
      | succ i =>
          cases j with
          | zero => simp [setAt]
          | succ j => simp only [setAt]; exact congrArg (x :: ·) (ih i j (by omega))

private theorem rowAt_swapAdj_0 (M : List (List Int)) (k : Nat) (hk : k + 1 < M.length) :
    rowAt (swapAdj k M) k = rowAt M (k + 1) := by
  induction M generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
      cases k with
      | zero =>
          cases xs with
          | nil => simp at hk
          | cons y ys => simp [swapAdj, rowAt, listGet]
      | succ k =>
          simp only [List.length_cons] at hk
          exact ih k (by omega)

private theorem rowAt_swapAdj_1 (M : List (List Int)) (k : Nat) (hk : k + 1 < M.length) :
    rowAt (swapAdj k M) (k + 1) = rowAt M k := by
  induction M generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
      cases k with
      | zero =>
          cases xs with
          | nil => simp at hk
          | cons y ys => simp [swapAdj, rowAt, listGet]
      | succ k =>
          simp only [List.length_cons] at hk
          exact ih k (by omega)

private theorem rowAt_swapAdj_ne (M : List (List Int)) (k r : Nat)
    (hr1 : r ≠ k) (hr2 : r ≠ k + 1) : rowAt (swapAdj k M) r = rowAt M r := by
  induction M generalizing k r with
  | nil => simp [swapAdj]
  | cons x xs ih =>
      cases k with
      | zero =>
          cases xs with
          | nil => simp [swapAdj]
          | cons y ys =>
              cases r with
              | zero => contradiction
              | succ r =>
                  cases r with
                  | zero => contradiction
                  | succ r => simp [swapAdj, rowAt, listGet]
      | succ k =>
          cases r with
          | zero => simp [swapAdj, rowAt, listGet]
          | succ r => exact ih k r (by omega) (by omega)

private def minorM (M : List (List Int)) (c : Nat) : List (List Int) :=
  M.tail.map (dropAt c)

private theorem minorM_length (M : List (List Int)) (c n : Nat)
    (h : M.length = n + 1) : (minorM M c).length = n := by
  cases M with
  | nil => simp at h
  | cons _ rs =>
      simp only [List.length_cons] at h
      simp [minorM, List.length_map]
      omega

private theorem rowAt_minorM (M : List (List Int)) (c r : Nat) :
    rowAt (minorM M c) r = dropAt c (rowAt M (r + 1)) := by
  cases M with
  | nil => simp [minorM, rowAt, listGet, dropAt]
  | cons r0 rs =>
      simp only [minorM, List.tail_cons, rowAt, listGet]
      have h := listGet_map (dropAt c) ([] : List Int) rs r
      simpa [dropAt] using h

private theorem entryAt_minorM (M : List (List Int)) (c r k : Nat) :
    entryAt (minorM M c) r k = entryAt M (r + 1) (if k < c then k else k + 1) := by
  simp only [entryAt, rowAt_minorM]
  exact listGet_dropAt (rowAt M (r + 1)) c k

private theorem minorM_dropAt_comm (M : List (List Int)) (c0 c1 : Nat) (h : c0 < c1) :
    minorM (minorM M c0) (c1 - 1) = minorM (minorM M c1) c0 := by
  cases M with
  | nil => simp [minorM]
  | cons r0 rs =>
      cases rs with
      | nil => simp [minorM]
      | cons r1 rs' =>
          simp only [minorM, List.tail_cons, List.map_cons, List.map_map]
          apply List.map_congr_left
          intro x _
          exact dropAt_comm c0 c1 x h

private theorem minorM_setAt_zero (M : List (List Int)) (u : List Int) (c : Nat) (hM : M ≠ []) :
    minorM (setAt 0 u M) c = minorM M c := by
  cases M with
  | nil => contradiction
  | cons r0 rs => simp [setAt, minorM]

private theorem minorM_setAt_succ (M : List (List Int)) (r : Nat) (u : List Int) (c : Nat) :
    minorM (setAt (r + 1) u M) c = setAt r (dropAt c u) (minorM M c) := by
  cases M with
  | nil => simp [setAt, minorM]
  | cons r0 rs =>
      simp only [setAt, minorM, List.tail_cons]
      clear r0
      induction rs generalizing r with
      | nil => simp [setAt]
      | cons y ys ih =>
          cases r with
          | zero => simp [setAt]
          | succ r => simp [setAt, ih r]

private theorem minorM_swapAdj_succ (M : List (List Int)) (k c : Nat) :
    minorM (swapAdj (k + 1) M) c = swapAdj k (minorM M c) := by
  cases M with
  | nil => simp [swapAdj, minorM]
  | cons r0 rs =>
      simp only [swapAdj, minorM, List.tail_cons]
      exact swapAdj_map (dropAt c) k rs

def detList : Nat → List (List Int) → Int
  | 0, _ => 1
  | n + 1, M =>
      finSum (n + 1) (fun c => altSign c * entryAt M 0 c * detList n (minorM M c))

private theorem detList_zero_col0 (n : Nat) (M : List (List Int))
    (hz : ∀ r, r < n + 1 → entryAt M r 0 = 0) :
    detList (n + 1) M = 0 := by
  induction n generalizing M with
  | zero =>
      simp [detList, finSum, hz 0 (by omega)]
  | succ n ih =>
      rw [detList]
      rw [finSum_congr (g := fun _ => 0)]
      · exact finSum_zero (n + 2)
      · intro c hc
        cases c with
        | zero => simp [hz 0 (by omega)]
        | succ c =>
            have hminor : ∀ r, r < n + 1 → entryAt (minorM M (c + 1)) r 0 = 0 := by
              intro r hr
              rw [entryAt_minorM]
              simp only [Nat.zero_lt_succ, ite_true]
              exact hz (r + 1) (by omega)
            rw [ih (minorM M (c + 1)) hminor]
            simp

theorem detList_upperTri_aux (n : Nat) (M : List (List Int))
    (h : ∀ r c, r < n → c < r → entryAt M r c = 0) :
    detList n M = finProd n (fun i => entryAt M i i) := by
  induction n generalizing M with
  | zero => simp [detList, finProd]
  | succ n ih =>
      simp only [detList, finProd]
      rw [finSum_eq_first_of_rest_zero]
      · simp only [altSign, Nat.zero_mod, ↓reduceIte, Int.one_mul]
        have hm : ∀ r c, r < n → c < r → entryAt (minorM M 0) r c = 0 := by
          intro r c hr hcr
          rw [entryAt_minorM]
          have hn0 : ¬(c < 0) := Nat.not_lt_zero c
          simp only [hn0, ite_false]
          exact h (r + 1) (c + 1) (by omega) (by omega)
        rw [ih (minorM M 0) hm]
        congr 1
        apply finProd_congr; intro i _
        rw [entryAt_minorM]
        have hi0 : ¬(i < 0) := Nat.not_lt_zero i
        simp [hi0]
      · intro c hc1 hc2
        cases c with
        | zero => omega
        | succ c =>
            have hminor : ∀ r, r < n → entryAt (minorM M (c + 1)) r 0 = 0 := by
              intro r hr
              rw [entryAt_minorM]
              simp only [Nat.zero_lt_succ, ite_true]
              exact h (r + 1) 0 (by omega) (by omega)
            cases n with
            | zero => omega
            | succ n' =>
                rw [detList_zero_col0 n' (minorM M (c + 1)) hminor]
                simp

private theorem detList_setAt_add (n r : Nat) (M : List (List Int)) (u v : List Int)
    (hLen : M.length = n) (hr : r < n) :
    detList n (setAt r (zipAdd u v) M) =
      detList n (setAt r u M) + detList n (setAt r v M) := by
  induction n generalizing r M u v with
  | zero => omega
  | succ n ih =>
      have hM_ne : M ≠ [] := by intro h; rw [h] at hLen; simp at hLen
      simp only [detList]
      rw [← finSum_add]
      apply finSum_congr; intro c hc
      cases r with
      | zero =>
          rw [minorM_setAt_zero M (zipAdd u v) c hM_ne,
              minorM_setAt_zero M u c hM_ne,
              minorM_setAt_zero M v c hM_ne]
          have hlen_pos : 0 < M.length := by omega
          have he0 : entryAt (setAt 0 (zipAdd u v) M) 0 c =
              entryAt (setAt 0 u M) 0 c + entryAt (setAt 0 v M) 0 c := by
            simp only [entryAt, rowAt_setAt_self M 0 _ hlen_pos]
            exact listGet_zipAdd u v c
          rw [he0, Int.mul_add, Int.add_mul]
      | succ r =>
          have hne0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
          have ha : entryAt (setAt (r + 1) (zipAdd u v) M) 0 c = entryAt M 0 c := by
            simp only [entryAt]; rw [rowAt_setAt_ne M (r + 1) 0 _ hne0]
          have hb : entryAt (setAt (r + 1) u M) 0 c = entryAt M 0 c := by
            simp only [entryAt]; rw [rowAt_setAt_ne M (r + 1) 0 _ hne0]
          have hc' : entryAt (setAt (r + 1) v M) 0 c = entryAt M 0 c := by
            simp only [entryAt]; rw [rowAt_setAt_ne M (r + 1) 0 _ hne0]
          rw [ha, hb, hc', minorM_setAt_succ, minorM_setAt_succ, minorM_setAt_succ, dropAt_zipAdd]
          have hmlen : (minorM M c).length = n := minorM_length M c n hLen
          rw [ih r (minorM M c) (dropAt c u) (dropAt c v) hmlen (by omega), Int.mul_add]

private theorem detList_setAt_smul (n r : Nat) (M : List (List Int)) (s : Int) (u : List Int)
    (hLen : M.length = n) (hr : r < n) :
    detList n (setAt r (smulList s u) M) = s * detList n (setAt r u M) := by
  induction n generalizing r M s u with
  | zero => omega
  | succ n ih =>
      have hM_ne : M ≠ [] := by intro h; rw [h] at hLen; simp at hLen
      simp only [detList]
      rw [← finSum_smul]
      apply finSum_congr; intro c hc
      cases r with
      | zero =>
          rw [minorM_setAt_zero M (smulList s u) c hM_ne,
              minorM_setAt_zero M u c hM_ne]
          have hlen_pos : 0 < M.length := by omega
          have he0 : entryAt (setAt 0 (smulList s u) M) 0 c = s * entryAt (setAt 0 u M) 0 c := by
            simp only [entryAt, rowAt_setAt_self M 0 _ hlen_pos]
            exact listGet_smulList s u c
          rw [he0, Int.mul_left_comm (altSign c) s _, Int.mul_assoc s _ _]
      | succ r =>
          have hne0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
          have ha : entryAt (setAt (r + 1) (smulList s u) M) 0 c = entryAt M 0 c := by
            simp only [entryAt]; rw [rowAt_setAt_ne M (r + 1) 0 _ hne0]
          have hb : entryAt (setAt (r + 1) u M) 0 c = entryAt M 0 c := by
            simp only [entryAt]; rw [rowAt_setAt_ne M (r + 1) 0 _ hne0]
          rw [ha, hb, minorM_setAt_succ, minorM_setAt_succ, dropAt_smulList]
          have hmlen : (minorM M c).length = n := minorM_length M c n hLen
          rw [ih r (minorM M c) s (dropAt c u) hmlen (by omega)]
          rw [Int.mul_left_comm (altSign c * entryAt M 0 c) s _]

private def pairTerm (M : List (List Int)) (m c0 b : Nat) : Int :=
  if b < c0 then
    altSign c0 * entryAt M 0 c0 * (altSign b * entryAt M 1 b * detList m (minorM (minorM M c0) b))
  else if c0 < b then
    altSign c0 * entryAt M 0 c0 * (altSign (b - 1) * entryAt M 1 b * detList m (minorM (minorM M c0) (b - 1)))
  else 0

private theorem detList_eq_0_1 (m : Nat) (M : List (List Int))
    (_hLen : M.length = m + 2) (h01 : rowAt M 0 = rowAt M 1) :
    detList (m + 2) M = 0 := by
  have hdet0 : detList (m + 2) M =
      finSum (m + 2) (fun c0 => altSign c0 * entryAt M 0 c0 * detList (m + 1) (minorM M c0)) := by
    rw [detList]
  rw [hdet0]
  have hrow : finSum (m + 2) (fun c0 => altSign c0 * entryAt M 0 c0 * detList (m + 1) (minorM M c0)) =
      finSum (m + 2) (fun c0 => finSum (m + 2) (fun b => pairTerm M m c0 b)) := by
    apply finSum_congr; intro c0 hc0
    have hinner : detList (m + 1) (minorM M c0) =
        finSum (m + 2) (fun b =>
          if b < c0 then altSign b * entryAt M 1 b * detList m (minorM (minorM M c0) b)
          else if c0 < b then altSign (b - 1) * entryAt M 1 b * detList m (minorM (minorM M c0) (b - 1))
          else 0) := by
      simp only [detList]
      let g : Nat → Int := fun c1 =>
        altSign c1 * entryAt M 1 (if c1 < c0 then c1 else c1 + 1) * detList m (minorM (minorM M c0) c1)
      have hg_eq : finSum (m + 1) (fun c1 => altSign c1 * entryAt (minorM M c0) 0 c1 * detList m (minorM (minorM M c0) c1)) =
          finSum (m + 1) g := by
        apply finSum_congr; intro c1 _
        rw [entryAt_minorM]
      rw [hg_eq, finSum_skip_insert (m + 1) c0 g (by omega)]
      apply finSum_congr; intro b hb
      by_cases hbc : b < c0
      · simp only [g, hbc, ↓reduceIte]
      · by_cases hcb : c0 < b
        · have hnotlt : ¬(b - 1 < c0) := by omega
          have hsub : (b - 1) + 1 = b := by omega
          simp only [g, hbc, hcb, ↓reduceIte, hnotlt, hsub]
        · simp [hbc, hcb]
    rw [hinner, ← finSum_smul]
    apply finSum_congr; intro b _
    by_cases hbc : b < c0
    · simp [pairTerm, hbc]
    · by_cases hcb : c0 < b
      · simp [pairTerm, hbc, hcb]
      · simp [pairTerm, hbc, hcb]
  rw [hrow]
  apply finSum_antisym_zero
  · intro c0 b hc0 hb
    have hEntry1 : entryAt M 1 b = entryAt M 0 b := by simp [entryAt, h01]
    have hEntry0 : entryAt M 1 c0 = entryAt M 0 c0 := by simp [entryAt, h01]
    by_cases hbc : b < c0
    · have hnot1 : ¬(c0 < b) := by omega
      simp only [pairTerm, hbc, hnot1, ↓reduceIte]
      rw [minorM_dropAt_comm M b c0 hbc, altSign_pred_neg c0 (by omega), hEntry1, hEntry0]
      simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
      ac_rfl
    · by_cases hcb : c0 < b
      · have hnot1 : ¬(b < c0) := by omega
        simp only [pairTerm, hnot1, hcb, ↓reduceIte]
        rw [← minorM_dropAt_comm M c0 b hcb, altSign_pred_neg b (by omega), hEntry1, hEntry0]
        simp only [Int.mul_neg, Int.neg_mul]
        ac_rfl
      · have heq : c0 = b := by omega
        subst heq
        simp [pairTerm]

private theorem detList_swapAdj (n k : Nat) (M : List (List Int))
    (hLen : M.length = n) (hk : k + 1 < n) :
    detList n (swapAdj k M) = -detList n M := by
  induction n generalizing k M with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero => omega
      | succ m =>
          cases k with
          | zero =>
              let u := rowAt M 0
              let v := rowAt M 1
              let w := zipAdd u v
              have hM_swap : swapAdj 0 M = setAt 0 v (setAt 1 u M) := by
                cases M with
                | nil => simp at hLen
                | cons a rs =>
                    cases rs with
                    | nil => simp at hLen
                    | cons b rs' => simp [swapAdj, setAt, u, v, rowAt, listGet]
              have hM_orig : setAt 0 u (setAt 1 v M) = M := by
                rw [setAt_rowAt_self M 1 (by omega)]
                exact setAt_rowAt_self M 0 (by omega)
              have h00 : detList (m + 2) (setAt 0 u (setAt 1 u M)) = 0 := by
                apply detList_eq_0_1 m _ (by rw [setAt_length, setAt_length]; exact hLen)
                rw [rowAt_setAt_self (setAt 1 u M) 0 u (by rw [setAt_length]; omega)]
                rw [rowAt_setAt_ne (setAt 1 u M) 0 1 u (by omega), rowAt_setAt_self M 1 u (by omega)]
              have h11 : detList (m + 2) (setAt 0 v (setAt 1 v M)) = 0 := by
                apply detList_eq_0_1 m _ (by rw [setAt_length, setAt_length]; exact hLen)
                rw [rowAt_setAt_self (setAt 1 v M) 0 v (by rw [setAt_length]; omega)]
                rw [rowAt_setAt_ne (setAt 1 v M) 0 1 v (by omega), rowAt_setAt_self M 1 v (by omega)]
              have hww : detList (m + 2) (setAt 0 w (setAt 1 w M)) = 0 := by
                apply detList_eq_0_1 m _ (by rw [setAt_length, setAt_length]; exact hLen)
                rw [rowAt_setAt_self (setAt 1 w M) 0 w (by rw [setAt_length]; omega)]
                rw [rowAt_setAt_ne (setAt 1 w M) 0 1 w (by omega), rowAt_setAt_self M 1 w (by omega)]
              have hexp_row (x : List Int) :
                  detList (m + 2) (setAt 0 x (setAt 1 w M)) =
                    detList (m + 2) (setAt 0 x (setAt 1 u M)) +
                    detList (m + 2) (setAt 0 x (setAt 1 v M)) := by
                rw [setAt_setAt_comm M 0 1 x w (by omega),
                    detList_setAt_add (m + 2) 1 (setAt 0 x M) u v (by rw [setAt_length]; exact hLen) (by omega),
                    setAt_setAt_comm M 0 1 x u (by omega),
                    setAt_setAt_comm M 0 1 x v (by omega)]
              have hexp : detList (m + 2) (setAt 0 w (setAt 1 w M)) =
                  detList (m + 2) (setAt 0 u (setAt 1 u M)) +
                  detList (m + 2) (setAt 0 u (setAt 1 v M)) +
                  detList (m + 2) (setAt 0 v (setAt 1 u M)) +
                  detList (m + 2) (setAt 0 v (setAt 1 v M)) := by
                rw [detList_setAt_add (m + 2) 0 (setAt 1 w M) u v (by rw [setAt_length]; exact hLen) (by omega),
                    hexp_row u, hexp_row v]
                omega
              rw [hww, h00, h11, hM_orig, ← hM_swap] at hexp
              change detList (m + 2) (swapAdj 0 M) = -detList (m + 2) M
              omega
          | succ k =>
              have hdL : detList (m + 2) (swapAdj (k + 1) M) =
                  finSum (m + 2) (fun c => altSign c * entryAt (swapAdj (k + 1) M) 0 c * detList (m + 1) (minorM (swapAdj (k + 1) M) c)) := by
                rw [detList]
              have hdR : detList (m + 2) M =
                  finSum (m + 2) (fun c => altSign c * entryAt M 0 c * detList (m + 1) (minorM M c)) := by
                rw [detList]
              change detList (m + 2) (swapAdj (k + 1) M) = -detList (m + 2) M
              rw [hdL, hdR, ← finSum_neg]
              apply finSum_congr; intro c hc
              have h0 : entryAt (swapAdj (k + 1) M) 0 c = entryAt M 0 c := by
                simp only [entryAt]
                rw [rowAt_swapAdj_ne M (k + 1) 0 (by omega) (by omega)]
              rw [h0, minorM_swapAdj_succ]
              have hmlen : (minorM M c).length = m + 1 := minorM_length M c (m + 1) hLen
              rw [ih k (minorM M c) hmlen (by omega), Int.mul_neg]

private theorem detList_two_eq_rows (n i j : Nat) (M : List (List Int))
    (hLen : M.length = n) (hij : i < j) (hj : j < n) (heq : rowAt M i = rowAt M j) :
    detList n M = 0 := by
  induction n generalizing i j M with
  | zero => omega
  | succ n ihn =>
      cases n with
      | zero => omega
      | succ m =>
          cases i with
          | zero =>
              obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
              induction k generalizing M with
              | zero => exact detList_eq_0_1 m M hLen heq
              | succ k ihk =>
                  have hsw := detList_swapAdj (m + 2) (k + 1) M hLen (by omega)
                  have hsw0 : detList (m + 2) (swapAdj (k + 1) M) = 0 := by
                    apply ihk (swapAdj (k + 1) M) (by rw [swapAdj_length]; exact hLen) (by omega) (by omega)
                    rw [rowAt_swapAdj_ne M (k + 1) 0 (by omega) (by omega),
                        rowAt_swapAdj_0 M (k + 1) (by omega)]
                    exact heq
                  change detList (m + 2) M = 0
                  omega
          | succ i =>
              obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
              change detList (m + 2) M = 0
              rw [detList]
              rw [finSum_congr (g := fun _ => 0)]
              · exact finSum_zero (m + 2)
              · intro c hc
                have hmlen : (minorM M c).length = m + 1 := minorM_length M c (m + 1) hLen
                have hmeq : rowAt (minorM M c) i = rowAt (minorM M c) j' := by
                  rw [rowAt_minorM, rowAt_minorM, heq]
                rw [ihn i j' (minorM M c) hmlen (by omega) (by omega) hmeq]
                simp

private theorem detList_two_eq_rows_ne (n i j : Nat) (M : List (List Int))
    (hLen : M.length = n) (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (heq : rowAt M i = rowAt M j) : detList n M = 0 := by
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · exact detList_two_eq_rows n i j M hLen hij hj heq
  · contradiction
  · exact detList_two_eq_rows n j i M hLen hji hi heq.symm

theorem detList_rowAdd (n dst src : Nat) (coeff : Int) (M : List (List Int))
    (hLen : M.length = n) (hdst : dst < n) (hsrc : src < n) (hne : dst ≠ src) :
    detList n (setAt dst (zipAdd (rowAt M dst) (smulList coeff (rowAt M src))) M) =
      detList n M := by
  rw [detList_setAt_add n dst M (rowAt M dst) (smulList coeff (rowAt M src)) hLen hdst,
      setAt_rowAt_self M dst (by omega),
      detList_setAt_smul n dst M coeff (rowAt M src) hLen hdst]
  have hzero : detList n (setAt dst (rowAt M src) M) = 0 := by
    apply detList_two_eq_rows_ne n dst src _ (by rw [setAt_length]; exact hLen) hdst hsrc hne
    rw [rowAt_setAt_self M dst (rowAt M src) (by omega), rowAt_setAt_ne M dst src (rowAt M src) hne]
  rw [hzero]
  omega

theorem detList_rowSwap (n i j : Nat) (M : List (List Int))
    (hLen : M.length = n) (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    detList n (setAt i (rowAt M j) (setAt j (rowAt M i) M)) = -detList n M := by
  let u := rowAt M i
  let v := rowAt M j
  let w := zipAdd u v
  have hM_orig : setAt i u (setAt j v M) = M := by
    rw [setAt_rowAt_self M j (by omega)]
    exact setAt_rowAt_self M i (by omega)
  have h00 : detList n (setAt i u (setAt j u M)) = 0 := by
    apply detList_two_eq_rows_ne n i j _ (by rw [setAt_length, setAt_length]; exact hLen) hi hj hne
    rw [rowAt_setAt_self (setAt j u M) i u (by rw [setAt_length]; omega)]
    rw [rowAt_setAt_ne (setAt j u M) i j u hne, rowAt_setAt_self M j u (by omega)]
  have h11 : detList n (setAt i v (setAt j v M)) = 0 := by
    apply detList_two_eq_rows_ne n i j _ (by rw [setAt_length, setAt_length]; exact hLen) hi hj hne
    rw [rowAt_setAt_self (setAt j v M) i v (by rw [setAt_length]; omega)]
    rw [rowAt_setAt_ne (setAt j v M) i j v hne, rowAt_setAt_self M j v (by omega)]
  have hww : detList n (setAt i w (setAt j w M)) = 0 := by
    apply detList_two_eq_rows_ne n i j _ (by rw [setAt_length, setAt_length]; exact hLen) hi hj hne
    rw [rowAt_setAt_self (setAt j w M) i w (by rw [setAt_length]; omega)]
    rw [rowAt_setAt_ne (setAt j w M) i j w hne, rowAt_setAt_self M j w (by omega)]
  have hexp_row (x : List Int) :
      detList n (setAt i x (setAt j w M)) =
        detList n (setAt i x (setAt j u M)) +
        detList n (setAt i x (setAt j v M)) := by
    rw [setAt_setAt_comm M i j x w hne,
        detList_setAt_add n j (setAt i x M) u v (by rw [setAt_length]; exact hLen) hj,
        setAt_setAt_comm M i j x u hne,
        setAt_setAt_comm M i j x v hne]
  have hexp : detList n (setAt i w (setAt j w M)) =
      detList n (setAt i u (setAt j u M)) +
      detList n (setAt i u (setAt j v M)) +
      detList n (setAt i v (setAt j u M)) +
      detList n (setAt i v (setAt j v M)) := by
    rw [detList_setAt_add n i (setAt j w M) u v (by rw [setAt_length]; exact hLen) hi,
        hexp_row u, hexp_row v]
    omega
  rw [hww, h00, h11, hM_orig] at hexp
  change detList n (setAt i v (setAt j u M)) = -detList n M
  omega

-- =====================================================================
-- 2. Sparse Row-Op Verifier & 25x25 Jacobian Determinants Across Spec Z
-- =====================================================================

inductive RowOp where
  | add (dst src : Nat) (coeff : Int)
  | swap (i j : Nat)
  deriving DecidableEq

private def validOp (n : Nat) : RowOp → Bool
  | .add dst src _ => (dst < n) && (src < n) && (dst != src)
  | .swap i j => (i < n) && (j < n) && (i != j)

private def validOps (n : Nat) (ops : List RowOp) : Bool :=
  ops.all (validOp n)

private def applyRowOp (st : Int × List (List Int)) : RowOp → Int × List (List Int)
  | .add dst src coeff =>
      (st.1, setAt dst (zipAdd (rowAt st.2 dst) (smulList coeff (rowAt st.2 src))) st.2)
  | .swap i j =>
      if i == j then st
      else (-st.1, setAt i (rowAt st.2 j) (setAt j (rowAt st.2 i) st.2))

private def applyOps (ops : List RowOp) (M : List (List Int)) : Int × List (List Int) :=
  ops.foldl applyRowOp (1, M)

private theorem applyRowOp_length (st : Int × List (List Int)) (op : RowOp) :
    (applyRowOp st op).2.length = st.2.length := by
  cases op with
  | add dst src coeff => simp [applyRowOp, setAt_length]
  | swap i j =>
      simp only [applyRowOp]
      split
      · rfl
      · simp [setAt_length]

private theorem applyRowOp_det (n : Nat) (st : Int × List (List Int)) (op : RowOp)
    (hLen : st.2.length = n) (hOk : validOp n op = true) :
    (applyRowOp st op).1 * detList n (applyRowOp st op).2 = st.1 * detList n st.2 := by
  cases op with
  | add dst src coeff =>
      simp only [validOp, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hOk
      rcases hOk with ⟨⟨hdst, hsrc⟩, hne⟩
      simp only [applyRowOp]
      rw [detList_rowAdd n dst src coeff st.2 hLen hdst hsrc hne]
  | swap i j =>
      simp only [validOp, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hOk
      rcases hOk with ⟨⟨hi, hj⟩, hne⟩
      have hbeq : (i == j) = false := beq_false_of_ne hne
      simp [applyRowOp, hbeq]
      rw [detList_rowSwap n i j st.2 hLen hi hj hne, Int.neg_mul_neg]

private theorem foldl_applyRowOp_det (n : Nat) (ops : List RowOp) (st : Int × List (List Int))
    (hLen : st.2.length = n) (hValid : validOps n ops = true) :
    (ops.foldl applyRowOp st).1 * detList n (ops.foldl applyRowOp st).2 = st.1 * detList n st.2 := by
  induction ops generalizing st with
  | nil => simp [List.foldl]
  | cons op ops ih =>
      simp only [validOps, List.all_cons, Bool.and_eq_true] at hValid
      rcases hValid with ⟨hop, hops⟩
      simp only [List.foldl_cons]
      have hLen' : (applyRowOp st op).2.length = n := by
        rw [applyRowOp_length]; exact hLen
      rw [ih (applyRowOp st op) hLen' hops, applyRowOp_det n st op hLen hop]

private def isUpperBool (n : Nat) (M : List (List Int)) : Bool :=
  (List.range n).all (fun r => (List.range r).all (fun c => entryAt M r c == 0))

private theorem entryAt_zero_of_isUpperBool (n : Nat) (M : List (List Int))
    (hb : isUpperBool n M = true) :
    ∀ r c, r < n → c < r → entryAt M r c = 0 := by
  intro r c hr hcr
  simp only [isUpperBool, List.all_eq_true, List.mem_range, beq_iff_eq] at hb
  exact hb r hr c hcr

theorem detList_from_reduction (n : Nat) (ops : List RowOp) (M H : List (List Int))
    (sFin expected : Int)
    (hLen : M.length = n)
    (hValid : validOps n ops = true)
    (hApply : applyOps ops M = (sFin, H))
    (hUpper : isUpperBool n H = true)
    (hProd : sFin * finProd n (fun i => entryAt H i i) = expected) :
    detList n M = expected := by
  have h := foldl_applyRowOp_det n ops (1, M) hLen hValid
  change (applyOps ops M).1 * detList n (applyOps ops M).2 = 1 * detList n M at h
  rw [hApply] at h
  simp only [] at h
  rw [detList_upperTri_aux n H (entryAt_zero_of_isUpperBool n H hUpper), hProd] at h
  omega

private def J1Mat : List (List Int) := [
  [-1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
]
private def J2Mat : List (List Int) := [
  [-1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def J3Mat : List (List Int) := [
  [-2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 2, 0, 0, 0, 0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

private def H1Mat : List (List Int) := [
  [-1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -2, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, 0, 0, 0, 0, 0, -3, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 8, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -7, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, 3],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -5, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
]
private def H2Mat : List (List Int) := [
  [-1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -2, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, 0, 0, 0, 0, -3, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -7, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -5, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2]
]
private def H3Mat : List (List Int) := [
  [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -2, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -6, -5, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -5, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 6, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -19, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]
]

private def ops1 : List RowOp := [
  RowOp.add 6 0 (1),
  RowOp.add 18 0 (1),
  RowOp.add 24 0 (-1),
  RowOp.swap 1 8,
  RowOp.add 14 1 (1),
  RowOp.add 21 1 (-1),
  RowOp.swap 2 4,
  RowOp.add 5 2 (1),
  RowOp.add 11 2 (1),
  RowOp.swap 3 13,
  RowOp.add 19 3 (-1),
  RowOp.add 20 3 (1),
  RowOp.swap 4 10,
  RowOp.add 13 4 (1),
  RowOp.add 16 4 (1),
  RowOp.swap 5 9,
  RowOp.add 16 5 (1),
  RowOp.add 22 5 (-1),
  RowOp.swap 6 12,
  RowOp.add 12 6 (2),
  RowOp.add 18 6 (1),
  RowOp.add 24 6 (-2),
  RowOp.swap 7 10,
  RowOp.add 14 7 (-1),
  RowOp.add 15 7 (1),
  RowOp.swap 8 9,
  RowOp.add 11 8 (1),
  RowOp.add 17 8 (1),
  RowOp.add 19 9 (1),
  RowOp.add 20 9 (1),
  RowOp.add 19 10 (1),
  RowOp.add 20 10 (2),
  RowOp.swap 11 16,
  RowOp.add 13 11 (-2),
  RowOp.add 22 11 (1),
  RowOp.swap 12 18,
  RowOp.add 18 12 (2),
  RowOp.add 24 12 (-1),
  RowOp.swap 13 14,
  RowOp.add 15 13 (-1),
  RowOp.add 21 13 (2),
  RowOp.swap 14 16,
  RowOp.add 17 14 (1),
  RowOp.add 23 14 (1),
  RowOp.swap 15 17,
  RowOp.add 23 15 (-2),
  RowOp.swap 15 23,
  RowOp.add 23 15 (2),
  RowOp.swap 16 20,
  RowOp.add 19 16 (-2),
  RowOp.swap 16 19,
  RowOp.add 19 16 (2),
  RowOp.swap 17 22,
  RowOp.add 20 17 (5),
  RowOp.add 24 18 (1),
  RowOp.swap 19 22,
  RowOp.add 21 19 (2),
  RowOp.swap 19 21,
  RowOp.add 21 19 (-3),
  RowOp.swap 20 21,
  RowOp.swap 21 23
]
private def ops2 : List RowOp := [
  RowOp.add 6 0 (1),
  RowOp.add 18 0 (1),
  RowOp.add 24 0 (-1),
  RowOp.swap 1 8,
  RowOp.add 14 1 (1),
  RowOp.add 21 1 (-1),
  RowOp.swap 2 4,
  RowOp.add 5 2 (1),
  RowOp.add 11 2 (1),
  RowOp.swap 3 13,
  RowOp.add 19 3 (-1),
  RowOp.add 20 3 (1),
  RowOp.swap 4 10,
  RowOp.add 13 4 (1),
  RowOp.add 16 4 (1),
  RowOp.swap 5 9,
  RowOp.add 16 5 (1),
  RowOp.add 22 5 (-1),
  RowOp.swap 6 12,
  RowOp.add 12 6 (2),
  RowOp.add 18 6 (1),
  RowOp.add 24 6 (-2),
  RowOp.swap 7 10,
  RowOp.add 14 7 (-1),
  RowOp.add 15 7 (1),
  RowOp.swap 8 9,
  RowOp.add 11 8 (1),
  RowOp.add 17 8 (1),
  RowOp.add 19 9 (1),
  RowOp.add 20 9 (1),
  RowOp.add 19 10 (1),
  RowOp.add 20 10 (2),
  RowOp.swap 11 16,
  RowOp.add 13 11 (-2),
  RowOp.add 22 11 (1),
  RowOp.swap 12 18,
  RowOp.add 18 12 (2),
  RowOp.add 24 12 (-1),
  RowOp.swap 13 14,
  RowOp.add 15 13 (-1),
  RowOp.add 21 13 (2),
  RowOp.swap 14 16,
  RowOp.add 17 14 (1),
  RowOp.add 23 14 (1),
  RowOp.swap 15 17,
  RowOp.add 23 15 (-2),
  RowOp.swap 15 23,
  RowOp.add 23 15 (2),
  RowOp.swap 16 20,
  RowOp.add 19 16 (-2),
  RowOp.swap 16 19,
  RowOp.add 19 16 (2),
  RowOp.swap 17 22,
  RowOp.add 20 17 (5),
  RowOp.swap 18 22,
  RowOp.add 21 18 (2),
  RowOp.swap 18 21,
  RowOp.add 21 18 (-3),
  RowOp.swap 19 21,
  RowOp.swap 20 23,
  RowOp.swap 22 23,
  RowOp.swap 23 24,
  RowOp.add 24 23 (2),
  RowOp.swap 23 24,
  RowOp.add 24 23 (-2)
]
private def ops3 : List RowOp := [
  RowOp.swap 0 6,
  RowOp.add 6 0 (2),
  RowOp.add 18 0 (-1),
  RowOp.add 24 0 (1),
  RowOp.swap 1 8,
  RowOp.add 14 1 (1),
  RowOp.add 21 1 (-1),
  RowOp.swap 2 11,
  RowOp.add 4 2 (2),
  RowOp.add 5 2 (-2),
  RowOp.swap 3 13,
  RowOp.add 19 3 (-1),
  RowOp.add 20 3 (2),
  RowOp.swap 4 16,
  RowOp.add 10 4 (2),
  RowOp.add 13 4 (-2),
  RowOp.swap 5 9,
  RowOp.add 10 5 (2),
  RowOp.add 13 5 (-2),
  RowOp.add 22 5 (-1),
  RowOp.swap 6 12,
  RowOp.add 12 6 (4),
  RowOp.add 18 6 (-1),
  RowOp.swap 7 14,
  RowOp.add 11 7 (-2),
  RowOp.add 15 7 (2),
  RowOp.swap 8 17,
  RowOp.add 9 8 (4),
  RowOp.add 16 8 (-2),
  RowOp.swap 9 19,
  RowOp.add 17 9 (2),
  RowOp.add 20 9 (-2),
  RowOp.swap 10 14,
  RowOp.add 17 10 (1),
  RowOp.add 20 10 (1),
  RowOp.swap 11 13,
  RowOp.add 14 11 (-1),
  RowOp.add 22 11 (1),
  RowOp.swap 12 24,
  RowOp.add 18 12 (3),
  RowOp.add 24 12 (-4),
  RowOp.add 15 13 (2),
  RowOp.add 21 13 (-1),
  RowOp.swap 13 15,
  RowOp.add 15 13 (-2),
  RowOp.swap 14 23,
  RowOp.add 16 14 (4),
  RowOp.add 19 14 (-6),
  RowOp.swap 15 16,
  RowOp.add 19 15 (1),
  RowOp.swap 15 19,
  RowOp.add 19 15 (2),
  RowOp.swap 15 19,
  RowOp.add 19 15 (3),
  RowOp.swap 16 20,
  RowOp.add 17 16 (1),
  RowOp.swap 16 17,
  RowOp.add 17 16 (3),
  RowOp.swap 17 22,
  RowOp.add 23 17 (1),
  RowOp.swap 17 23,
  RowOp.add 23 17 (2),
  RowOp.swap 17 23,
  RowOp.add 23 17 (3),
  RowOp.swap 18 21,
  RowOp.add 20 18 (-2),
  RowOp.swap 18 20,
  RowOp.add 20 18 (2),
  RowOp.swap 18 20,
  RowOp.add 20 18 (2),
  RowOp.swap 19 20,
  RowOp.swap 21 22,
  RowOp.swap 22 23,
  RowOp.swap 23 24
]

theorem det_J1_eq_neg_73205 : detList 25 J1Mat = (-73205 : Int) := by
  exact detList_from_reduction 25 ops1 J1Mat H1Mat (-1) (-73205)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem det_J2_eq_neg_29282 : detList 25 J2Mat = (-29282 : Int) := by
  exact detList_from_reduction 25 ops2 J2Mat H2Mat (1) (-29282)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem det_J3_eq_neg_260642 : detList 25 J3Mat = (-260642 : Int) := by
  exact detList_from_reduction 25 ops3 J3Mat H3Mat (1) (-260642)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem jacobian_spec_Z_coprime_and_units :
    Nat.gcd 73205 (Nat.gcd 29282 260642) = 1 ∧
    ((-73205 : Int) * 1) % 2 = 1 ∧
    ((-73205 : Int) * 12) % 61 = 1 ∧
    ((-29282 : Int) * 457) % 625 = 1 ∧
    ((-260642 : Int) * 4) % 11 = 1 ∧
    detList 25 J1Mat = -73205 ∧ detList 25 J2Mat = -29282 ∧ detList 25 J3Mat = -260642 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    det_J1_eq_neg_73205, det_J2_eq_neg_29282, det_J3_eq_neg_260642⟩

-- =====================================================================
-- 3. W(u, 1, 1, 1, 1) Mod-2 Parity, Gauss-Newton Split, & Universal 76250 Divisibility
-- =====================================================================

private def K0Mat : List (List Int) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 10, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0],
  [0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 20, 0, 0, 0, 0, 0, 30, 0, 0, 0],
  [0, -10, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, -10, -30, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -10, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, -10, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 10, -10, 0, 0, 0, 0, 0, 20, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0],
  [0, 0, 0, 0, -2, 10, 0, 0, 0, 0, 0, -30, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, -20, 0],
  [0, 0, 0, 10, 0, 0, 0, 0, 0, 2, 30, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, -10, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -10, 0, 0, 0, 0, 0, -10, 0, 0, 0],
  [0, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, -2, -20, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def K1Mat : List (List Int) := [
  [0, 0, 0, 0, 0, 0, 50, 0, 0, 0, 0, 0, -50, 0, 0, 0, 0, 0, -50, 0, 0, 0, 0, 0, 50],
  [0, 0, 0, 0, -20, -22, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, -30, 0],
  [0, 0, 0, -10, 0, 0, 0, 0, 0, -10, 22, 0, 0, 0, 0, 0, -30, 0, 0, 0, 0, 0, -20, 0, 0],
  [0, 0, -10, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 30, 22, 0, 0, 0, 0, 0, 30, 0, 0, 0],
  [0, -20, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, -30, 0, 0, 0, 0, 0, 10, -22, 0, 0, 0, 0],
  [0, -22, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, -30, 0, 0, 0, 0, 0, 30, -20, 0, 0, 0, 0],
  [50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 50, 0, 0, 0, 0, 0, -50, 0, 0, 0, 0, 0, -50],
  [0, 0, 0, 0, 10, 20, 0, 0, 0, 0, 0, -22, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, 30, 0],
  [0, 0, 0, 20, 0, 0, 0, 0, 0, -10, 30, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, -30, 0, 0],
  [0, 0, -10, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, 20, -30, 0, 0, 0, 0, 0, 22, 0, 0, 0],
  [0, 0, 22, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, -20, 10, 0, 0, 0, 0, 0, -10, 0, 0, 0],
  [0, 20, 0, 0, 0, 0, 0, -22, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, -30, 10, 0, 0, 0, 0],
  [-50, 0, 0, 0, 0, 0, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 50, 0, 0, 0, 0, 0, -50],
  [0, 0, 0, 0, -30, -30, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, -22, 0, 0, 0, 0, 0, 20, 0],
  [0, 0, 0, 30, 0, 0, 0, 0, 0, 20, -20, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 22, 0, 0],
  [0, 0, 0, 22, 0, 0, 0, 0, 0, -30, 10, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, -30, 0, 0],
  [0, 0, -30, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 30, 20, 0, 0, 0, 0, 0, 10, 0, 0, 0],
  [0, 30, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, -22, 0, 0, 0, 0, 0, 20, 30, 0, 0, 0, 0],
  [-50, 0, 0, 0, 0, 0, -50, 0, 0, 0, 0, 0, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 50],
  [0, 0, 0, 0, 10, 30, 0, 0, 0, 0, 0, -30, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, -22, 0],
  [0, 0, 0, 0, -22, -20, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, -10, 0],
  [0, 0, 0, 30, 0, 0, 0, 0, 0, 22, -10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 20, 0, 0],
  [0, 0, -20, 0, 0, 0, 0, 0, -30, 0, 0, 0, 0, 0, 22, -30, 0, 0, 0, 0, 0, 20, 0, 0, 0],
  [0, -30, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, -22, -10, 0, 0, 0, 0],
  [50, 0, 0, 0, 0, 0, -50, 0, 0, 0, 0, 0, -50, 0, 0, 0, 0, 0, 50, 0, 0, 0, 0, 0, 0]
]
private def K2Mat : List (List Int) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -10, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 20, 0, 0, 0, 0, 0, -30, -2, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, -10, 0, 0],
  [0, 0, 20, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, -10, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -10, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, -20, 2, 0, 0, 0, 0],
  [0, 2, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 30, 10, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, -10, 0],
  [0, 0, 0, 10, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 10, 0, 0],
  [0, 0, -30, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 10, 10, 0, 0, 0, 0, 0, -2, 0, 0, 0],
  [0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0],
  [0, 0, 0, -2, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 10, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -10, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -20, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 2, 0],
  [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

private theorem all_entries_even_K0_K1_K2 :
    (List.range 25).all (fun r => (List.range 25).all (fun c =>
      (entryAt K0Mat r c % 2 == 0) &&
      (entryAt K1Mat r c % 2 == 0) &&
      (entryAt K2Mat r c % 2 == 0))) = true := by
  decide

theorem k_slice_u_always_even (u : Int) (r c : Nat) (hr : r < 25) (hc : c < 25) :
    (entryAt K0Mat r c + u * entryAt K1Mat r c + u * u * entryAt K2Mat r c) % 2 = 0 := by
  have h := all_entries_even_K0_K1_K2
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h r hr c hc
  have hk0 : entryAt K0Mat r c = 2 * (entryAt K0Mat r c / 2) := by omega
  have hk1 : entryAt K1Mat r c = 2 * (entryAt K1Mat r c / 2) := by omega
  have hk2 : entryAt K2Mat r c = 2 * (entryAt K2Mat r c / 2) := by omega
  rw [hk0, hk1, hk2]
  have hf : 2 * (entryAt K0Mat r c / 2) + u * (2 * (entryAt K1Mat r c / 2)) +
      u * u * (2 * (entryAt K2Mat r c / 2)) =
      2 * (entryAt K0Mat r c / 2 + u * (entryAt K1Mat r c / 2) + u * u * (entryAt K2Mat r c / 2)) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_left_comm u 2 _, Int.mul_left_comm (u * u) 2 _]
  rw [hf]
  exact Int.mul_emod_right 2 _

theorem val80_mod16_mod5_to_mod80 (x : Int) (h16 : 16 ∣ x) (h5 : 5 ∣ x) : 80 ∣ x := by
  rcases h16 with ⟨a, ha⟩
  rcases h5 with ⟨b, hb⟩
  refine ⟨b - 3 * a, ?_⟩
  rw [Int.mul_sub]
  have h1 : 80 * b = 16 * (5 * b) := by omega
  have h2 : 80 * (3 * a) = 15 * (16 * a) := by omega
  rw [h1, h2, ← hb, ← ha]
  omega

theorem f12_numerator_div_76250 (n : Int) (h2 : 2 ∣ n) (h625 : 625 ∣ n) (h61 : 61 ∣ n) :
    76250 ∣ n := by
  rcases h2 with ⟨a, ha⟩
  rcases h625 with ⟨b, hb⟩
  rcases h61 with ⟨c, hc⟩
  have h1250 : 1250 ∣ n := by
    refine ⟨a - 312 * b, ?_⟩
    rw [Int.mul_sub]
    have hA : 1250 * a = 625 * (2 * a) := by omega
    have hB : 1250 * (312 * b) = 624 * (625 * b) := by omega
    rw [hA, hB, ← ha, ← hb]
    omega
  rcases h1250 with ⟨d, hd⟩
  refine ⟨41 * d - 2 * c, ?_⟩
  rw [Int.mul_sub]
  have hA : 76250 * (41 * d) = 2501 * (1250 * d) := by
    rw [← Int.mul_assoc, ← Int.mul_assoc]; congr 1
  have hB : 76250 * (2 * c) = 2500 * (61 * c) := by
    rw [← Int.mul_assoc, ← Int.mul_assoc]; congr 1
  rw [hA, hB, ← hd, ← hc]
  omega

theorem newton_f12_trace_identity (J4 c3 : Int) :
    let c5 := -5 * J4
    let p1 := 5 * J4
    let p2 := 5 * J4 * J4
    let c4 := 10 * J4 * J4
    let p3 := -(3 * c3 + c5 * p2 + c4 * p1)
    (2 * c4 = c5 * c5 - p2) ∧
    (1280 * (J4 * J4 * J4) - 256 * p3 = 768 * (10 * (J4 * J4 * J4) + c3)) := by
  intro c5 p1 p2 c4 p3
  have hc5_sq : c5 * c5 = 25 * (J4 * J4) := by
    dsimp only [c5]
    have h : (-5 : Int) * J4 * ((-5 : Int) * J4) = ((-5 : Int) * (-5 : Int)) * (J4 * J4) := by ac_rfl
    omega
  have hp2 : p2 = 5 * (J4 * J4) := by dsimp only [p2]; rw [Int.mul_assoc]
  have hc4 : c4 = 10 * (J4 * J4) := by dsimp only [c4]; rw [Int.mul_assoc]
  have h1 : c5 * p2 = -25 * (J4 * J4 * J4) := by
    dsimp only [c5, p2]
    have h : (-5 : Int) * J4 * (5 * J4 * J4) = ((-5 : Int) * 5) * (J4 * J4 * J4) := by ac_rfl
    omega
  have h2 : c4 * p1 = 50 * (J4 * J4 * J4) := by
    dsimp only [c4, p1]
    have h : 10 * J4 * J4 * (5 * J4) = (10 * 5) * (J4 * J4 * J4) := by ac_rfl
    omega
  constructor
  · rw [hc4, hc5_sq, hp2]; omega
  · dsimp only [p3]
    rw [h1, h2]
    have hsub : -(3 * c3 + -25 * (J4 * J4 * J4) + 50 * (J4 * J4 * J4)) = -(3 * c3) - 25 * (J4 * J4 * J4) := by omega
    rw [hsub, Int.mul_sub]
    have hm1 : 256 * -(3 * c3) = -768 * c3 := by omega
    have hm2 : 256 * (25 * (J4 * J4 * J4)) = 6400 * (J4 * J4 * J4) := by omega
    rw [hm1, hm2, Int.mul_add]
    omega

-- =====================================================================
-- 4. Reflected Univariate Polynomial Normalizer & Klein Syzygy / Bound
-- =====================================================================

private def pTrim : List Int → List Int
  | [] => []
  | x :: xs =>
      match pTrim xs with
      | [] => if x == 0 then [] else [x]
      | ys => x :: ys

private def pAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | x :: xs, y :: ys => (x + y) :: pAdd xs ys

private def pNeg : List Int → List Int
  | [] => []
  | x :: xs => (-x) :: pNeg xs

private def pScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: pScale c xs

private def pMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, q => pAdd (pScale x q) (0 :: pMul xs q)

private def pEval (t : Int) : List Int → Int
  | [] => 0
  | x :: xs => x + t * pEval t xs

private theorem pEval_trim (t : Int) (p : List Int) : pEval t (pTrim p) = pEval t p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
      simp only [pTrim]
      split
      · next heq =>
          rw [heq] at ih
          by_cases hx : x == 0
          · have hx0 : x = 0 := beq_iff_eq.mp hx
            simp [hx0, pEval, ← ih]
          · simp [hx, pEval, ← ih]
      · simp [pEval, ← ih]

private theorem pEval_add (t : Int) (p q : List Int) :
    pEval t (pAdd p q) = pEval t p + pEval t q := by
  induction p generalizing q with
  | nil => simp [pAdd, pEval]
  | cons x xs ih =>
      cases q with
      | nil => simp [pAdd, pEval]
      | cons y ys =>
          simp only [pAdd, pEval, ih ys, Int.mul_add]
          omega

private theorem pEval_neg (t : Int) (p : List Int) : pEval t (pNeg p) = -pEval t p := by
  induction p with
  | nil => simp [pNeg, pEval]
  | cons x xs ih =>
      simp only [pNeg, pEval, ih, Int.mul_neg]
      omega

private theorem pEval_scale (t c : Int) (p : List Int) :
    pEval t (pScale c p) = c * pEval t p := by
  induction p with
  | nil => simp [pScale, pEval]
  | cons x xs ih =>
      simp only [pScale, pEval, ih, Int.mul_add]
      rw [Int.mul_left_comm t c (pEval t xs)]

private theorem pEval_mul (t : Int) (p q : List Int) :
    pEval t (pMul p q) = pEval t p * pEval t q := by
  induction p with
  | nil => simp [pMul, pEval]
  | cons x xs ih =>
      simp only [pMul, pEval_add, pEval_scale, pEval, ih]
      rw [Int.zero_add, Int.add_mul, Int.mul_assoc]

inductive TExpr where
  | c (k : Int)
  | x
  | add (a b : TExpr)
  | sub (a b : TExpr)
  | mul (a b : TExpr)
  | neg (a : TExpr)

private def tEval (t : Int) : TExpr → Int
  | .c k => k
  | .x => t
  | .add a b => tEval t a + tEval t b
  | .sub a b => tEval t a - tEval t b
  | .mul a b => tEval t a * tEval t b
  | .neg a => -tEval t a

private def tNorm : TExpr → List Int
  | .c k => pTrim [k]
  | .x => [0, 1]
  | .add a b => pTrim (pAdd (tNorm a) (tNorm b))
  | .sub a b => pTrim (pAdd (tNorm a) (pNeg (tNorm b)))
  | .mul a b => pTrim (pMul (tNorm a) (tNorm b))
  | .neg a => pTrim (pNeg (tNorm a))

private theorem pEval_tNorm (t : Int) (e : TExpr) : pEval t (tNorm e) = tEval t e := by
  induction e with
  | c k => simp [tNorm, pEval_trim, pEval, tEval]
  | x => simp [tNorm, pEval, tEval]
  | add a b iha ihb => simp [tNorm, pEval_trim, pEval_add, iha, ihb, tEval]
  | sub a b iha ihb =>
      simp [tNorm, pEval_trim, pEval_add, pEval_neg, iha, ihb, tEval, Int.sub_eq_add_neg]
  | mul a b iha ihb => simp [tNorm, pEval_trim, pEval_mul, iha, ihb, tEval]
  | neg a iha => simp [tNorm, pEval_trim, pEval_neg, iha, tEval]

theorem tExpr_eq_of_norm (a b : TExpr) (h : tNorm a = tNorm b) (t : Int) :
    tEval t a = tEval t b := by
  have ha := pEval_tNorm t a
  have hb := pEval_tNorm t b
  rw [h] at ha
  exact ha.symm.trans hb

private def tPow : TExpr → Nat → TExpr
  | _, 0 => .c 1
  | e, n + 1 => .mul (tPow e n) e

private theorem tEval_pow (t : Int) (e : TExpr) (n : Nat) :
    tEval t (tPow e n) = (tEval t e) ^ n := by
  induction n with
  | zero => simp [tPow, tEval, Int.pow_zero]
  | succ n ih => simp [tPow, tEval, ih, Int.pow_succ]

private def h20Expr (e : TExpr) : TExpr :=
  .add (.add (.add (.sub (.c 1) (.mul (.c 228) e))
                   (.mul (.c 494) (tPow e 2)))
             (.mul (.c 228) (tPow e 3)))
       (tPow e 4)

private def f12Expr (e : TExpr) : TExpr :=
  .mul e (tPow (.sub (.sub (tPow e 2) (.mul (.c 11) e)) (.c 1)) 5)

private def t30Expr (e : TExpr) : TExpr :=
  .add (.sub (.sub (.sub (.add (.c 1) (.mul (.c 522) e))
                         (.mul (.c 10005) (tPow e 2)))
                   (.mul (.c 10005) (tPow e 4)))
             (.mul (.c 522) (tPow e 5)))
       (tPow e 6)

private theorem klein_syzygy_tExpr :
    tNorm (.sub (tPow (h20Expr .x) 3) (.mul (.c 1728) (f12Expr .x))) =
      tNorm (tPow (t30Expr .x) 2) := by
  decide

theorem klein_syzygy_universal (s : Int) :
    let h20 := 1 - 228 * s + 494 * s^2 + 228 * s^3 + s^4
    let f12 := s * (s^2 - 11 * s - 1)^5
    let t30 := 1 + 522 * s - 10005 * s^2 - 10005 * s^4 - 522 * s^5 + s^6
    h20^3 - 1728 * f12 = t30^2 := by
  have h := tExpr_eq_of_norm _ _ klein_syzygy_tExpr s
  simpa [tEval, tEval_pow, h20Expr, f12Expr, t30Expr] using h

private def r4Expr : TExpr :=
  .add (.sub (.sub (.add (tPow .x 4) (.mul (.c 3) (tPow .x 3))) (tPow .x 2)) (.mul (.c 3) .x)) (.c 1)

private def listToTExpr : List Int → TExpr
  | [] => .c 0
  | x :: xs => .add (.c x) (.mul .x (listToTExpr xs))

private def q16Coeffs : List Int :=
  [(1 : Int), (3 : Int), (10 : Int), (30 : Int), (90 : Int), (39 : Int), (107 : Int), (60 : Int), (80 : Int), (-60 : Int), (107 : Int), (-39 : Int), (90 : Int), (-30 : Int), (10 : Int), (-3 : Int), (1 : Int)]

private theorem h20_r4_factor_norm :
    tNorm (h20Expr (tPow .x 5)) = tNorm (.mul r4Expr (listToTExpr q16Coeffs)) := by
  decide

theorem r4_divides_h20_at_t5 (t : Int) :
    let h20 := 1 - 228 * (t^5) + 494 * (t^5)^2 + 228 * (t^5)^3 + (t^5)^4
    let r4 := t^4 + 3 * t^3 - t^2 - 3 * t + 1
    r4 ∣ h20 := by
  have h := tExpr_eq_of_norm _ _ h20_r4_factor_norm t
  refine ⟨tEval t (listToTExpr q16Coeffs), ?_⟩
  simpa [tEval, tEval_pow, h20Expr, r4Expr] using h

private def uSym : TExpr := .sub (tPow .x 2) (.c 1)
private def onePlusSq : TExpr := .add (.c 1) (tPow .x 2)
private def f12Core : TExpr := .mul .x (.sub (.sub (tPow .x 10) (.mul (.c 11) (tPow .x 5))) (.c 1))

private def pPlusLHS : TExpr :=
  .mul (.c 20) (.add (.mul (.c 5) (tPow onePlusSq 6)) (.mul (.c 27) f12Core))

private def pPlusSOS : TExpr :=
  .mul (tPow (.add (.add (tPow uSym 2) (.mul (.c 3) (.mul .x uSym))) (tPow .x 2)) 2)
       (.add (tPow (.sub (.mul (.c 10) uSym) (.mul (.c 3) .x)) 2) (.mul (.c 451) (tPow .x 2)))

private def q1Ut : TExpr :=
  .sub (.add (.sub (.mul (.c 10) (tPow uSym 3)) (.mul (.c 27) (.mul .x (tPow uSym 2))))
             (.mul (.c 18) (.mul (tPow .x 2) uSym)))
       (.mul (.c 30) (tPow .x 3))

private def q2Ut : TExpr :=
  .mul .x (.sub (.sub (.mul (.c 37) (tPow uSym 2)) (.mul (.c 188) (.mul .x uSym)))
                (.mul (.c 129) (tPow .x 2)))

private def q3Ut : TExpr :=
  .mul (tPow .x 2) (.sub (.mul (.c 1571) uSym) (.mul (.c 5707) .x))

private def pMinusLHS : TExpr :=
  .mul (.c 1162540) (.sub (.mul (.c 5) (tPow onePlusSq 6)) (.mul (.c 27) f12Core))

private def pMinusSOS : TExpr :=
  .add (.add (.add (.mul (.c 58127) (tPow q1Ut 2)) (.mul (.c 4713) (tPow q2Ut 2)))
             (.mul (.c 18) (tPow q3Ut 2)))
       (.mul (.c 286565) (tPow .x 6))

private theorem pPlus_sos_norm : tNorm pPlusLHS = tNorm pPlusSOS := by decide
private theorem pMinus_sos_norm : tNorm pMinusLHS = tNorm pMinusSOS := by decide

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  rcases Int.le_total 0 z with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    have hmul : (-z) * (-z) = z * z := Int.neg_mul_neg z z
    rw [← hmul]
    exact Int.mul_nonneg hn hn

private theorem int_pow2_nonneg (z : Int) : 0 ≤ z ^ 2 := by
  have h : z ^ 2 = z * z := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [h]
  exact int_sq_nonneg z

private theorem int_pow6_nonneg (z : Int) : 0 ≤ z ^ 6 := by
  have h : z ^ 6 = (z ^ 3) * (z ^ 3) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
  rw [h]
  exact int_sq_nonneg (z ^ 3)

theorem klein_f12_diag_sos_bound (t : Int) :
    let core := t * (t^10 - 11 * t^5 - 1)
    let rhs := 5 * (1 + t^2)^6
    (0 ≤ rhs + 27 * core) ∧ (0 ≤ rhs - 27 * core) ∧
    (729 * core^2 ≤ 25 * (1 + t^2)^12) := by
  have hp := tExpr_eq_of_norm pPlusLHS pPlusSOS pPlus_sos_norm t
  have hm := tExpr_eq_of_norm pMinusLHS pMinusSOS pMinus_sos_norm t
  have hp_nn : 0 ≤ tEval t pPlusSOS := by
    simp only [pPlusSOS, tEval, tEval_pow]
    apply Int.mul_nonneg
    · exact int_pow2_nonneg _
    · exact Int.add_nonneg (int_pow2_nonneg _) (Int.mul_nonneg (by decide) (int_pow2_nonneg _))
  have hm_nn : 0 ≤ tEval t pMinusSOS := by
    simp only [pMinusSOS, tEval, tEval_pow]
    exact Int.add_nonneg
      (Int.add_nonneg
        (Int.add_nonneg (Int.mul_nonneg (by decide) (int_pow2_nonneg _))
                        (Int.mul_nonneg (by decide) (int_pow2_nonneg _)))
        (Int.mul_nonneg (by decide) (int_pow2_nonneg _)))
      (Int.mul_nonneg (by decide) (int_pow6_nonneg _))
  rw [← hp] at hp_nn
  rw [← hm] at hm_nn
  have hp_val : tEval t pPlusLHS = 20 * (5 * (1 + t^2)^6 + 27 * (t * (t^10 - 11 * t^5 - 1))) := by
    simp [pPlusLHS, onePlusSq, f12Core, tEval, tEval_pow]
  have hm_val : tEval t pMinusLHS = 1162540 * (5 * (1 + t^2)^6 - 27 * (t * (t^10 - 11 * t^5 - 1))) := by
    simp [pMinusLHS, onePlusSq, f12Core, tEval, tEval_pow]
  rw [hp_val] at hp_nn
  rw [hm_val] at hm_nn
  have h1 : 0 ≤ 5 * (1 + t^2)^6 + 27 * (t * (t^10 - 11 * t^5 - 1)) := by omega
  have h2 : 0 ≤ 5 * (1 + t^2)^6 - 27 * (t * (t^10 - 11 * t^5 - 1)) := by omega
  refine ⟨h1, h2, ?_⟩
  have hprod : 0 ≤ (5 * (1 + t^2)^6 + 27 * (t * (t^10 - 11 * t^5 - 1))) *
      (5 * (1 + t^2)^6 - 27 * (t * (t^10 - 11 * t^5 - 1))) :=
    Int.mul_nonneg h1 h2
  have hdiffsq (A B : Int) : (A + B) * (A - B) = A^2 - B^2 := by
    have hp2 : A^2 = A * A := by simp [Int.pow_succ]
    have hq2 : B^2 = B * B := by simp [Int.pow_succ]
    rw [hp2, hq2, Int.mul_sub, Int.add_mul, Int.add_mul, Int.mul_comm B A]; omega
  have hpow12 : ((1 + t^2)^6) ^ 2 = (1 + t^2)^12 := by
    have h62 : (6 * 2 : Nat) = 12 := rfl
    rw [← Int.pow_mul, h62]
  have hsq1 : (5 * (1 + t^2)^6)^2 = 25 * (1 + t^2)^12 := by
    rw [Int.mul_pow, hpow12]; rfl
  have hsq2 : (27 * (t * (t^10 - 11 * t^5 - 1)))^2 = 729 * (t * (t^10 - 11 * t^5 - 1))^2 := by
    rw [Int.mul_pow]; rfl
  rw [hdiffsq, hsq1, hsq2] at hprod
  omega

-- =====================================================================
-- 5. 5-Variable AM-GM & 5D Luna F12 Bound + J4=0 Andre Closure Floor
-- =====================================================================

theorem am_gm_2_nat (a b : Nat) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h2sq (x d : Nat) : 4 * x * (x + d) ≤ (x + (x + d)) ^ 2 := by
    have hexp : (x + (x + d)) ^ 2 = 4 * x * (x + d) + d * d := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]
      rw [Nat.mul_assoc 4 x x, Nat.mul_assoc 4 x d, Nat.mul_comm d x]
      omega
    rw [hexp]
    exact Nat.le_add_right _ _
  rcases Nat.le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact h2sq a d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    have h := h2sq b d
    have hL : 4 * (b + d) * b = 4 * b * (b + d) := by ac_rfl
    have hR : (b + d + b) = (b + (b + d)) := by omega
    rw [hL, hR]
    exact h

theorem am_gm_4_nat (a b c d : Nat) : 256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 := am_gm_2_nat a b
  have h2 := am_gm_2_nat c d
  have h3 := am_gm_2_nat (a + b) (c + d)
  have h12 : 16 * (a * b * c * d) ≤ (a + b) ^ 2 * (c + d) ^ 2 := by
    have hm := Nat.mul_le_mul h1 h2
    have hL : 16 * (a * b * c * d) = (4 * a * b) * (4 * c * d) := by ac_rfl
    rw [hL]; exact hm
  have hmul := Nat.mul_le_mul_left 16 h12
  have h16 : 16 * ((a + b)^2 * (c + d)^2) = (4 * (a + b) * (c + d)) ^ 2 := by
    have h16_4 : (16 : Nat) = 4 * 4 := rfl
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [h16_4]
    ac_rfl
  have h256 : 16 * (16 * (a * b * c * d)) = 256 * (a * b * c * d) := by omega
  have h3sq := Nat.pow_le_pow_left h3 2
  have h4eq : ((a + b + (c + d)) ^ 2) ^ 2 = (a + b + c + d) ^ 4 := by
    have h4 : 2 * 2 = 4 := rfl
    rw [← Nat.pow_mul, h4, Nat.add_assoc (a + b) c d]
  rw [h256, h16] at hmul
  rw [h4eq] at h3sq
  exact Nat.le_trans hmul h3sq

theorem am_gm_8_nat (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) :
    16777216 * (x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7) ≤
      (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) ^ 8 := by
  have ha := am_gm_4_nat x0 x1 x2 x3
  have hb := am_gm_4_nat x4 x5 x6 x7
  have hc := am_gm_2_nat (x0 + x1 + x2 + x3) (x4 + x5 + x6 + x7)
  have hcp := Nat.pow_le_pow_left hc 4
  have hab := Nat.mul_le_mul ha hb
  have hmul := Nat.mul_le_mul_left 256 hab
  have hL : 256 * (256 * (x0 * x1 * x2 * x3) * (256 * (x4 * x5 * x6 * x7))) =
      16777216 * (x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7) := by
    have h16m : 256 * 256 * 256 = 16777216 := rfl
    rw [← h16m]; ac_rfl
  have hR : 256 * ((x0 + x1 + x2 + x3)^4 * (x4 + x5 + x6 + x7)^4) =
      (4 * (x0 + x1 + x2 + x3) * (x4 + x5 + x6 + x7)) ^ 4 := by
    have h44 : 4 ^ 4 = 256 := rfl
    have h2 : (4 * (x0 + x1 + x2 + x3) * (x4 + x5 + x6 + x7)) ^ 4 =
        4 ^ 4 * (x0 + x1 + x2 + x3) ^ 4 * (x4 + x5 + x6 + x7) ^ 4 := by
      rw [Nat.mul_pow, Nat.mul_pow]
    rw [h2, h44, Nat.mul_assoc]
  have h8 : (((x0 + x1 + x2 + x3) + (x4 + x5 + x6 + x7)) ^ 2) ^ 4 =
      (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) ^ 8 := by
    have h24 : 2 * 4 = 8 := rfl
    rw [← Nat.pow_mul, h24]
    simp only [Nat.add_assoc]
  rw [hL, hR] at hmul
  rw [h8] at hcp
  exact Nat.le_trans hmul hcp

theorem am_gm_5_nat (a0 a1 a2 a3 a4 : Nat) :
    3125 * (a0 * a1 * a2 * a3 * a4) ≤ (a0 + a1 + a2 + a3 + a4) ^ 5 := by
  let S := a0 + a1 + a2 + a3 + a4
  by_cases hS : S = 0
  · have ha0 : a0 = 0 := by dsimp only [S] at hS; omega
    simp [ha0]
  · have h8 := am_gm_8_nat (5 * a0) (5 * a1) (5 * a2) (5 * a3) (5 * a4) S S S
    have hsum : 5 * a0 + 5 * a1 + 5 * a2 + 5 * a3 + 5 * a4 + S + S + S = 8 * S := by
      dsimp only [S]; omega
    have hpow8 : (8 * S) ^ 8 = 16777216 * S ^ 3 * S ^ 5 := by
      have h88 : (8 : Nat) ^ 8 = 16777216 := rfl
      rw [Nat.mul_pow, h88, Nat.mul_assoc, ← Nat.pow_add]
    have hLHS : 16777216 * (5 * a0 * (5 * a1) * (5 * a2) * (5 * a3) * (5 * a4) * S * S * S) =
        16777216 * S ^ 3 * (3125 * (a0 * a1 * a2 * a3 * a4)) := by
      have h3125 : 5 * 5 * 5 * 5 * 5 = 3125 := rfl
      have hs3 : S * S * S = S ^ 3 := by simp [Nat.pow_succ]
      rw [← hs3, ← h3125]; ac_rfl
    rw [hsum, hpow8] at h8
    rw [hLHS] at h8
    have hpos : 0 < 16777216 * S ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pos_of_ne_zero hS))
    exact Nat.le_of_mul_le_mul_left h8 hpos

private theorem nat_le_of_pow5_le {x y : Nat} (h : x ^ 5 ≤ y ^ 5) : x ≤ y := by
  rcases Nat.le_total x y with hle | hge
  · exact hle
  · by_cases heq : x = y
    · omega
    · have hlt : y < x := Nat.lt_of_le_of_ne hge (Ne.symm heq)
      have hp := Nat.pow_lt_pow_left hlt (by decide : 5 ≠ 0)
      omega

private theorem le_of_5pow_le_am {s b : Nat} (hb : (5 * b) ^ 5 ≤ s ^ 5) : 5 * b ≤ s :=
  nat_le_of_pow5_le hb

theorem one_add_am_gm_5_nat (a0 a1 a2 a3 a4 b : Nat)
    (hb : b ^ 5 = a0 * a1 * a2 * a3 * a4) :
    (1 + b) ^ 5 ≤ (1 + a0) * (1 + a1) * (1 + a2) * (1 + a3) * (1 + a4) := by
  let e1 := a0 + a1 + a2 + a3 + a4
  let c1 := a0 * a1 + a1 * a2 + a2 * a3 + a3 * a4 + a0 * a4
  let c2 := a0 * a2 + a2 * a4 + a1 * a4 + a1 * a3 + a0 * a3
  let d1 := a0 * a1 * a2 + a1 * a2 * a3 + a2 * a3 * a4 + a0 * a3 * a4 + a0 * a1 * a4
  let d2 := a0 * a2 * a4 + a1 * a2 * a4 + a1 * a3 * a4 + a0 * a1 * a3 + a0 * a2 * a3
  let e4 := a1 * a2 * a3 * a4 + a0 * a2 * a3 * a4 + a0 * a1 * a3 * a4 + a0 * a1 * a2 * a4 + a0 * a1 * a2 * a3
  let e5 := a0 * a1 * a2 * a3 * a4
  have he1 : 5 * b ≤ e1 := by
    apply le_of_5pow_le_am
    have h := am_gm_5_nat a0 a1 a2 a3 a4
    have hl : (5 * b) ^ 5 = 3125 * (a0 * a1 * a2 * a3 * a4) := by
      rw [Nat.mul_pow, hb]
    rw [hl]; exact h
  have hc1 : 5 * b ^ 2 ≤ c1 := by
    apply le_of_5pow_le_am
    have h := am_gm_5_nat (a0 * a1) (a1 * a2) (a2 * a3) (a3 * a4) (a0 * a4)
    have hp : (a0 * a1) * (a1 * a2) * (a2 * a3) * (a3 * a4) * (a0 * a4) = (b ^ 2) ^ 5 := by
      have : (b ^ 2) ^ 5 = (b ^ 5) * (b ^ 5) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [this, hb]; ac_rfl
    have hl : (5 * b ^ 2) ^ 5 = 3125 * ((a0 * a1) * (a1 * a2) * (a2 * a3) * (a3 * a4) * (a0 * a4)) := by
      rw [Nat.mul_pow, hp]
    rw [hl]; exact h
  have hc2 : 5 * b ^ 2 ≤ c2 := by
    apply le_of_5pow_le_am
    have h := am_gm_5_nat (a0 * a2) (a2 * a4) (a1 * a4) (a1 * a3) (a0 * a3)
    have hp : (a0 * a2) * (a2 * a4) * (a1 * a4) * (a1 * a3) * (a0 * a3) = (b ^ 2) ^ 5 := by
      have : (b ^ 2) ^ 5 = (b ^ 5) * (b ^ 5) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [this, hb]; ac_rfl
    have hl : (5 * b ^ 2) ^ 5 = 3125 * ((a0 * a2) * (a2 * a4) * (a1 * a4) * (a1 * a3) * (a0 * a3)) := by
      rw [Nat.mul_pow, hp]
    rw [hl]; exact h
  have hd1 : 5 * b ^ 3 ≤ d1 := by
    apply le_of_5pow_le_am
    have h := am_gm_5_nat (a0*a1*a2) (a1*a2*a3) (a2*a3*a4) (a0*a3*a4) (a0*a1*a4)
    have hp : (a0*a1*a2)*(a1*a2*a3)*(a2*a3*a4)*(a0*a3*a4)*(a0*a1*a4) = (b ^ 3) ^ 5 := by
      have : (b ^ 3) ^ 5 = (b ^ 5) * (b ^ 5) * (b ^ 5) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [this, hb]; ac_rfl
    have hl : (5 * b ^ 3) ^ 5 = 3125 * ((a0*a1*a2)*(a1*a2*a3)*(a2*a3*a4)*(a0*a3*a4)*(a0*a1*a4)) := by
      rw [Nat.mul_pow, hp]
    rw [hl]; exact h
  have hd2 : 5 * b ^ 3 ≤ d2 := by
    apply le_of_5pow_le_am
    have h := am_gm_5_nat (a0*a2*a4) (a1*a2*a4) (a1*a3*a4) (a0*a1*a3) (a0*a2*a3)
    have hp : (a0*a2*a4)*(a1*a2*a4)*(a1*a3*a4)*(a0*a1*a3)*(a0*a2*a3) = (b ^ 3) ^ 5 := by
      have : (b ^ 3) ^ 5 = (b ^ 5) * (b ^ 5) * (b ^ 5) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [this, hb]; ac_rfl
    have hl : (5 * b ^ 3) ^ 5 = 3125 * ((a0*a2*a4)*(a1*a2*a4)*(a1*a3*a4)*(a0*a1*a3)*(a0*a2*a3)) := by
      rw [Nat.mul_pow, hp]
    rw [hl]; exact h
  have he4 : 5 * b ^ 4 ≤ e4 := by
    apply le_of_5pow_le_am
    have h := am_gm_5_nat (a1*a2*a3*a4) (a0*a2*a3*a4) (a0*a1*a3*a4) (a0*a1*a2*a4) (a0*a1*a2*a3)
    have hp : (a1*a2*a3*a4)*(a0*a2*a3*a4)*(a0*a1*a3*a4)*(a0*a1*a2*a4)*(a0*a1*a2*a3) = (b ^ 4) ^ 5 := by
      have : (b ^ 4) ^ 5 = (b ^ 5) * (b ^ 5) * (b ^ 5) * (b ^ 5) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [this, hb]; ac_rfl
    have hl : (5 * b ^ 4) ^ 5 = 3125 * ((a1*a2*a3*a4)*(a0*a2*a3*a4)*(a0*a1*a3*a4)*(a0*a1*a2*a4)*(a0*a1*a2*a3)) := by
      rw [Nat.mul_pow, hp]
    rw [hl]; exact h
  have hbin : (1 + b) ^ 5 = 1 + 5 * b + 10 * b ^ 2 + 10 * b ^ 3 + 5 * b ^ 4 + b ^ 5 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega
  have hprod : (1 + a0) * (1 + a1) * (1 + a2) * (1 + a3) * (1 + a4) =
      1 + e1 + (c1 + c2) + (d1 + d2) + e4 + e5 := by
    dsimp only [e1, c1, c2, d1, d2, e4, e5]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
    omega
  rw [hbin, hprod, hb]
  omega

private theorem int_pow5_bound_of_abs (x R : Int) (hR : 0 ≤ R) (hl : -R ≤ x) (hr : x ≤ R) :
    x ^ 5 ≤ R ^ 5 ∧ -(x ^ 5) ≤ R ^ 5 := by
  have pow5_le {u v : Int} (hu : 0 ≤ u) (huv : u ≤ v) : u ^ 5 ≤ v ^ 5 := by
    have hv : 0 ≤ v := Int.le_trans hu huv
    have h2 := Int.mul_le_mul huv huv hu hv
    have hu2 : 0 ≤ u * u := Int.mul_nonneg hu hu
    have hv2 : 0 ≤ v * v := Int.mul_nonneg hv hv
    have h4 := Int.mul_le_mul h2 h2 hu2 hv2
    have hu4 : 0 ≤ (u * u) * (u * u) := Int.mul_nonneg hu2 hu2
    have hv4 : 0 ≤ (v * v) * (v * v) := Int.mul_nonneg hv2 hv2
    have h5 := Int.mul_le_mul h4 huv hu hv4
    have hL : u ^ 5 = u * u * (u * u) * u := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    have hR5 : v ^ 5 = v * v * (v * v) * v := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    rw [hL, hR5]; exact h5
  rcases Int.le_total 0 x with hxp | hxn
  · have hp := pow5_le hxp hr
    have hxp5 : 0 ≤ x ^ 5 := Int.pow_nonneg hxp
    have hr5 : 0 ≤ R ^ 5 := Int.pow_nonneg hR
    exact ⟨hp, by omega⟩
  · have hy_nn : 0 ≤ -x := by omega
    have hy_le : -x ≤ R := by omega
    have hp := pow5_le hy_nn hy_le
    have hyn5 : 0 ≤ (-x) ^ 5 := Int.pow_nonneg hy_nn
    have hodd : (-x) ^ 5 = -(x ^ 5) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [hodd] at hp hyn5
    exact ⟨by omega, hp⟩

private theorem natAbs_sq_cast (z : Int) : ((z.natAbs ^ 2 : Nat) : Int) = z ^ 2 := by
  have hz : ((z.natAbs : Int)) * (z.natAbs : Int) = z * z := by
    rcases Int.le_total 0 z with h | h
    · have ha : (z.natAbs : Int) = z := Int.natAbs_of_nonneg h
      rw [ha]
    · have hn : 0 ≤ -z := by omega
      have ha : (z.natAbs : Int) = -z := by rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg hn
      rw [ha, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have hp1 : z ^ 2 = z * z := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hp2 : z.natAbs ^ 2 = z.natAbs * z.natAbs := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [hp1, hp2, Int.natCast_mul, hz]

theorem klein_f12_5d_luna_slice_bound (t0 t1 t2 t3 t4 t : Int)
    (ht5 : t ^ 5 = t0 * t1 * t2 * t3 * t4) :
    let normSq := (1 + t0^2) * (1 + t1^2) * (1 + t2^2) * (1 + t3^2) * (1 + t4^2)
    let f12 := t^5 * (t^10 - 11 * t^5 - 1)^5
    (27^5 : Int) * f12 ≤ (5^5 : Int) * normSq ^ 6 ∧
    -((27^5 : Int) * f12) ≤ (5^5 : Int) * normSq ^ 6 := by
  have hdiag := klein_f12_diag_sos_bound t
  have hR_nn : 0 ≤ 5 * (1 + t^2)^6 := by
    apply Int.mul_nonneg (by decide)
    have hp : (1 + t^2)^6 = ((1 + t^2)^3)^2 := by
      have : 3 * 2 = 6 := rfl
      rw [← Int.pow_mul, this]
    rw [hp]; exact int_pow2_nonneg _
  have h5 := int_pow5_bound_of_abs (27 * (t * (t^10 - 11 * t^5 - 1))) (5 * (1 + t^2)^6)
    hR_nn (by omega) (by omega)
  have hfL : (27 * (t * (t^10 - 11 * t^5 - 1)))^5 = (27^5 : Int) * (t^5 * (t^10 - 11 * t^5 - 1)^5) := by
    rw [Int.mul_pow, Int.mul_pow]
  have hfR : (5 * (1 + t^2)^6)^5 = (5^5 : Int) * ((1 + t^2)^5)^6 := by
    rw [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul]
  rw [hfL, hfR] at h5
  have hbsq : (t.natAbs ^ 2) ^ 5 =
      (t0.natAbs ^ 2) * (t1.natAbs ^ 2) * (t2.natAbs ^ 2) * (t3.natAbs ^ 2) * (t4.natAbs ^ 2) := by
    have hnat : (t ^ 5).natAbs = (t0 * t1 * t2 * t3 * t4).natAbs := congrArg Int.natAbs ht5
    simp only [Int.natAbs_pow, Int.natAbs_mul] at hnat
    have hpow25 (x : Nat) : (x ^ 2) ^ 5 = (x ^ 5) * (x ^ 5) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    have hp5 (a b c d e : Nat) : a^2 * b^2 * c^2 * d^2 * e^2 = (a * b * c * d * e) * (a * b * c * d * e) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    rw [hpow25, hp5, hnat]
  have ham := one_add_am_gm_5_nat (t0.natAbs^2) (t1.natAbs^2) (t2.natAbs^2) (t3.natAbs^2) (t4.natAbs^2) (t.natAbs^2) hbsq
  have hcast : ((1 + t^2) ^ 5 : Int) ≤ (1 + t0^2) * (1 + t1^2) * (1 + t2^2) * (1 + t3^2) * (1 + t4^2) := by
    have h1 : ∀ z : Int, (1 + z^2) = ((1 + z.natAbs ^ 2 : Nat) : Int) := by
      intro z
      rw [Int.natCast_add, Int.natCast_one, natAbs_sq_cast]
    rw [h1 t, h1 t0, h1 t1, h1 t2, h1 t3, h1 t4]
    exact_mod_cast ham
  have h6 : (((1 + t^2)^5 : Int))^6 ≤ ((1 + t0^2) * (1 + t1^2) * (1 + t2^2) * (1 + t3^2) * (1 + t4^2))^6 := by
    have hp1 : 0 ≤ ((1 + t^2)^5 : Int) := by
      have hsq : (0 : Int) ≤ 1 + t^2 := by have := int_pow2_nonneg t; omega
      exact Int.pow_nonneg hsq
    have hp1_sq : 0 ≤ ((1 + t^2)^5 : Int) * ((1 + t^2)^5 : Int) := Int.mul_nonneg hp1 hp1
    have hp2 : 0 ≤ (1 + t0^2) * (1 + t1^2) * (1 + t2^2) * (1 + t3^2) * (1 + t4^2) := Int.le_trans hp1 hcast
    have hp2_sq := Int.mul_nonneg hp2 hp2
    have hsq1 := Int.mul_le_mul hcast hcast hp1 hp2
    have h4 := Int.mul_le_mul hsq1 hsq1 hp1_sq hp2_sq
    have h6' := Int.mul_le_mul h4 hsq1 hp1_sq (Int.mul_nonneg hp2_sq hp2_sq)
    simpa [Int.pow_succ, Int.mul_assoc] using h6'
  have h5_pos : (0 : Int) ≤ 5 ^ 5 := by decide
  have hR_lift := Int.mul_le_mul_of_nonneg_left h6 h5_pos
  exact ⟨Int.le_trans h5.1 hR_lift, Int.le_trans h5.2 hR_lift⟩

private theorem div2_of_dvd2_sq (x : Nat) (h : 2 ∣ x * x) : 2 ∣ x := by
  rcases h with ⟨k, hk⟩
  have hm : (x * x) % 2 = 0 := by rw [hk]; exact Nat.mul_mod_right 2 k
  have hrem : ((x % 2) * (x % 2)) % 2 = 0 := by rw [← Nat.mul_mod, hm]
  have hlt : x % 2 < 2 := Nat.mod_lt x (by decide)
  have hr : x % 2 = 0 := by
    by_cases h0 : x % 2 = 0
    · exact h0
    · have h1 : x % 2 = 1 := by omega
      rw [h1] at hrem; contradiction
  exact Nat.dvd_of_mod_eq_zero hr

private theorem div3_of_dvd3_sq (x : Nat) (h : 3 ∣ x * x) : 3 ∣ x := by
  rcases h with ⟨k, hk⟩
  have hm : (x * x) % 3 = 0 := by rw [hk]; exact Nat.mul_mod_right 3 k
  have hrem : ((x % 3) * (x % 3)) % 3 = 0 := by rw [← Nat.mul_mod, hm]
  have hlt : x % 3 < 3 := Nat.mod_lt x (by decide)
  have hr : x % 3 = 0 := by
    rcases Nat.lt_trichotomy (x % 3) 1 with h0 | h1 | h2
    · omega
    · rw [h1] at hrem; contradiction
    · have : x % 3 = 2 := by omega
      rw [this] at hrem; contradiction
  exact Nat.dvd_of_mod_eq_zero hr

theorem j4_zero_f12_nonzero_min_norm (f t30 detGW : Nat)
    (hfpos : 0 < f) (hsyz : 1728 * f = t30 ^ 2)
    (hbound : 27 ^ 5 * f ≤ 5 ^ 5 * detGW ^ 6) :
    3 ≤ f ∧ 5 ≤ detGW := by
  have hsq : 1728 * f = t30 * t30 := by simpa [Nat.pow_succ] using hsyz
  have h2_1 : 2 ∣ t30 := div2_of_dvd2_sq t30 ⟨864 * f, by omega⟩
  rcases h2_1 with ⟨a, rfl⟩
  have h4f : 432 * f = a * a := by
    have hL : 1728 * f = 4 * (432 * f) := by omega
    have hR : 2 * a * (2 * a) = 4 * (a * a) := by ac_rfl
    rw [hL, hR] at hsq; omega
  have h2_2 : 2 ∣ a := div2_of_dvd2_sq a ⟨216 * f, by omega⟩
  rcases h2_2 with ⟨b, rfl⟩
  have h108f : 108 * f = b * b := by
    have hL : 432 * f = 4 * (108 * f) := by omega
    have hR : 2 * b * (2 * b) = 4 * (b * b) := by ac_rfl
    rw [hL, hR] at h4f; omega
  have h2_3 : 2 ∣ b := div2_of_dvd2_sq b ⟨54 * f, by omega⟩
  rcases h2_3 with ⟨u, rfl⟩
  have hu : 27 * f = u * u := by
    have hL : 108 * f = 4 * (27 * f) := by omega
    have hR : 2 * u * (2 * u) = 4 * (u * u) := by ac_rfl
    rw [hL, hR] at h108f; omega
  have h3_1 : 3 ∣ u := div3_of_dvd3_sq u ⟨9 * f, by omega⟩
  rcases h3_1 with ⟨v, rfl⟩
  have hv : 3 * f = v * v := by
    have hL : 27 * f = 9 * (3 * f) := by omega
    have hR : 3 * v * (3 * v) = 9 * (v * v) := by ac_rfl
    rw [hL, hR] at hu; omega
  have h3_2 : 3 ∣ v := div3_of_dvd3_sq v ⟨f, by omega⟩
  rcases h3_2 with ⟨w, rfl⟩
  have hf_eq : f = 3 * (w * w) := by
    have hR : 3 * w * (3 * w) = 9 * (w * w) := by ac_rfl
    rw [hR] at hv; omega
  have hwpos : 1 ≤ w := by
    by_cases hw0 : w = 0
    · subst hw0; simp at hf_eq; omega
    · omega
  have hf3 : 3 ≤ f := by
    have : 1 ≤ w * w := Nat.mul_pos hwpos hwpos
    omega
  refine ⟨hf3, ?_⟩
  have h5_4 : 5 ^ 5 * 4 ^ 6 < 27 ^ 5 * 3 := by decide
  have h3_le : 27 ^ 5 * 3 ≤ 5 ^ 5 * detGW ^ 6 := Nat.le_trans (Nat.mul_le_mul_left _ hf3) hbound
  have hlt6 : 4 ^ 6 < detGW ^ 6 := by
    have hmul : 5 ^ 5 * 4 ^ 6 < 5 ^ 5 * detGW ^ 6 := Nat.lt_of_lt_of_le h5_4 h3_le
    exact Nat.lt_of_mul_lt_mul_left hmul
  by_cases hd : detGW ≤ 4
  · have hp := Nat.pow_le_pow_left hd 6
    omega
  · omega

end BobLattice.Bead139
