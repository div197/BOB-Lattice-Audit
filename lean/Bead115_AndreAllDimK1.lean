/-
  Bead 115: All-Dimension Rank-1 Andre Exterior Theorem, Arbitrary-Rank Concavity,
  and Delta = 5 k = 9 Duality
  Standalone Mathlib-free Lean 4 formalization over Int / Nat.
  Formalizes the complete algebraic infrastructure extending Theorem 4.1 to ALL dimensions:
  1) Universal Stuhler-Grayson Polygon Concavity (for ANY length/dimension List Int!):
     if slopes mu_0 >= mu_1 >= ... >= mu_{delta-1}, then for EVERY k >= 2:
       2 * (sumFirst k mus) <= k * (sumFirst 2 mus), i.e., (2/k) * p_U(k) <= p_U(2).
     Specializing k = 2*r gives (2/r) * p_U(2r) <= 2 * p_U(2) for ALL dimensions delta and ALL r >= 1.
  2) Exact AM-GM bounds for Pfaffian / Singular-Value rank r = 2, 3, 4 over 0 <= Int:
     - am_gm_2: 4 * x * y <= (x + y)^2
     - am_gm_3: 27 * x * y * z <= (x + y + z)^3 (via shifted ordered SOS 9x(d1^2+d1 d2+d2^2)+(2d1+d2)^3)
     - am_gm_4: 256 * a * b * c * d <= (a + b + c + d)^4
  3) Delta = 5, k = 9 duality bound: 3 * p_U(5) + p_U(3) <= 9 * p_U(2) with ZERO error term.
-/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    rw [← Int.neg_mul_neg a a]
    exact Int.mul_nonneg hn hn

/-! ## Part 1: Universal Concavity p_U(k) / k <= p_U(2) / 2 for ALL Finite Ranks -/

def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

/-- Non-increasing canonical slopes: mu_1 >= mu_2 >= ... -/
inductive NonInc : List Int → Prop
  | nil : NonInc []
  | single (x : Int) : NonInc [x]
  | cons {x y : Int} {xs : List Int} (hxy : y ≤ x) (hxs : NonInc (y :: xs)) : NonInc (x :: y :: xs)

private theorem le_head_of_nonInc {x : Int} {xs : List Int} (h : NonInc (x :: xs))
    {z : Int} (hz : z ∈ xs) : z ≤ x := by
  induction xs generalizing x with
  | nil => contradiction
  | cons y ys ih =>
    cases h with
    | cons hxy hys =>
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hxy
      · exact Int.le_trans (ih hys hmem) hxy

private theorem sum_le_len_mul_head {x : Int} {xs : List Int} (h : NonInc (x :: xs)) :
    sumList (x :: xs) ≤ ((xs.length : Int) + 1) * x := by
  induction xs generalizing x with
  | nil => simp [sumList]
  | cons y ys ih =>
    cases h with
    | cons hxy hys =>
      have hy := ih hys
      have hlen : ((y :: ys).length : Int) + 1 = ((ys.length : Int) + 1) + 1 := by simp
      have hsum : sumList (x :: y :: ys) = x + sumList (y :: ys) := rfl
      have hmul : ((ys.length : Int) + 1) * y ≤ ((ys.length : Int) + 1) * x :=
        Int.mul_le_mul_of_nonneg_left hxy (by omega)
      rw [hlen, Int.add_mul, Int.one_mul]
      rw [hsum]
      omega

private theorem tail_nonInc {x : Int} {xs : List Int} (h : NonInc (x :: xs)) : NonInc xs := by
  cases h with
  | single => exact NonInc.nil
  | cons _ hys => exact hys

/-- Universal Arbitrary-Dimension Stuhler-Grayson Polygon Concavity:
    For ANY non-increasing slope list (a :: b :: rest) of ANY length k = rest.length + 2 >= 2,
    2 * p_U(k) <= k * p_U(2), i.e., (2/r) * p_U(2r) <= 2 * p_U(2) in Theorem ALL-DIM k = 1. -/
theorem polygon_concavity_all_dims (a b : Int) (rest : List Int)
    (h : NonInc (a :: b :: rest)) :
    2 * sumList (a :: b :: rest) ≤ ((rest.length : Int) + 2) * (a + b) := by
  have hba : b ≤ a := by cases h with | cons hxy _ => exact hxy
  have htail := sum_le_len_mul_head (tail_nonInc h)
  have hsum : sumList (a :: b :: rest) = a + sumList (b :: rest) := rfl
  have hrest_nonneg : 0 ≤ (rest.length : Int) := by omega
  -- From sum(b :: rest) <= (len + 1) * b and b <= a, we bound rest <= len * (a+b)/2!
  have hsum2 : sumList (b :: rest) ≤ ((rest.length : Int) + 1) * b := htail
  have h2b : 2 * b ≤ a + b := by omega
  have hm : ((rest.length : Int)) * (2 * b) ≤ ((rest.length : Int)) * (a + b) :=
    Int.mul_le_mul_of_nonneg_left h2b hrest_nonneg
  have hrhs : ((rest.length : Int) + 2) * (a + b) = 2 * (a + b) + (rest.length : Int) * (a + b) := by
    rw [Int.add_mul, Int.mul_comm 2 (a + b)]
    omega
  have hsplit : ((rest.length : Int) + 1) * b = b + (rest.length : Int) * b := by
    rw [Int.add_mul, Int.one_mul, Int.add_comm]
  have hm2 : 2 * ((rest.length : Int) * b) = (rest.length : Int) * (2 * b) := by
    rw [Int.mul_left_comm]
  rw [hsum, hrhs]
  rw [hsplit] at hsum2
  omega

/-- Delta = 5, k = 9 duality inequality: 3 * p_U(5) + p_U(3) <= 9 * p_U(2) with zero error. -/
theorem delta5_k9_duality_concavity (m1 m2 m3 m4 m5 : Int)
    (h12 : m2 ≤ m1) (h23 : m3 ≤ m2) (h34 : m4 ≤ m3) (h45 : m5 ≤ m4) :
    let p2 := m1 + m2
    let p3 := m1 + m2 + m3
    let p5 := m1 + m2 + m3 + m4 + m5
    3 * p5 + p3 ≤ 9 * p2 := by
  omega

/-! ## Part 2: Pure Polynomial AM-GM Bounds for r = 2, 3, 4 Over Int >= 0 -/

theorem am_gm_2 (x y : Int) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  have h : 0 ≤ (x - y) * (x - y) := int_sq_nonneg _
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x] at *
  omega

private theorem mul_pair (k1 k2 a b : Int) : (k1 * a) * (k2 * b) = (k1 * k2) * (a * b) := by
  rw [Int.mul_assoc k1 a (k2 * b), Int.mul_left_comm a k2 b, ← Int.mul_assoc k1 k2 (a * b)]

private theorem int_sq_add (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

private theorem int_cube_add (a b : Int) :
    (a + b) ^ 3 = a * a * a + 3 * (a * a * b) + 3 * (a * (b * b)) + b * b * b := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_one, int_sq_add]
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
  have e1 : 2 * (a * b) * a = 2 * (a * a * b) := by
    rw [Int.mul_assoc 2 (a * b) a, Int.mul_comm (a * b) a, ← Int.mul_assoc a a b]
  have e2 : b * b * a = a * (b * b) := Int.mul_comm _ _
  have e3 : 2 * (a * b) * b = 2 * (a * (b * b)) := by
    rw [Int.mul_assoc 2 (a * b) b, Int.mul_assoc a b b]
  rw [e1, e2, e3]
  omega

private theorem am_gm_3_ordered (x d1 d2 : Int) (hx : 0 ≤ x) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) :
    27 * (x * (x + d1) * (x + d1 + d2)) ≤ (3 * x + 2 * d1 + d2) ^ 3 := by
  have h1 : 0 ≤ 9 * x * (d1 * d1 + d1 * d2 + d2 * d2) :=
    Int.mul_nonneg (by omega)
      (Int.add_nonneg (Int.add_nonneg (int_sq_nonneg d1) (Int.mul_nonneg hd1 hd2)) (int_sq_nonneg d2))
  have h2 : 0 ≤ (2 * d1 + d2) * (2 * d1 + d2) * (2 * d1 + d2) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hcube : (3 * x + 2 * d1 + d2) ^ 3 =
      27 * (x * x * x) + 27 * (x * x * (2 * d1 + d2)) +
        9 * x * ((2 * d1 + d2) * (2 * d1 + d2)) + (2 * d1 + d2) * (2 * d1 + d2) * (2 * d1 + d2) := by
    rw [Int.add_assoc (3 * x) (2 * d1) d2, int_cube_add (3 * x) (2 * d1 + d2)]
    have sq3 : (3 * x) * (3 * x) = 9 * (x * x) := by
      rw [mul_pair 3 3 x x]; rfl
    have cu3 : (3 * x) * (3 * x) * (3 * x) = 27 * (x * x * x) := by
      rw [sq3, mul_pair 9 3 (x * x) x]; rfl
    have t2 : 3 * ((3 * x) * (3 * x) * (2 * d1 + d2)) = 27 * (x * x * (2 * d1 + d2)) := by
      rw [sq3, Int.mul_assoc 9 (x * x) (2 * d1 + d2), ← Int.mul_assoc 3 9 (x * x * (2 * d1 + d2))]; rfl
    have t3 : 3 * ((3 * x) * ((2 * d1 + d2) * (2 * d1 + d2))) =
        9 * x * ((2 * d1 + d2) * (2 * d1 + d2)) := by
      rw [Int.mul_assoc 3 x ((2 * d1 + d2) * (2 * d1 + d2)),
        ← Int.mul_assoc 3 3 (x * ((2 * d1 + d2) * (2 * d1 + d2))),
        ← Int.mul_assoc (3 * 3) x ((2 * d1 + d2) * (2 * d1 + d2))]; rfl
    rw [cu3, t2, t3]
  have hprod : x * (x + d1) * (x + d1 + d2) =
      x * x * x + x * x * (2 * d1 + d2) + x * (d1 * d1 + d1 * d2) := by
    rw [Int.mul_add x x d1, Int.add_mul (x * x) (x * d1) (x + d1 + d2)]
    rw [Int.mul_add (x * x) (x + d1) d2, Int.mul_add (x * x) x d1]
    rw [Int.mul_add (x * d1) (x + d1) d2, Int.mul_add (x * d1) x d1]
    have a1 : x * d1 * x = x * x * d1 := by
      rw [Int.mul_assoc x d1 x, Int.mul_comm d1 x, ← Int.mul_assoc x x d1]
    have a2 : x * d1 * d1 = x * (d1 * d1) := Int.mul_assoc _ _ _
    have a3 : x * d1 * d2 = x * (d1 * d2) := Int.mul_assoc _ _ _
    have gexp : x * x * (2 * d1 + d2) = 2 * (x * x * d1) + x * x * d2 := by
      rw [Int.mul_add (x * x) (2 * d1) d2, ← Int.mul_assoc (x * x) 2 d1,
        Int.mul_comm (x * x) 2, Int.mul_assoc 2 (x * x) d1]
    rw [a1, a2, a3, gexp, Int.mul_add x (d1 * d1) (d1 * d2)]
    omega
  have hexp2 : 27 * (x * (x + d1) * (x + d1 + d2)) =
      27 * (x * x * x) + 27 * (x * x * (2 * d1 + d2)) + 9 * x * (3 * (d1 * d1 + d1 * d2)) := by
    rw [hprod, Int.mul_add, Int.mul_add]
    have b1 : 9 * x * (3 * (d1 * d1 + d1 * d2)) = 27 * (x * (d1 * d1 + d1 * d2)) := by
      rw [mul_pair 9 3 x (d1 * d1 + d1 * d2)]; rfl
    rw [b1]
  have hs_sq : (2 * d1 + d2) * (2 * d1 + d2) - 3 * (d1 * d1 + d1 * d2) =
      d1 * d1 + d1 * d2 + d2 * d2 := by
    rw [int_sq_add (2 * d1) d2, mul_pair 2 2 d1 d1, Int.mul_assoc 2 d1 d2,
      ← Int.mul_assoc 2 2 (d1 * d2), Int.mul_add 3 (d1 * d1) (d1 * d2)]
    omega
  have hdiff : 9 * x * ((2 * d1 + d2) * (2 * d1 + d2)) - 9 * x * (3 * (d1 * d1 + d1 * d2)) =
      9 * x * (d1 * d1 + d1 * d2 + d2 * d2) := by
    rw [← Int.mul_sub, hs_sq]
  rw [hcube, hexp2]
  omega

/-- General Unordered 3-variable AM-GM over Int >= 0: 27 * x * y * z <= (x + y + z)^3. -/
theorem am_gm_3 (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  rcases Int.le_total x y with hxy | hyx
  · rcases Int.le_total y z with hyz | hzy
    · have hord := am_gm_3_ordered x (y - x) (z - y) hx (by omega) (by omega)
      have hp : x * (x + (y - x)) * (x + (y - x) + (z - y)) = x * y * z := by
        rw [show x + (y - x) = y from by omega, show y + (z - y) = z from by omega]
      rwa [hp, show 3 * x + 2 * (y - x) + (z - y) = x + y + z from by omega] at hord
    · rcases Int.le_total x z with hxz | hzx
      · have hord := am_gm_3_ordered x (z - x) (y - z) hx (by omega) (by omega)
        have hp : x * (x + (z - x)) * (x + (z - x) + (y - z)) = x * y * z := by
          rw [show x + (z - x) = z from by omega, show z + (y - z) = y from by omega, Int.mul_assoc, Int.mul_comm z y, ← Int.mul_assoc]
        rwa [hp, show 3 * x + 2 * (z - x) + (y - z) = x + y + z from by omega] at hord
      · have hord := am_gm_3_ordered z (x - z) (y - x) hz (by omega) (by omega)
        have hp : z * (z + (x - z)) * (z + (x - z) + (y - x)) = x * y * z := by
          rw [show z + (x - z) = x from by omega, show x + (y - x) = y from by omega, Int.mul_comm z x, Int.mul_assoc x z y, Int.mul_comm z y, ← Int.mul_assoc]
        rwa [hp, show 3 * z + 2 * (x - z) + (y - x) = x + y + z from by omega] at hord
  · rcases Int.le_total x z with hxz | hzx
    · have hord := am_gm_3_ordered y (x - y) (z - x) hy (by omega) (by omega)
      have hp : y * (y + (x - y)) * (y + (x - y) + (z - x)) = x * y * z := by
        rw [show y + (x - y) = x from by omega, show x + (z - x) = z from by omega, Int.mul_comm y x]
      rwa [hp, show 3 * y + 2 * (x - y) + (z - x) = x + y + z from by omega] at hord
    · rcases Int.le_total y z with hyz | hzy
      · have hord := am_gm_3_ordered y (z - y) (x - z) hy (by omega) (by omega)
        have hp : y * (y + (z - y)) * (y + (z - y) + (x - z)) = x * y * z := by
          rw [show y + (z - y) = z from by omega, show z + (x - z) = x from by omega, Int.mul_comm (y * z) x, Int.mul_assoc x y z]
        rwa [hp, show 3 * y + 2 * (z - y) + (x - z) = x + y + z from by omega] at hord
      · have hord := am_gm_3_ordered z (y - z) (x - y) hz (by omega) (by omega)
        have hp : z * (z + (y - z)) * (z + (y - z) + (x - y)) = x * y * z := by
          rw [show z + (y - z) = y from by omega, show y + (x - y) = x from by omega, Int.mul_comm (z * y) x, Int.mul_comm z y, Int.mul_assoc x y z]
        rwa [hp, show 3 * z + 2 * (y - z) + (x - y) = x + y + z from by omega] at hord

/-- General 4-variable AM-GM over Int >= 0: 256 * a * b * c * d <= (a + b + c + d)^4. -/
theorem am_gm_4 (a b c d : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h12 : 4 * (a * b) ≤ (a + b) * (a + b) := am_gm_2 a b
  have h34 : 4 * (c * d) ≤ (c + d) * (c + d) := am_gm_2 c d
  have h12nn : 0 ≤ 4 * (a * b) := Int.mul_nonneg (by omega) (Int.mul_nonneg ha hb)
  have h34nn : 0 ≤ 4 * (c * d) := Int.mul_nonneg (by omega) (Int.mul_nonneg hc hd)
  have hm1234 : (4 * (a * b)) * (4 * (c * d)) ≤ ((a + b) * (a + b)) * ((c + d) * (c + d)) :=
    Int.mul_le_mul h12 h34 h34nn (Int.mul_nonneg (by omega) (by omega))
  have htop : 4 * ((a + b) * (c + d)) ≤ (a + b + c + d) * (a + b + c + d) := by
    have t := am_gm_2 (a + b) (c + d)
    have hsum : a + b + (c + d) = a + b + c + d := by omega
    rwa [hsum] at t
  have htop_nn : 0 ≤ 4 * ((a + b) * (c + d)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  have htop2 : (4 * ((a + b) * (c + d))) * (4 * ((a + b) * (c + d))) ≤
      ((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d)) :=
    Int.mul_le_mul htop htop htop_nn (Int.mul_nonneg (by omega) (by omega))
  have hl1 : (4 * (a * b)) * (4 * (c * d)) = 16 * (a * b * c * d) := by
    rw [mul_pair 4 4 (a * b) (c * d), ← Int.mul_assoc (a * b) c d]
    rfl
  have hr1 : ((a + b) * (a + b)) * ((c + d) * (c + d)) = ((a + b) * (c + d)) * ((a + b) * (c + d)) :=
    mul_pair (a + b) (c + d) (a + b) (c + d)
  have hl2 : (4 * ((a + b) * (c + d))) * (4 * ((a + b) * (c + d))) =
      16 * (((a + b) * (c + d)) * ((a + b) * (c + d))) := by
    rw [mul_pair 4 4 ((a + b) * (c + d)) ((a + b) * (c + d))]
    rfl
  have hr2 : ((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d)) =
      (a + b + c + d) ^ 4 := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one]
    rw [Int.mul_assoc ((a + b + c + d) * (a + b + c + d)) (a + b + c + d) (a + b + c + d)]
  rw [hl1, hr1] at hm1234
  rw [hl2, hr2] at htop2
  have hcomb : 16 * (16 * (a * b * c * d)) ≤ 16 * (((a + b) * (c + d)) * ((a + b) * (c + d))) :=
    Int.mul_le_mul_of_nonneg_left hm1234 (by omega)
  have h256 : 16 * (16 * (a * b * c * d)) = 256 * (a * b * c * d) := by omega
  omega
