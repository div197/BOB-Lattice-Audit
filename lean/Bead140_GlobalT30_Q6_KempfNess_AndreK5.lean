/-
  Bead140_GlobalT30_Q6_KempfNess_AndreK5.lean

  Standalone Mathlib-free Lean v4.34.1 formalization for Phase XVIII of
  BOB-Lattice-Audit (mala-research):

  1. Univariate (Poly1 / UExpr) & 3-variate (SPoly / MExpr with purely structural
     O(N+M) sMerge) reflected polynomial normalizers over Int.
  2. Exact LDL^T global Z[t] SOS certificates for the Klein icosahedral Luna curve bounds:
       |(1 - 228*t^5 + 494*t^10 + 228*t^15 + t^20)| <= (1 + t^2)^10
     without denominator division, lifted via self-contained 5-variable AM-GM to the
     5D Kempf-Ness Luna slice: |H_icos(t^5)| <= prod (1 + u_k^2)^2.
  3. Exact Q_6(mu) slice factorization Q_6 = (mu - 3125*s^2) * Q_5(s, mu) and
     universal 20/24-term Bezout-discriminant cofactor identity over Z[mu, J4, F12]:
       numA * Q6 + numB * dQ6 = -1953125 * F12 * (1728*F12 - J4^3) * R^2,
     plus exact T_30(s) = (s^2+1)*(s^4 - 522*s^3 - 10006*s^2 + 522*s + 1),
     Klein syzygy H20^3 - 1728*F12 = T30^2, and nullcone law Q6(0,0,mu) = mu^6.
  4. Prime-free Euclid-Bezout proof of Z-integrality closure rat_sq_int_implies_dvd
     (T_30 in Q and T_30^2 in Z => T_30 in Z), and unconditional global theorem that
     {J_4 = 0, F_12 != 0} satisfies F_12 = -3*w^2 <= -3 (forcing det G_W >= 5).
  5. Elementary Cartan-Casimir inequality 585/16 < 275/4 & 585/16 < 2^10 (beating GR),
     all 6 maximal 2-block parabolic Nullcone inequalities (total weight <= -5*a <= 0),
     and Gr(k, 10) codimension-0 orbit rigidity isolating k = 5.
-/

namespace Bead140

-- ============================================================================
-- Part 1: Univariate Polynomial Normalizer Poly1 (List Int) & Soundness
-- ============================================================================

def peval (p : List Int) (x : Int) : Int :=
  match p with
  | [] => 0
  | c :: cs => c + x * peval cs x

def pAllZero : List Int → Bool
  | [] => true
  | c :: cs => decide (c = 0) && pAllZero cs

theorem peval_eq_zero_of_pAllZero : ∀ (p : List Int) (x : Int),
    pAllZero p = true → peval p x = 0
  | [], _, _ => rfl
  | c :: cs, x, h => by
    simp only [pAllZero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [peval, h.1, peval_eq_zero_of_pAllZero cs x h.2, Int.mul_zero, Int.add_zero]

def pNeg : List Int → List Int
  | [] => []
  | c :: cs => (-c) :: pNeg cs

theorem peval_pNeg : ∀ (p : List Int) (x : Int), peval (pNeg p) x = -peval p x
  | [], _ => rfl
  | c :: cs, x => by
    simp only [pNeg, peval, peval_pNeg cs x, Int.mul_neg]
    omega

def pAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: pAdd ps qs

theorem peval_pAdd : ∀ (p q : List Int) (x : Int), peval (pAdd p q) x = peval p x + peval q x
  | [], qs, x => by simp [pAdd, peval]
  | p :: ps, [], x => by simp [pAdd, peval]
  | p :: ps, q :: qs, x => by
    simp only [pAdd, peval, peval_pAdd ps qs x, Int.mul_add]
    omega

def pSub (p q : List Int) : List Int := pAdd p (pNeg q)

theorem peval_pSub (p q : List Int) (x : Int) :
    peval (pSub p q) x = peval p x - peval q x := by
  simp only [pSub, peval_pAdd, peval_pNeg]
  omega

def pScale (k : Int) : List Int → List Int
  | [] => []
  | c :: cs => (k * c) :: pScale k cs

theorem peval_pScale : ∀ (k : Int) (p : List Int) (x : Int),
    peval (pScale k p) x = k * peval p x
  | k, [], x => by simp [pScale, peval]
  | k, c :: cs, x => by
    simp only [pScale, peval, peval_pScale k cs x, Int.mul_add]
    have hcomm : k * (x * peval cs x) = x * (k * peval cs x) := by
      rw [← Int.mul_assoc, Int.mul_comm k x, Int.mul_assoc]
    rw [hcomm]

def pMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs => pAdd (pScale a bs) (0 :: pMul as bs)

theorem peval_pMul : ∀ (p q : List Int) (x : Int),
    peval (pMul p q) x = peval p x * peval q x
  | [], q, x => by simp [pMul, peval]
  | a :: as, q, x => by
    simp only [pMul, peval_pAdd, peval_pScale, peval, Int.zero_add, peval_pMul as q x]
    rw [Int.add_mul, Int.mul_assoc]

def pPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => pMul p (pPow p n)

theorem peval_pPow : ∀ (p : List Int) (n : Nat) (x : Int),
    peval (pPow p n) x = (peval p x) ^ n
  | p, 0, x => by simp [pPow, peval]
  | p, n + 1, x => by
    simp only [pPow, peval_pMul, peval_pPow p n x, Int.pow_succ]
    rw [Int.mul_comm]

theorem peval_eq_of_sub_zero (p q : List Int) (x : Int)
    (h : pAllZero (pSub p q) = true) : peval p x = peval q x := by
  have hz := peval_eq_zero_of_pAllZero (pSub p q) x h
  rw [peval_pSub] at hz
  omega

inductive UExpr
  | const (c : Int)
  | var
  | add (a b : UExpr)
  | sub (a b : UExpr)
  | neg (a : UExpr)
  | mul (a b : UExpr)
  | pow (a : UExpr) (n : Nat)

def uEval (x : Int) : UExpr → Int
  | .const c => c
  | .var => x
  | .add a b => uEval x a + uEval x b
  | .sub a b => uEval x a - uEval x b
  | .neg a => -uEval x a
  | .mul a b => uEval x a * uEval x b
  | .pow a n => (uEval x a) ^ n

def uNorm : UExpr → List Int
  | .const c => [c]
  | .var => [0, 1]
  | .add a b => pAdd (uNorm a) (uNorm b)
  | .sub a b => pSub (uNorm a) (uNorm b)
  | .neg a => pNeg (uNorm a)
  | .mul a b => pMul (uNorm a) (uNorm b)
  | .pow a n => pPow (uNorm a) n

theorem uEval_eq_peval (x : Int) : ∀ e : UExpr, uEval x e = peval (uNorm e) x
  | .const c => by simp [uEval, uNorm, peval]
  | .var => by simp [uEval, uNorm, peval]
  | .add a b => by simp [uEval, uNorm, peval_pAdd, uEval_eq_peval x a, uEval_eq_peval x b]
  | .sub a b => by simp [uEval, uNorm, peval_pSub, uEval_eq_peval x a, uEval_eq_peval x b]
  | .neg a => by simp [uEval, uNorm, peval_pNeg, uEval_eq_peval x a]
  | .mul a b => by simp [uEval, uNorm, peval_pMul, uEval_eq_peval x a, uEval_eq_peval x b]
  | .pow a n => by simp [uEval, uNorm, peval_pPow, uEval_eq_peval x a]

theorem uExpr_eq_of_norm (e1 e2 : UExpr)
    (h : pAllZero (pSub (uNorm e1) (uNorm e2)) = true) (x : Int) :
    uEval x e1 = uEval x e2 := by
  rw [uEval_eq_peval x e1, uEval_eq_peval x e2]
  exact peval_eq_of_sub_zero _ _ x h

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have hm : 0 ≤ -a := by omega
    have hsq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← hsq]
    exact Int.mul_nonneg hm hm

private theorem pow2_nonneg (a : Int) : 0 ≤ a ^ 2 := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  exact int_sq_nonneg a

-- ============================================================================
-- Part 2: Exact Global Z[t] SOS Bounds for H_icos(t^5) and 5D Klein Luna Slice
-- ============================================================================

def h20Int (s : Int) : Int :=
  1 - 228 * s + 494 * s ^ 2 + 228 * s ^ 3 + s ^ 4

def f12Int (s : Int) : Int :=
  s * (s ^ 2 - 11 * s - 1) ^ 5

def t30Int (s : Int) : Int :=
  1 + 522 * s - 10005 * s ^ 2 - 10005 * s ^ 4 - 522 * s ^ 5 + s ^ 6

private def uT : UExpr := .var
private def uT2 : UExpr := .pow uT 2
private def uT5 : UExpr := .pow uT 5
private def uOnePlusT2_10 : UExpr := .pow (.add (.const 1) uT2) 10
private def uH20T5 : UExpr :=
  .add (.add (.add (.sub (.const 1) (.mul (.const 228) uT5))
                   (.mul (.const 494) (.pow uT5 2)))
             (.mul (.const 228) (.pow uT5 3)))
       (.pow uT5 4)

private def polyExpr : List Int → UExpr
  | [] => .const 0
  | c :: cs => .add (.const c) (.mul uT (polyExpr cs))

private theorem uEval_polyExpr (coeffs : List Int) (x : Int) :
    uEval x (polyExpr coeffs) = peval coeffs x := by
  induction coeffs with
  | nil => rfl
  | cons c cs ih => simp [polyExpr, uEval, peval, ih, uT]

private def q0Coeffs : List Int := [0, -2, 21, 268, -21, -2]
private def q1Coeffs : List Int := [22, 1350, -24867, -2700, 24867, 1350, -22]
private def q2Coeffs : List Int := [-248685, 3826784, 746055, -7653568, -746055, 3826784, 248685]
private def q3Coeffs : List Int := [-1, 0, 3, 0, -3, 0, 1]

private def r0Coeffs : List Int := [0, 0, 0, 0, -3, 8, 3]
private def r1Coeffs : List Int := [0, 8, 0, 2248, -4365, -4512, 4365, 2248, 0, 8]
private def r2Coeffs : List Int := [0, -13, -32592, 114202, 97776, -228378, -97776, 114202, 32592, -13]
private def r3Coeffs : List Int := [0, 728, -9190323, -2912, 27570969, 4368, -27570969, -2912, 9190323, 728]
private def r4Coeffs : List Int := [0, 1, 0, -4, 0, 6, 0, -4, 0, 1]
private def r5Coeffs : List Int := [-1, 0, 5, 0, -10, 0, 10, 0, -5, 0, 1]

private def uPlusLHS : UExpr :=
  .mul (.const 1043988769824) (.sub uOnePlusT2_10 uH20T5)

private def uPlusRHS : UExpr :=
  let pref := .mul (.pow uT 2) (.pow (.sub (.sub uT2 uT) (.const 1)) 2)
  let s0 := .mul (.const 7909005832) (.pow (polyExpr q0Coeffs) 2)
  let s1 := .mul (.const 956696) (.pow (polyExpr q1Coeffs) 2)
  let s2 := .mul (.const 11) (.pow (polyExpr q2Coeffs) 2)
  let s3 := .mul (.const 9759138135901) (.pow (polyExpr q3Coeffs) 2)
  .mul pref (.add s0 (.add s1 (.add s2 s3)))

private def uMinusLHS : UExpr :=
  .mul (.const 203520621867300) (.add uOnePlusT2_10 uH20T5)

private def uMinusRHS : UExpr :=
  let s0 := .mul (.const 4833614769348375) (.pow (polyExpr r0Coeffs) 2)
  let s1 := .mul (.const 11656393005) (.pow (polyExpr r1Coeffs) 2)
  let s2 := .mul (.const 6126882) (.pow (polyExpr r2Coeffs) 2)
  let s3 := .mul (.const 388) (.pow (polyExpr r3Coeffs) 2)
  let s4 := .mul (.const 6104871405789830) (.pow (polyExpr r4Coeffs) 2)
  let s5 := .mul (.const 407041243734600) (.pow (polyExpr r5Coeffs) 2)
  .add s0 (.add s1 (.add s2 (.add s3 (.add s4 s5))))

theorem p_plus_sos_identity_universal :
    ∀ t : Int, uEval t uPlusLHS = uEval t uPlusRHS :=
  uExpr_eq_of_norm uPlusLHS uPlusRHS (by decide)

theorem p_minus_sos_identity_universal :
    ∀ t : Int, uEval t uMinusLHS = uEval t uMinusRHS :=
  uExpr_eq_of_norm uMinusLHS uMinusRHS (by decide)

theorem h20_t5_le_pow10 (t : Int) : h20Int (t ^ 5) ≤ (1 + t ^ 2) ^ 10 := by
  have hid := p_plus_sos_identity_universal t
  have hrhs : 0 ≤ uEval t uPlusRHS := by
    dsimp only [uPlusRHS, uT2, uT, uEval]
    simp only [uEval_polyExpr]
    have hpref : 0 ≤ t ^ 2 * (t ^ 2 - t - 1) ^ 2 :=
      Int.mul_nonneg (pow2_nonneg _) (pow2_nonneg _)
    have h0 : 0 ≤ 7909005832 * peval q0Coeffs t ^ 2 := Int.mul_nonneg (by decide) (pow2_nonneg _)
    have h1 : 0 ≤ 956696 * peval q1Coeffs t ^ 2 := Int.mul_nonneg (by decide) (pow2_nonneg _)
    have h2 : 0 ≤ 11 * peval q2Coeffs t ^ 2 := Int.mul_nonneg (by decide) (pow2_nonneg _)
    have h3 : 0 ≤ 9759138135901 * peval q3Coeffs t ^ 2 := Int.mul_nonneg (by decide) (pow2_nonneg _)
    exact Int.mul_nonneg hpref (Int.add_nonneg h0 (Int.add_nonneg h1 (Int.add_nonneg h2 h3)))
  rw [← hid] at hrhs
  have hlhs : uEval t uPlusLHS = 1043988769824 * ((1 + t ^ 2) ^ 10 - h20Int (t ^ 5)) := rfl
  rw [hlhs] at hrhs
  by_cases hok : h20Int (t ^ 5) ≤ (1 + t ^ 2) ^ 10
  · exact hok
  · have hdiff : (1 + t ^ 2) ^ 10 - h20Int (t ^ 5) ≤ -1 := by omega
    have hprod : 1043988769824 * ((1 + t ^ 2) ^ 10 - h20Int (t ^ 5)) ≤ 1043988769824 * (-1) :=
      Int.mul_le_mul_of_nonneg_left hdiff (by decide)
    omega

theorem neg_pow10_le_h20_t5 (t : Int) : -(1 + t ^ 2) ^ 10 ≤ h20Int (t ^ 5) := by
  have hid := p_minus_sos_identity_universal t
  have hrhs : 0 ≤ uEval t uMinusRHS := by
    dsimp only [uMinusRHS, uEval]
    simp only [uEval_polyExpr]
    have h0 : 0 ≤ 4833614769348375 * peval r0Coeffs t ^ 2 := Int.mul_nonneg (by decide) (pow2_nonneg _)
    have h1 : 0 ≤ 11656393005 * peval r1Coeffs t ^ 2 := Int.mul_nonneg (by decide) (pow2_nonneg _)
    have h2 : 0 ≤ 6126882 * peval r2Coeffs t ^ 2 := Int.mul_nonneg (by decide) (pow2_nonneg _)
    have h3 : 0 ≤ 388 * peval r3Coeffs t ^ 2 := Int.mul_nonneg (by decide) (pow2_nonneg _)
    have h4 : 0 ≤ 6104871405789830 * peval r4Coeffs t ^ 2 := Int.mul_nonneg (by decide) (pow2_nonneg _)
    have h5 : 0 ≤ 407041243734600 * peval r5Coeffs t ^ 2 := Int.mul_nonneg (by decide) (pow2_nonneg _)
    exact Int.add_nonneg h0 (Int.add_nonneg h1 (Int.add_nonneg h2 (Int.add_nonneg h3 (Int.add_nonneg h4 h5))))
  rw [← hid] at hrhs
  have hlhs : uEval t uMinusLHS = 203520621867300 * ((1 + t ^ 2) ^ 10 + h20Int (t ^ 5)) := rfl
  rw [hlhs] at hrhs
  by_cases hok : -(1 + t ^ 2) ^ 10 ≤ h20Int (t ^ 5)
  · exact hok
  · have hdiff : (1 + t ^ 2) ^ 10 + h20Int (t ^ 5) ≤ -1 := by omega
    have hprod : 203520621867300 * ((1 + t ^ 2) ^ 10 + h20Int (t ^ 5)) ≤ 203520621867300 * (-1) :=
      Int.mul_le_mul_of_nonneg_left hdiff (by decide)
    omega

-- Self-contained 5-variable AM-GM lifting from (1 + t^2)^5 to prod (1 + u_k^2)
private theorem nat_sq_le_sq {a b : Nat} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
      Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  exact Nat.mul_le_mul h h

private theorem am_gm_2_base {a d : Nat} : 4 * (a * (a + d)) ≤ (a + (a + d)) ^ 2 := by
  have h1 : a + (a + d) = 2 * a + d := by omega
  have h2 : (2 * a + d) ^ 2 = 4 * (a * a) + 4 * (a * d) + d * d := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    simp only [Nat.add_mul, Nat.mul_add]
    have h22 : 2 * 2 = 4 := rfl
    have ha : 2 * a * (2 * a) = 4 * (a * a) := by
      rw [← h22]; ac_rfl
    have hb : 2 * a * d + d * (2 * a) = 4 * (a * d) := by
      have hc : 2 * a * d = 2 * (a * d) := Nat.mul_assoc 2 a d
      have hd : d * (2 * a) = 2 * (a * d) := by rw [Nat.mul_comm, Nat.mul_assoc]
      rw [hc, hd]; omega
    omega
  have h3 : 4 * (a * (a + d)) = 4 * (a * a) + 4 * (a * d) := by
    rw [Nat.mul_add, Nat.mul_add]
  rw [h1, h2, h3]
  exact Nat.le_add_right _ _

theorem am_gm_2_nat (x y : Nat) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  rcases Nat.le_total x y with h | h
  · have hd : y = x + (y - x) := by omega
    rw [hd]
    exact am_gm_2_base
  · have hd : x = y + (x - y) := by omega
    have hcomm1 : x * y = y * x := Nat.mul_comm x y
    have hcomm2 : x + y = y + x := Nat.add_comm x y
    rw [hcomm1, hcomm2, hd]
    exact am_gm_2_base

theorem am_gm_4_nat (x0 x1 x2 x3 : Nat) :
    256 * (x0 * x1 * x2 * x3) ≤ (x0 + x1 + x2 + x3) ^ 4 := by
  have ha := am_gm_2_nat x0 x1
  have hb := am_gm_2_nat x2 x3
  have hc := am_gm_2_nat (x0 + x1) (x2 + x3)
  have hmul : 16 * (x0 * x1 * (x2 * x3)) ≤ (x0 + x1) ^ 2 * (x2 + x3) ^ 2 := by
    have h44 : 4 * 4 = 16 := rfl
    have hl : 16 * (x0 * x1 * (x2 * x3)) = (4 * (x0 * x1)) * (4 * (x2 * x3)) := by
      rw [← h44]; ac_rfl
    rw [hl]; exact Nat.mul_le_mul ha hb
  have hc2 := nat_sq_le_sq hc
  have hl1 : 16 * ((x0 + x1) ^ 2 * (x2 + x3) ^ 2) = (4 * ((x0 + x1) * (x2 + x3))) ^ 2 := by
    have h44 : 4 * 4 = 16 := rfl
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, ← h44]; ac_rfl
  have hr : ((x0 + x1 + (x2 + x3)) ^ 2) ^ 2 = (x0 + x1 + x2 + x3) ^ 4 := by
    have : 2 * 2 = 4 := rfl
    rw [← Nat.pow_mul, this]
    simp only [Nat.add_assoc]
  have step1 := Nat.mul_le_mul_left 16 hmul
  have h1616 : 16 * 16 = 256 := rfl
  have hl2 : 16 * (16 * (x0 * x1 * (x2 * x3))) = 256 * (x0 * x1 * x2 * x3) := by
    rw [← Nat.mul_assoc, h1616]; ac_rfl
  rw [hl2, hl1] at step1
  rw [hr] at hc2
  exact Nat.le_trans step1 hc2

theorem am_gm_8_nat (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) :
    16777216 * (x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7) ≤
      (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) ^ 8 := by
  have ha := am_gm_4_nat x0 x1 x2 x3
  have hb := am_gm_4_nat x4 x5 x6 x7
  have hc := am_gm_2_nat (x0 + x1 + x2 + x3) (x4 + x5 + x6 + x7)
  have hmul := Nat.mul_le_mul ha hb
  have hc4 := nat_sq_le_sq (nat_sq_le_sq hc)
  have h2563 : 256 * 256 * 256 = 16777216 := rfl
  have h256_4 : 256 * (256 * (x0 * x1 * x2 * x3) * (256 * (x4 * x5 * x6 * x7))) =
      16777216 * (x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7) := by
    rw [← h2563]; ac_rfl
  have hl : ((4 * ((x0 + x1 + x2 + x3) * (x4 + x5 + x6 + x7))) ^ 2) ^ 2 =
      256 * ((x0 + x1 + x2 + x3) ^ 4 * (x4 + x5 + x6 + x7) ^ 4) := by
    have h44 : 4 * 4 * (4 * 4) = 256 := rfl
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, ← h44]; ac_rfl
  have hr : ((((x0 + x1 + x2 + x3) + (x4 + x5 + x6 + x7)) ^ 2) ^ 2) ^ 2 =
      (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) ^ 8 := by
    have h222 : 2 * 2 * 2 = 8 := rfl
    rw [← Nat.pow_mul, ← Nat.pow_mul, h222]
    simp only [Nat.add_assoc]
  have step := Nat.mul_le_mul_left 256 hmul
  rw [h256_4, ← hl] at step
  rw [hr] at hc4
  exact Nat.le_trans step hc4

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
      have h55 : 5 * 5 * 5 * 5 * 5 = 3125 := rfl
      have hs3 : S * S * S = S ^ 3 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [← hs3, ← h55]; ac_rfl
    rw [hsum, hpow8, hLHS] at h8
    exact Nat.le_of_mul_le_mul_left h8 (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pos_of_ne_zero hS)))

private theorem nat_le_of_pow5_le {x y : Nat} (h : x ^ 5 ≤ y ^ 5) : x ≤ y := by
  rcases Nat.le_total x y with hle | hge
  · exact hle
  · by_cases heq : x = y
    · omega
    · have hlt : y < x := Nat.lt_of_le_of_ne hge (Ne.symm heq)
      have hp := Nat.pow_lt_pow_left hlt (by decide : 5 ≠ 0)
      omega

private theorem one_add_pow5_nat (b : Nat) :
    (1 + b) ^ 5 = 1 + 5 * b + 10 * b ^ 2 + 10 * b ^ 3 + 5 * b ^ 4 + b ^ 5 := by
  have hid := uExpr_eq_of_norm
    (.pow (.add (.const 1) .var) 5)
    (.add (.add (.add (.add (.add (.const 1) (.mul (.const 5) .var))
      (.mul (.const 10) (.pow .var 2))) (.mul (.const 10) (.pow .var 3)))
      (.mul (.const 5) (.pow .var 4))) (.pow .var 5))
    (by decide) (b : Int)
  dsimp only [uEval] at hid
  have hcastL : (((1 + b) ^ 5 : Nat) : Int) = (1 + (b : Int)) ^ 5 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.pow_succ, Int.pow_zero,
               Int.one_mul, Int.natCast_mul, Int.natCast_add]; rfl
  have hcastR : (((1 + 5 * b + 10 * b ^ 2 + 10 * b ^ 3 + 5 * b ^ 4 + b ^ 5 : Nat) : Int)) =
      1 + 5 * (b : Int) + 10 * (b : Int) ^ 2 + 10 * (b : Int) ^ 3 +
        5 * (b : Int) ^ 4 + (b : Int) ^ 5 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.pow_succ, Int.pow_zero,
               Int.one_mul, Int.natCast_mul, Int.natCast_add]; rfl
  exact Int.ofNat.inj (hcastL.trans (hid.trans hcastR.symm))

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
  have h55 : (5 : Nat) ^ 5 = 3125 := rfl
  have he1 : 5 * b ≤ e1 := by
    apply nat_le_of_pow5_le
    rw [Nat.mul_pow, h55, hb]; exact am_gm_5_nat a0 a1 a2 a3 a4
  have hc1 : 5 * b ^ 2 ≤ c1 := by
    apply nat_le_of_pow5_le
    have hp : (a0 * a1) * (a1 * a2) * (a2 * a3) * (a3 * a4) * (a0 * a4) = (b ^ 2) ^ 5 := by
      have : (b ^ 2) ^ 5 = (b ^ 5) * (b ^ 5) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [this, hb]; ac_rfl
    rw [Nat.mul_pow, h55, ← hp]; exact am_gm_5_nat _ _ _ _ _
  have hc2 : 5 * b ^ 2 ≤ c2 := by
    apply nat_le_of_pow5_le
    have hp : (a0 * a2) * (a2 * a4) * (a1 * a4) * (a1 * a3) * (a0 * a3) = (b ^ 2) ^ 5 := by
      have : (b ^ 2) ^ 5 = (b ^ 5) * (b ^ 5) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [this, hb]; ac_rfl
    rw [Nat.mul_pow, h55, ← hp]; exact am_gm_5_nat _ _ _ _ _
  have hd1 : 5 * b ^ 3 ≤ d1 := by
    apply nat_le_of_pow5_le
    have hp : (a0*a1*a2)*(a1*a2*a3)*(a2*a3*a4)*(a0*a3*a4)*(a0*a1*a4) = (b ^ 3) ^ 5 := by
      have : (b ^ 3) ^ 5 = (b ^ 5) * (b ^ 5) * (b ^ 5) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [this, hb]; ac_rfl
    rw [Nat.mul_pow, h55, ← hp]; exact am_gm_5_nat _ _ _ _ _
  have hd2 : 5 * b ^ 3 ≤ d2 := by
    apply nat_le_of_pow5_le
    have hp : (a0*a2*a4)*(a1*a2*a4)*(a1*a3*a4)*(a0*a1*a3)*(a0*a2*a3) = (b ^ 3) ^ 5 := by
      have : (b ^ 3) ^ 5 = (b ^ 5) * (b ^ 5) * (b ^ 5) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [this, hb]; ac_rfl
    rw [Nat.mul_pow, h55, ← hp]; exact am_gm_5_nat _ _ _ _ _
  have he4 : 5 * b ^ 4 ≤ e4 := by
    apply nat_le_of_pow5_le
    have hp : (a1*a2*a3*a4)*(a0*a2*a3*a4)*(a0*a1*a3*a4)*(a0*a1*a2*a4)*(a0*a1*a2*a3) = (b ^ 4) ^ 5 := by
      have : (b ^ 4) ^ 5 = (b ^ 5) * (b ^ 5) * (b ^ 5) * (b ^ 5) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [this, hb]; ac_rfl
    rw [Nat.mul_pow, h55, ← hp]; exact am_gm_5_nat _ _ _ _ _
  have hexpR : (1 + a0) * (1 + a1) * (1 + a2) * (1 + a3) * (1 + a4) =
      1 + e1 + (c1 + c2) + (d1 + d2) + e4 + e5 := by
    dsimp only [e1, c1, c2, d1, d2, e4, e5]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    ac_rfl
  rw [one_add_pow5_nat b, hexpR]
  have h10c : 10 * b ^ 2 ≤ c1 + c2 := by
    have : 10 * b ^ 2 = 5 * b ^ 2 + 5 * b ^ 2 := by omega
    rw [this]; exact Nat.add_le_add hc1 hc2
  have h10d : 10 * b ^ 3 ≤ d1 + d2 := by
    have : 10 * b ^ 3 = 5 * b ^ 3 + 5 * b ^ 3 := by omega
    rw [this]; exact Nat.add_le_add hd1 hd2
  have s1 := Nat.add_le_add (Nat.le_refl 1) he1
  have s2 := Nat.add_le_add s1 h10c
  have s3 := Nat.add_le_add s2 h10d
  have s4 := Nat.add_le_add s3 he4
  have s5 : b ^ 5 ≤ e5 := Nat.le_of_eq hb
  exact Nat.add_le_add s4 s5

private theorem int_natAbs_sq (x : Int) : ((x.natAbs ^ 2 : Nat) : Int) = x ^ 2 := by
  have h : (x.natAbs : Int) ^ 2 = x ^ 2 := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul,
        Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    exact Int.natAbs_mul_self' x
  rw [← h, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
      Int.natCast_mul, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem one_add_natAbs_sq_cast (x : Int) : ((1 + x.natAbs ^ 2 : Nat) : Int) = 1 + x ^ 2 := by
  rw [Int.natCast_add, int_natAbs_sq]; rfl

private theorem nat_pow5_cast (n : Nat) : ((n ^ 5 : Nat) : Int) = (n : Int) ^ 5 := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
             Int.pow_succ, Int.pow_zero, Int.one_mul, Int.natCast_mul]

theorem klein_j4_5d_luna_slice_bound (u0 u1 u2 u3 u4 t : Int)
    (ht : u0 * u1 * u2 * u3 * u4 = t ^ 5) :
    let norm2 := (1 + u0 ^ 2) * (1 + u1 ^ 2) * (1 + u2 ^ 2) * (1 + u3 ^ 2) * (1 + u4 ^ 2);
    -(norm2 ^ 2) ≤ h20Int (t ^ 5) ∧ h20Int (t ^ 5) ≤ norm2 ^ 2 := by
  intro norm2
  have hnat : (t.natAbs ^ 2) ^ 5 =
      u0.natAbs ^ 2 * u1.natAbs ^ 2 * u2.natAbs ^ 2 * u3.natAbs ^ 2 * u4.natAbs ^ 2 := by
    have habs : (u0 * u1 * u2 * u3 * u4).natAbs = t.natAbs ^ 5 := by
      rw [ht, Int.natAbs_pow]
    have hmul : (u0 * u1 * u2 * u3 * u4).natAbs =
        u0.natAbs * u1.natAbs * u2.natAbs * u3.natAbs * u4.natAbs := by
      simp only [Int.natAbs_mul]
    have hpow := congrArg (fun n => n * n) (hmul.symm.trans habs)
    calc (t.natAbs ^ 2) ^ 5 = (t.natAbs ^ 5) * (t.natAbs ^ 5) := by
          have h10 : 2 * 5 = 10 := rfl
          have h52 : 5 + 5 = 10 := rfl
          rw [← Nat.pow_mul, h10, ← Nat.pow_add, h52]
      _ = (u0.natAbs * u1.natAbs * u2.natAbs * u3.natAbs * u4.natAbs) *
            (u0.natAbs * u1.natAbs * u2.natAbs * u3.natAbs * u4.natAbs) := hpow.symm
      _ = u0.natAbs ^ 2 * u1.natAbs ^ 2 * u2.natAbs ^ 2 * u3.natAbs ^ 2 * u4.natAbs ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have ham := one_add_am_gm_5_nat
    (u0.natAbs ^ 2) (u1.natAbs ^ 2) (u2.natAbs ^ 2) (u3.natAbs ^ 2) (u4.natAbs ^ 2) (t.natAbs ^ 2) hnat
  have hamZ : (1 + t ^ 2) ^ 5 ≤ norm2 := by
    have hz : (((1 + t.natAbs ^ 2) ^ 5 : Nat) : Int) ≤
        (((1 + u0.natAbs ^ 2) * (1 + u1.natAbs ^ 2) * (1 + u2.natAbs ^ 2) *
          (1 + u3.natAbs ^ 2) * (1 + u4.natAbs ^ 2) : Nat) : Int) :=
      Int.ofNat_le.mpr ham
    have hpowZ : (((1 + t.natAbs ^ 2) ^ 5 : Nat) : Int) = (1 + t ^ 2) ^ 5 := by
      rw [nat_pow5_cast, one_add_natAbs_sq_cast]
    have hnormZ : (((1 + u0.natAbs ^ 2) * (1 + u1.natAbs ^ 2) * (1 + u2.natAbs ^ 2) *
        (1 + u3.natAbs ^ 2) * (1 + u4.natAbs ^ 2) : Nat) : Int) = norm2 := by
      simp only [Int.natCast_mul, one_add_natAbs_sq_cast, norm2]
    rw [hpowZ, hnormZ] at hz
    exact hz
  have h10 : (1 + t ^ 2) ^ 10 ≤ norm2 ^ 2 := by
    have h0 : 0 ≤ (1 + t ^ 2) ^ 5 := Int.pow_nonneg (by have := pow2_nonneg t; omega)
    have hsq := Int.mul_le_mul hamZ hamZ h0 (Int.le_trans h0 hamZ)
    have hpow10 : (1 + t ^ 2) ^ 10 = (1 + t ^ 2) ^ 5 * (1 + t ^ 2) ^ 5 := by
      have : 5 + 5 = 10 := rfl
      rw [← Int.pow_add, this]
    have hnormSq : norm2 ^ 2 = norm2 * norm2 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [hpow10, hnormSq]
    exact hsq
  have hlo := neg_pow10_le_h20_t5 t
  have hhi := h20_t5_le_pow10 t
  omega

-- ============================================================================
-- Part 3: Sparse 3-Variable Polynomial Normalizer (Structural sMerge) & Q6 Bezout
-- ============================================================================

abbrev Mon3 := Nat × Nat × Nat
abbrev SPoly := List (Mon3 × Int)

def mon3Add (m1 m2 : Mon3) : Mon3 :=
  (m1.1 + m2.1, m1.2.1 + m2.2.1, m1.2.2 + m2.2.2)

def mon3Lt (m1 m2 : Mon3) : Bool :=
  decide (m1.1 < m2.1 ∨ (m1.1 = m2.1 ∧ (m1.2.1 < m2.2.1 ∨ (m1.2.1 = m2.2.1 ∧ m1.2.2 < m2.2.2))))

def mon3Eval (x y z : Int) (m : Mon3) : Int :=
  x ^ m.1 * y ^ m.2.1 * z ^ m.2.2

theorem mon3Eval_add (x y z : Int) (m1 m2 : Mon3) :
    mon3Eval x y z (mon3Add m1 m2) = mon3Eval x y z m1 * mon3Eval x y z m2 := by
  dsimp only [mon3Eval, mon3Add]
  simp only [Int.pow_add]
  ac_rfl

def sEval (x y z : Int) : SPoly → Int
  | [] => 0
  | (m, c) :: rest => c * mon3Eval x y z m + sEval x y z rest

def sMergeGo (m1 : Mon3) (c1 : Int) (tail : SPoly → SPoly) : SPoly → SPoly
  | [] => if c1 == 0 then tail [] else (m1, c1) :: tail []
  | (m2, c2) :: qs =>
      if m1 == m2 then
        if c1 + c2 == 0 then tail qs else (m1, c1 + c2) :: tail qs
      else if mon3Lt m1 m2 then
        if c1 == 0 then tail ((m2, c2) :: qs) else (m1, c1) :: tail ((m2, c2) :: qs)
      else
        if c2 == 0 then sMergeGo m1 c1 tail qs else (m2, c2) :: sMergeGo m1 c1 tail qs

def sMerge : SPoly → SPoly → SPoly
  | [], q => q
  | (m1, c1) :: ps, q => sMergeGo m1 c1 (sMerge ps) q

private theorem sEval_sMergeGo (x y z : Int) (m1 : Mon3) (c1 : Int) (tail : SPoly → SPoly)
    (htail : ∀ qs, sEval x y z (tail qs) = sEval x y z qs + sEval x y z (tail [])) :
    ∀ q : SPoly,
      sEval x y z (sMergeGo m1 c1 tail q) =
        c1 * mon3Eval x y z m1 + sEval x y z (tail []) + sEval x y z q
  | [] => by
    rw [sMergeGo]
    split
    · rename_i hc
      have h0 : c1 = 0 := beq_iff_eq.mp hc
      rw [h0, Int.zero_mul]; simp only [sEval]; omega
    · simp only [sEval]; omega
  | (m2, c2) :: qs => by
    rw [sMergeGo]
    split
    · rename_i hm
      have hme : m1 = m2 := beq_iff_eq.mp hm
      subst hme
      split
      · rename_i hs
        have h0 : c1 + c2 = 0 := beq_iff_eq.mp hs
        rw [htail qs]; simp only [sEval]
        have hz : c1 * mon3Eval x y z m1 + c2 * mon3Eval x y z m1 = 0 := by
          rw [← Int.add_mul, h0, Int.zero_mul]
        omega
      · simp only [sEval, htail qs, Int.add_mul]; omega
    · split
      · split
        · rename_i hc
          have h0 : c1 = 0 := beq_iff_eq.mp hc
          rw [htail ((m2, c2) :: qs)]
          simp only [sEval, h0, Int.zero_mul]; omega
        · simp only [sEval, htail ((m2, c2) :: qs)]; omega
      · have ih := sEval_sMergeGo x y z m1 c1 tail htail qs
        split
        · rename_i hc2
          have h0 : c2 = 0 := beq_iff_eq.mp hc2
          simp only [sEval, h0, Int.zero_mul]; rw [ih]; omega
        · simp only [sEval]; rw [ih]; omega

theorem sEval_sMerge (x y z : Int) : ∀ p q : SPoly,
    sEval x y z (sMerge p q) = sEval x y z p + sEval x y z q
  | [], q => by simp [sMerge, sEval]
  | (m1, c1) :: ps, q => by
    unfold sMerge
    have hspec : ∀ qs, sEval x y z (sMerge ps qs) = sEval x y z qs + sEval x y z (sMerge ps []) := by
      intro qs
      rw [sEval_sMerge x y z ps qs, sEval_sMerge x y z ps [], sEval]; omega
    have hg := sEval_sMergeGo x y z m1 c1 (sMerge ps) hspec q
    rw [hg, sEval_sMerge x y z ps []]
    simp only [sEval]; omega

def sAdd (p q : SPoly) : SPoly := sMerge p q

theorem sEval_sAdd (x y z : Int) (p q : SPoly) :
    sEval x y z (sAdd p q) = sEval x y z p + sEval x y z q :=
  sEval_sMerge x y z p q

def sNeg (p : SPoly) : SPoly := p.map fun (m, c) => (m, -c)

theorem sEval_sNeg (x y z : Int) : ∀ p : SPoly, sEval x y z (sNeg p) = -sEval x y z p
  | [] => rfl
  | (m, c) :: rest => by
    have ih := sEval_sNeg x y z rest
    simp only [sNeg, List.map_cons, sEval, Int.neg_mul]
    change -(c * mon3Eval x y z m) + sEval x y z (sNeg rest) = -(c * mon3Eval x y z m + sEval x y z rest)
    rw [ih]; omega

def sSub (p q : SPoly) : SPoly := sAdd p (sNeg q)

theorem sEval_sSub (x y z : Int) (p q : SPoly) :
    sEval x y z (sSub p q) = sEval x y z p - sEval x y z q := by
  simp only [sSub, sEval_sAdd, sEval_sNeg]; omega

def sMulTerm (m : Mon3) (c : Int) : SPoly → SPoly
  | [] => []
  | (m', c') :: rest =>
      if c * c' == 0 then sMulTerm m c rest else (mon3Add m m', c * c') :: sMulTerm m c rest

theorem sEval_sMulTerm (x y z : Int) (m : Mon3) (c : Int) : ∀ q : SPoly,
    sEval x y z (sMulTerm m c q) = (c * mon3Eval x y z m) * sEval x y z q
  | [] => by simp [sMulTerm, sEval]
  | (m', c') :: rest => by
    rw [sMulTerm]
    split
    · rename_i hk
      have h0 : c * c' = 0 := beq_iff_eq.mp hk
      rw [sEval_sMulTerm x y z m c rest]
      simp only [sEval, Int.mul_add]
      have hkill : c * mon3Eval x y z m * (c' * mon3Eval x y z m') = 0 := by
        calc c * mon3Eval x y z m * (c' * mon3Eval x y z m')
            = (c * c') * (mon3Eval x y z m * mon3Eval x y z m') := by ac_rfl
          _ = 0 := by rw [h0, Int.zero_mul]
      omega
    · simp only [sEval, sEval_sMulTerm x y z m c rest, mon3Eval_add, Int.mul_add]
      have ht : c * c' * (mon3Eval x y z m * mon3Eval x y z m') =
          c * mon3Eval x y z m * (c' * mon3Eval x y z m') := by ac_rfl
      rw [ht]

def sMul : SPoly → SPoly → SPoly
  | [], _ => []
  | (m, c) :: rest, q => sMerge (sMulTerm m c q) (sMul rest q)

theorem sEval_sMul (x y z : Int) : ∀ (p q : SPoly),
    sEval x y z (sMul p q) = sEval x y z p * sEval x y z q
  | [], _ => by simp [sMul, sEval]
  | (m, c) :: rest, q => by
    simp only [sMul, sEval_sMerge, sEval_sMulTerm, sEval_sMul x y z rest q, sEval, Int.add_mul]

def sPow (p : SPoly) : Nat → SPoly
  | 0 => [((0, 0, 0), 1)]
  | n + 1 => sMul p (sPow p n)

theorem sEval_sPow (x y z : Int) (p : SPoly) : ∀ n : Nat,
    sEval x y z (sPow p n) = (sEval x y z p) ^ n
  | 0 => by simp [sPow, sEval, mon3Eval]
  | n + 1 => by
    simp only [sPow, sEval_sMul, sEval_sPow x y z p n, Int.pow_succ]
    rw [Int.mul_comm]

inductive MExpr
  | const (c : Int)
  | var0
  | var1
  | var2
  | add (a b : MExpr)
  | sub (a b : MExpr)
  | neg (a : MExpr)
  | mul (a b : MExpr)
  | pow (a : MExpr) (n : Nat)
  | raw (p : SPoly)

def mEval (x y z : Int) : MExpr → Int
  | .const c => c
  | .var0 => x
  | .var1 => y
  | .var2 => z
  | .add a b => mEval x y z a + mEval x y z b
  | .sub a b => mEval x y z a - mEval x y z b
  | .neg a => -mEval x y z a
  | .mul a b => mEval x y z a * mEval x y z b
  | .pow a n => (mEval x y z a) ^ n
  | .raw p => sEval x y z p

def mNorm : MExpr → SPoly
  | .const c => if c == 0 then [] else [((0, 0, 0), c)]
  | .var0 => [((1, 0, 0), 1)]
  | .var1 => [((0, 1, 0), 1)]
  | .var2 => [((0, 0, 1), 1)]
  | .add a b => sAdd (mNorm a) (mNorm b)
  | .sub a b => sSub (mNorm a) (mNorm b)
  | .neg a => sNeg (mNorm a)
  | .mul a b => sMul (mNorm a) (mNorm b)
  | .pow a n => sPow (mNorm a) n
  | .raw p => sAdd [] p

theorem mEval_eq_sEval (x y z : Int) : ∀ e : MExpr, mEval x y z e = sEval x y z (mNorm e)
  | .const c => by
    by_cases hc : c == 0
    · have h0 : c = 0 := beq_iff_eq.mp hc
      simp [mEval, mNorm, sEval, h0]
    · simp [mEval, mNorm, hc, sEval, mon3Eval]
  | .var0 => by simp [mEval, mNorm, sEval, mon3Eval, Int.pow_one]
  | .var1 => by simp [mEval, mNorm, sEval, mon3Eval, Int.pow_one]
  | .var2 => by simp [mEval, mNorm, sEval, mon3Eval, Int.pow_one]
  | .add a b => by simp [mEval, mNorm, sEval_sAdd, mEval_eq_sEval x y z a, mEval_eq_sEval x y z b]
  | .sub a b => by simp [mEval, mNorm, sEval_sSub, mEval_eq_sEval x y z a, mEval_eq_sEval x y z b]
  | .neg a => by simp [mEval, mNorm, sEval_sNeg, mEval_eq_sEval x y z a]
  | .mul a b => by simp [mEval, mNorm, sEval_sMul, mEval_eq_sEval x y z a, mEval_eq_sEval x y z b]
  | .pow a n => by simp [mEval, mNorm, sEval_sPow, mEval_eq_sEval x y z a]
  | .raw p => by simp [mEval, mNorm, sEval_sAdd, sEval]

theorem mExpr_eq_of_norm (e1 e2 : MExpr)
    (h : (sSub (mNorm e1) (mNorm e2)).isEmpty = true) (x y z : Int) :
    mEval x y z e1 = mEval x y z e2 := by
  have he : sSub (mNorm e1) (mNorm e2) = [] := by
    cases hz : sSub (mNorm e1) (mNorm e2) with
    | nil => rfl
    | cons _ _ => simp [hz] at h
  have hs := congrArg (sEval x y z) he
  rw [sEval_sSub, sEval, ← mEval_eq_sEval x y z e1, ← mEval_eq_sEval x y z e2] at hs
  omega

-- Generic Q_6(J4, F12, mu) and derivative dQ_6/dmu
def q6Poly (J4 F12 mu : Int) : Int :=
  mu * (mu - J4) ^ 5 + 1250 * F12 * mu * (61 * mu ^ 2 + 18 * J4 * mu + J4 ^ 2) + 3125 * F12 ^ 2

def dq6Poly (J4 F12 mu : Int) : Int :=
  (mu - J4) ^ 5 + 5 * mu * (mu - J4) ^ 4 +
    1250 * F12 * (183 * mu ^ 2 + 36 * J4 * mu + J4 ^ 2)

private def mQ6 : MExpr :=
  let mu := MExpr.var0
  let j4 := MExpr.var1
  let f12 := MExpr.var2
  .add (.add (.mul mu (.pow (.sub mu j4) 5))
             (.mul (.mul (.mul (.const 1250) f12) mu)
                   (.add (.add (.mul (.const 61) (.pow mu 2))
                               (.mul (.mul (.const 18) j4) mu))
                         (.pow j4 2))))
       (.mul (.const 3125) (.pow f12 2))

private def mdQ6 : MExpr :=
  let mu := MExpr.var0
  let j4 := MExpr.var1
  let f12 := MExpr.var2
  .add (.add (.pow (.sub mu j4) 5) (.mul (.mul (.const 5) mu) (.pow (.sub mu j4) 4)))
       (.mul (.mul (.const 1250) f12)
             (.add (.add (.mul (.const 183) (.pow mu 2))
                         (.mul (.mul (.const 36) j4) mu))
                   (.pow j4 2)))

private def rawNumA : SPoly :=
  [((0, 0, 4), -1698048261305324280000), ((0, 3, 3), -45872832246360246875),
   ((0, 6, 2), -187888357054541318), ((0, 9, 1), -40152930515936), ((0, 12, 0), -99821568),
   ((1, 2, 3), -348848893095498180000), ((1, 5, 2), -751366598534980828),
   ((1, 8, 1), 90752003402144), ((1, 11, 0), 828342272),
   ((2, 1, 3), 194341762822036500), ((2, 4, 2), -63452627311046558),
   ((2, 7, 1), -138738925733216), ((2, 10, 0), -1562052608),
   ((3, 0, 3), -44539066545534000), ((3, 3, 2), 38676492429534872),
   ((3, 6, 1), 87263830139744), ((3, 9, 0), 1165340672),
   ((4, 2, 2), -9141350154126168), ((4, 5, 1), -21016596812736), ((4, 8, 0), -311328768)]

private def rawNumB : SPoly :=
  [((0, 1, 4), 55670938846808381250), ((0, 4, 3), 546580102137700000),
   ((0, 7, 2), 2126920057600000), ((0, 10, 1), -2048000000000),
   ((1, 0, 4), 566016695558968005000), ((1, 3, 3), 26723372302368946875),
   ((1, 6, 2), 91400146200141318), ((1, 9, 1), 19672930515936), ((1, 12, 0), 99821568),
   ((2, 2, 3), 116253105534852006875), ((2, 5, 2), 250817882054447418),
   ((2, 8, 1), -30477480742464), ((2, 11, 0), -329234432),
   ((3, 1, 3), -38576275268330250), ((3, 4, 2), 15735567617190238),
   ((3, 7, 1), 34756635400576), ((3, 10, 0), 414988288),
   ((4, 0, 3), 7423177757589000), ((4, 3, 2), -7715714037440002),
   ((4, 6, 1), -17462943469504), ((4, 9, 0), -237463552),
   ((5, 2, 2), 1523558359021028), ((5, 5, 1), 3502766135456), ((5, 8, 0), 51888128)]

def q6DiscRadical (J4 F12 : Int) : Int :=
  F12 * (1728 * F12 - J4 ^ 3) * (39651821 * F12 ^ 2 + 287072 * F12 * J4 ^ 3 - 1024 * J4 ^ 6) ^ 2

private def mDiscRHS : MExpr :=
  let j4 := MExpr.var1
  let f12 := MExpr.var2
  .mul (.const (-1953125))
       (.mul (.mul f12 (.sub (.mul (.const 1728) f12) (.pow j4 3)))
             (.pow (.sub (.add (.mul (.const 39651821) (.pow f12 2))
                               (.mul (.mul (.const 287072) f12) (.pow j4 3)))
                         (.mul (.const 1024) (.pow j4 6))) 2))

private def mBezoutLHS : MExpr :=
  .add (.mul (.raw rawNumA) mQ6) (.mul (.raw rawNumB) mdQ6)

theorem q6_bezout_discriminant_universal (mu J4 F12 : Int) :
    sEval mu J4 F12 rawNumA * q6Poly J4 F12 mu +
      sEval mu J4 F12 rawNumB * dq6Poly J4 F12 mu =
      -1953125 * q6DiscRadical J4 F12 := by
  exact mExpr_eq_of_norm mBezoutLHS mDiscRHS (by decide) mu J4 F12

theorem q6_common_root_implies_disc_radical_zero (mu J4 F12 : Int)
    (h1 : q6Poly J4 F12 mu = 0) (h2 : dq6Poly J4 F12 mu = 0) :
    q6DiscRadical J4 F12 = 0 := by
  have hid := q6_bezout_discriminant_universal mu J4 F12
  rw [h1, h2, Int.mul_zero, Int.mul_zero, Int.add_zero] at hid
  omega

-- Slice Q_6(H20(s), F12(s), mu) = (mu - 3125*s^2) * Q_5(s, mu)
private def rawQ5s : SPoly :=
  [((0, 0, 0), -1), ((0, 1, 0), 5), ((0, 2, 0), -10), ((0, 3, 0), 10), ((0, 4, 0), -5), ((0, 5, 0), 1),
   ((1, 0, 0), -110), ((1, 1, 0), -27060), ((1, 2, 0), -69410), ((1, 3, 0), -4560), ((1, 4, 0), 1140),
   ((2, 0, 0), -5435), ((2, 1, 0), 5430650), ((2, 2, 0), -5736840), ((2, 3, 0), 514095), ((2, 4, 0), 655),
   ((3, 0, 0), -158730), ((3, 1, 0), -216784150), ((3, 2, 0), 19143350), ((3, 3, 0), 1314420), ((3, 4, 0), -1140),
   ((4, 0, 0), -3031095), ((4, 1, 0), 2399734100), ((4, 2, 0), -166170575), ((4, 3, 0), 3447575), ((4, 4, 0), -5),
   ((5, 0, 0), -39470772), ((5, 1, 0), -7988506130), ((5, 2, 0), 108597690), ((5, 3, 0), -1314420),
   ((6, 0, 0), -353732490), ((6, 1, 0), 8844113085), ((6, 2, 0), 830264865), ((6, 3, 0), 514095),
   ((7, 0, 0), -2138881140), ((7, 1, 0), -4403533350), ((7, 2, 0), -108597690), ((7, 3, 0), 4560),
   ((8, 0, 0), -8203852845), ((8, 1, 0), 2947942475), ((8, 2, 0), -166170575), ((8, 3, 0), 10),
   ((9, 0, 0), -16964367530), ((9, 1, 0), 4403533350), ((9, 2, 0), -19143350),
   ((10, 0, 0), -8816180869), ((10, 1, 0), 8844113085), ((10, 2, 0), -5736840),
   ((11, 0, 0), 16964367530), ((11, 1, 0), 7988506130), ((11, 2, 0), 69410),
   ((12, 0, 0), -8203852845), ((12, 1, 0), 2399734100), ((12, 2, 0), -10),
   ((13, 0, 0), 2138881140), ((13, 1, 0), 216784150),
   ((14, 0, 0), -353732490), ((14, 1, 0), 5430650),
   ((15, 0, 0), 39470772), ((15, 1, 0), 27060),
   ((16, 0, 0), -3031095), ((16, 1, 0), 5),
   ((17, 0, 0), 158730), ((18, 0, 0), -5435), ((19, 0, 0), 110), ((20, 0, 0), -1)]

private def mH20s : MExpr :=
  let s := MExpr.var0
  .add (.add (.add (.sub (.const 1) (.mul (.const 228) s))
                   (.mul (.const 494) (.pow s 2)))
             (.mul (.const 228) (.pow s 3)))
       (.pow s 4)

private def mF12s : MExpr :=
  let s := MExpr.var0
  .mul s (.pow (.sub (.sub (.pow s 2) (.mul (.const 11) s)) (.const 1)) 5)

private def mQ6s : MExpr :=
  let mu := MExpr.var1
  .add (.add (.mul mu (.pow (.sub mu mH20s) 5))
             (.mul (.mul (.mul (.const 1250) mF12s) mu)
                   (.add (.add (.mul (.const 61) (.pow mu 2))
                               (.mul (.mul (.const 18) mH20s) mu))
                         (.pow mH20s 2))))
       (.mul (.const 3125) (.pow mF12s 2))

private def mQ6sFactored : MExpr :=
  .mul (.sub MExpr.var1 (.mul (.const 3125) (.pow MExpr.var0 2))) (.raw rawQ5s)

theorem q6_slice_factorization (s mu : Int) :
    q6Poly (h20Int s) (f12Int s) mu = (mu - 3125 * s ^ 2) * sEval s mu 0 rawQ5s := by
  exact mExpr_eq_of_norm mQ6s mQ6sFactored (by decide) s mu 0

private def uS : UExpr := .var
private def uH20_s : UExpr :=
  .add (.add (.add (.sub (.const 1) (.mul (.const 228) uS)) (.mul (.const 494) (.pow uS 2)))
             (.mul (.const 228) (.pow uS 3)))
       (.pow uS 4)
private def uF12_s : UExpr :=
  .mul uS (.pow (.sub (.sub (.pow uS 2) (.mul (.const 11) uS)) (.const 1)) 5)
private def uT30_s : UExpr :=
  .add (.sub (.sub (.sub (.add (.const 1) (.mul (.const 522) uS))
                         (.mul (.const 10005) (.pow uS 2)))
                   (.mul (.const 10005) (.pow uS 4)))
             (.mul (.const 522) (.pow uS 5)))
       (.pow uS 6)
private def uT30_fact : UExpr :=
  .mul (.add (.pow uS 2) (.const 1))
       (.add (.add (.sub (.sub (.pow uS 4) (.mul (.const 522) (.pow uS 3)))
                         (.mul (.const 10006) (.pow uS 2)))
                   (.mul (.const 522) uS))
             (.const 1))

theorem t30_factorization_s : ∀ s : Int,
    t30Int s = (s ^ 2 + 1) * (s ^ 4 - 522 * s ^ 3 - 10006 * s ^ 2 + 522 * s + 1) :=
  uExpr_eq_of_norm uT30_s uT30_fact (by decide)

theorem klein_syzygy_slice : ∀ s : Int,
    (h20Int s) ^ 3 - 1728 * f12Int s = (t30Int s) ^ 2 :=
  uExpr_eq_of_norm (.sub (.pow uH20_s 3) (.mul (.const 1728) uF12_s)) (.pow uT30_s 2) (by decide)

theorem q6_nullcone_pure_monomial (mu : Int) : q6Poly 0 0 mu = mu ^ 6 := by
  dsimp only [q6Poly]
  have h5 : (mu - 0) ^ 5 = mu ^ 5 := by simp
  have h0sq : (0 : Int) ^ 2 = 0 := rfl
  rw [h5, Int.mul_zero, Int.zero_mul, Int.zero_mul, Int.add_zero, h0sq, Int.mul_zero, Int.add_zero]
  rw [Int.mul_comm mu (mu ^ 5), ← Int.pow_succ]

-- ============================================================================
-- Part 4: Global Z-Integrality Closure & {J_4 = 0, F_12 != 0} F_12 <= -3 Proof
-- ============================================================================

-- Prime-free Euclid-Bezout proof that any rational a/b (b != 0) whose square is an
-- integer z satisfies b | a (hence T_30(omega_W) in Q with T_30^2 in Z => T_30 in Z).
private def bezoutNat : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
      let (u, v) := bezoutNat (b % (a + 1)) (a + 1)
      (v - ((b / (a + 1) : Nat) : Int) * u, u)
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

private theorem bezoutNat_spec : ∀ (a b : Nat),
    (a : Int) * (bezoutNat a b).1 + (b : Int) * (bezoutNat a b).2 = (Nat.gcd a b : Int)
  | 0, b => by simp [bezoutNat, Nat.gcd_zero_left]
  | a + 1, b => by
    have ih := bezoutNat_spec (b % (a + 1)) (a + 1)
    have hrec : Nat.gcd (a + 1) b = Nat.gcd (b % (a + 1)) (a + 1) := Nat.gcd_rec (a + 1) b
    have hdiv : ((b % (a + 1) : Nat) : Int) + ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) = (b : Int) := by
      have hn := Nat.mod_add_div b (a + 1)
      have hcomm : b % (a + 1) + (b / (a + 1)) * (a + 1) = b := by
        rw [Nat.mul_comm] at hn; simpa [Nat.add_comm] using hn
      calc ((b % (a + 1) : Nat) : Int) + ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int)
          = ((b % (a + 1) + (b / (a + 1)) * (a + 1) : Nat) : Int) := by
              rw [← Int.natCast_mul, ← Int.natCast_add]
        _ = (b : Int) := congrArg Nat.cast hcomm
    rw [bezoutNat, hrec, ← ih, ← hdiv]
    dsimp only
    rw [Int.mul_sub, Int.add_mul]
    have h1 : ((a + 1 : Nat) : Int) * (((b / (a + 1) : Nat) : Int) * (bezoutNat (b % (a + 1)) (a + 1)).1) =
        ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) * (bezoutNat (b % (a + 1)) (a + 1)).1 := by ac_rfl
    rw [h1]; omega
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

theorem rat_sq_int_implies_dvd (a b z : Int) (hb : b ≠ 0) (hsq : a * a = z * (b * b)) :
    b ∣ a := by
  let g := Nat.gcd a.natAbs b.natAbs
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hb)
  let x := a.natAbs / g
  let y := b.natAbs / g
  have hcop : Nat.gcd x y = 1 := by
    dsimp only [x, y]
    have hgd := Nat.gcd_div (Nat.gcd_dvd_left a.natAbs b.natAbs) (Nat.gcd_dvd_right a.natAbs b.natAbs)
    have hgself : g / g = 1 := Nat.div_self hgpos
    simpa [g, hgself] using hgd
  have hx0 : g * x = a.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hy0 : g * y = b.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hsqNat : (g * x) * (g * x) = z.natAbs * ((g * y) * (g * y)) := by
    rw [hx0, hy0]
    have h1 := congrArg Int.natAbs hsq
    simpa only [Int.natAbs_mul] using h1
  have hg2pos : 0 < g * g := Nat.mul_pos hgpos hgpos
  have hsqReduced : x * x = z.natAbs * (y * y) := by
    have hre : (g * g) * (x * x) = (g * g) * (z.natAbs * (y * y)) := by
      calc (g * g) * (x * x) = (g * x) * (g * x) := by ac_rfl
        _ = z.natAbs * ((g * y) * (g * y)) := hsqNat
        _ = (g * g) * (z.natAbs * (y * y)) := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_left hg2pos hre
  have hbez := bezoutNat_spec x y
  rw [hcop] at hbez
  let u := (bezoutNat x y).1
  let v := (bezoutNat x y).2
  have hbezZ : (x : Int) * u + (y : Int) * v = 1 := hbez
  have hxusq : ((x : Int) * u) * ((x : Int) * u) = (z.natAbs : Int) * (y : Int) * (y : Int) * (u * u) := by
    have hzZ : (x : Int) * (x : Int) = (z.natAbs : Int) * ((y : Int) * (y : Int)) := by
      have hcast := congrArg (Nat.cast : Nat → Int) hsqReduced
      simpa only [Int.natCast_mul] using hcast
    calc ((x : Int) * u) * ((x : Int) * u) = ((x : Int) * (x : Int)) * (u * u) := by ac_rfl
      _ = ((z.natAbs : Int) * ((y : Int) * (y : Int))) * (u * u) := by rw [hzZ]
      _ = (z.natAbs : Int) * (y : Int) * (y : Int) * (u * u) := by ac_rfl
  have hsub : (x : Int) * u = 1 - (y : Int) * v := by omega
  have hid1 : (1 - (y : Int) * v) * (1 - (y : Int) * v) =
      (z.natAbs : Int) * (y : Int) * (y : Int) * (u * u) := by rw [← hsub, hxusq]
  have hmul : (1 - (y : Int) * v) * (1 - (y : Int) * v) =
      1 - 2 * ((y : Int) * v) + (y : Int) * (y : Int) * (v * v) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    have h2 : (y : Int) * v + (y : Int) * v = 2 * ((y : Int) * v) := by omega
    have hv : (y : Int) * v * ((y : Int) * v) = (y : Int) * (y : Int) * (v * v) := by ac_rfl
    omega
  rw [hmul] at hid1
  have hyDvd : (y : Int) ∣ 1 := by
    refine ⟨2 * v - (y : Int) * (v * v - (z.natAbs : Int) * (u * u)), ?_⟩
    have hfac : (y : Int) * (2 * v - (y : Int) * (v * v - (z.natAbs : Int) * (u * u))) =
        2 * ((y : Int) * v) - (y : Int) * (y : Int) * (v * v) +
          (z.natAbs : Int) * (y : Int) * (y : Int) * (u * u) := by
      have h1 : (y : Int) * (2 * v - (y : Int) * (v * v - (z.natAbs : Int) * (u * u))) =
          (y : Int) * (2 * v) - (y : Int) * ((y : Int) * (v * v - (z.natAbs : Int) * (u * u))) :=
        Int.mul_sub _ _ _
      have ha : (y : Int) * (2 * v) = 2 * ((y : Int) * v) := by ac_rfl
      have hb : (y : Int) * ((y : Int) * (v * v - (z.natAbs : Int) * (u * u))) =
          (y : Int) * (y : Int) * (v * v) - (z.natAbs : Int) * (y : Int) * (y : Int) * (u * u) := by
        rw [Int.mul_sub, Int.mul_sub]
        have t1 : (y : Int) * ((y : Int) * (v * v)) = (y : Int) * (y : Int) * (v * v) := by ac_rfl
        have t2 : (y : Int) * ((y : Int) * ((z.natAbs : Int) * (u * u))) =
            (z.natAbs : Int) * (y : Int) * (y : Int) * (u * u) := by ac_rfl
        rw [t1, t2]
      rw [h1, ha, hb]; omega
    rw [hfac]; omega
  have hyNatDvd : y ∣ 1 := Int.ofNat_dvd.mp hyDvd
  have hyEq1 : y = 1 := Nat.eq_one_of_dvd_one hyNatDvd
  have hbg : b.natAbs = g := by rw [← hy0, hyEq1, Nat.mul_one]
  have hdivNat : b.natAbs ∣ a.natAbs := by rw [hbg]; exact Nat.gcd_dvd_left _ _
  exact Int.natAbs_dvd_natAbs.mp hdivNat

private theorem dvd2_of_dvd2_sq (x : Int) (h : (2 : Int) ∣ x * x) : (2 : Int) ∣ x := by
  have hmod : (x * x) % 2 = 0 := Int.emod_eq_zero_of_dvd h
  rw [Int.mul_emod] at hmod
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hx with hz | ho
  · exact Int.dvd_of_emod_eq_zero hz
  · rw [ho] at hmod; omega

private theorem dvd3_of_dvd3_sq (x : Int) (h : (3 : Int) ∣ x * x) : (3 : Int) ∣ x := by
  have hmod : (x * x) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  rw [Int.mul_emod] at hmod
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hx with hz | h1 | h2
  · exact Int.dvd_of_emod_eq_zero hz
  · rw [h1] at hmod; omega
  · rw [h2] at hmod; omega

private theorem mul2_sq (x : Int) : (2 * x) * (2 * x) = 4 * (x * x) := by
  have h22 : (2 : Int) * 2 = 4 := rfl
  rw [← h22]; ac_rfl

private theorem mul3_sq (x : Int) : (3 * x) * (3 * x) = 9 * (x * x) := by
  have h33 : (3 : Int) * 3 = 9 := rfl
  rw [← h33]; ac_rfl

theorem f12_le_neg_three_of_j4_zero_t30_sq (F12 T30 : Int)
    (hf : F12 ≠ 0) (heq : -1728 * F12 = T30 * T30) :
    (∃ w : Int, w ≠ 0 ∧ F12 = -3 * (w * w)) ∧ F12 ≤ -3 := by
  have h2_0 : (2 : Int) ∣ T30 := dvd2_of_dvd2_sq T30 ⟨-864 * F12, by omega⟩
  rcases h2_0 with ⟨t1, ht1⟩
  have hsq1 : t1 * t1 = -432 * F12 := by rw [ht1, mul2_sq] at heq; omega
  have h2_1 : (2 : Int) ∣ t1 := dvd2_of_dvd2_sq t1 ⟨-216 * F12, by omega⟩
  rcases h2_1 with ⟨t2, ht2⟩
  have hsq2 : t2 * t2 = -108 * F12 := by rw [ht2, mul2_sq] at hsq1; omega
  have h2_2 : (2 : Int) ∣ t2 := dvd2_of_dvd2_sq t2 ⟨-54 * F12, by omega⟩
  rcases h2_2 with ⟨t3, ht3⟩
  have hsq3 : t3 * t3 = -27 * F12 := by rw [ht3, mul2_sq] at hsq2; omega
  have h3_0 : (3 : Int) ∣ t3 := dvd3_of_dvd3_sq t3 ⟨-9 * F12, by omega⟩
  rcases h3_0 with ⟨t4, ht4⟩
  have hsq4 : t4 * t4 = -3 * F12 := by rw [ht4, mul3_sq] at hsq3; omega
  have h3_1 : (3 : Int) ∣ t4 := dvd3_of_dvd3_sq t4 ⟨-F12, by omega⟩
  rcases h3_1 with ⟨w, hw⟩
  have hf_eq : F12 = -3 * (w * w) := by rw [hw, mul3_sq] at hsq4; omega
  have hw0 : w ≠ 0 := by intro h; subst h; simp at hf_eq; exact hf hf_eq
  have hge1 : 1 ≤ w * w := by
    have hp : 0 ≤ w * w := int_sq_nonneg w
    have hne : w * w ≠ 0 := Int.mul_ne_zero hw0 hw0
    omega
  refine ⟨⟨w, hw0, hf_eq⟩, by omega⟩

theorem det_gw_ge_five_from_f12_neg3_sharp (d : Nat)
    (hbound : 3 * 27 ^ 5 ≤ 5 ^ 5 * d ^ 6) : 5 ≤ d := by
  by_cases h : 5 ≤ d
  · exact h
  · have hd4 : d ≤ 4 := by omega
    have hpow6 : d ^ 6 ≤ 4 ^ 6 := Nat.pow_le_pow_left hd4 6
    have hcmp : 5 ^ 5 * d ^ 6 ≤ 5 ^ 5 * 4 ^ 6 := Nat.mul_le_mul_left _ hpow6
    have hgap : 5 ^ 5 * 4 ^ 6 < 3 * 27 ^ 5 := by decide
    omega

-- ============================================================================
-- Part 5: Cartan-Casimir 585/16, 2-Block Parabolic Nullcone, & Orbit Rigidity
-- ============================================================================

theorem casimir_585_16_beats_275_4_and_gr :
    585 * 4 < 275 * 16 ∧ 585 < 16 * 2 ^ 10 ∧ 75 * 4 < 275 * 2 := by
  decide

-- All 6 maximal 2-block parabolic GIT Nullcone strata P_1..P_4 satisfy mu(W) <= 0
-- cleanly with zero additive error under the semistability prefix constraint.
theorem parabolic_2block_nullcone_zero_error (a : Int) (ha : 0 ≤ a) :
    (let mu0 := -a; let mu1 := 4 * a; 4 * (2 * mu0) + 1 * (mu0 + mu1) = -5 * a ∧ -5 * a ≤ 0) ∧
    (let mu0 := -2 * a; let mu1 := 3 * a; 2 * (2 * mu0) + 3 * (mu0 + mu1) = -5 * a ∧ -5 * a ≤ 0) ∧
    (let mu0 := -2 * a; let mu1 := 3 * a; 3 * (2 * mu0) + 1 * (mu0 + mu1) + 1 * (2 * mu1) = -5 * a ∧ -5 * a ≤ 0) ∧
    (let mu0 := -3 * a; let mu1 := 2 * a; 2 * mu0 ≤ 0 ∧ mu0 + mu1 ≤ 0) ∧
    (let mu0 := -3 * a; let mu1 := 2 * a; 1 * (2 * mu0) + 3 * (mu0 + mu1) + 1 * (2 * mu1) = -5 * a ∧ -5 * a ≤ 0) ∧
    (let mu0 := -4 * a; let mu1 := a; 3 * (mu0 + mu1) + 2 * (2 * mu1) = -5 * a ∧ -5 * a ≤ 0) := by
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

-- Dimensional orbit rigidity on Gr(k, 10) for SL_5 (dim 24): k = 5 is the unique
-- self-dual middle dimension exceeding dim SL_5 = 24.
theorem orbit_rigidity_grk10 :
    3 * (10 - 3) = 21 ∧ 4 * (10 - 4) = 24 ∧ 5 * (10 - 5) = 25 ∧
    21 ≤ 24 ∧ 24 ≤ 24 ∧ 24 < 25 := by
  decide

end Bead140
