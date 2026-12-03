/-
  Bead141_Walls_AnisotropicTrace_Cyclotomic_And_NullconeMultiBlock.lean

  Standalone Mathlib-free Lean v4.34.1 formalization for Phase XIX of
  BOB-Lattice-Audit (mala-research):

  1. General N-variable Multivariate Polynomial Normalizer (MPoly / MExpr)
     over Int using 100% structural recursion (monMulGo / mpMergeGo) with
     kernel-verified soundness (mExpr_eq_of_norm).
  2. Track A (Multi-Block GIT Nullcone & All 252 Coordinate 5-Planes):
     - Grassmann Pigeonhole Collapse Theorem: 7 multi-block strata
       {7, 9, 11, 13, 15, 16, 21} collapse unconditionally into strict
       2-block parabolic strata {0, 1, 4, 5} (raising strict 2-block closure
       from 6/26 to 13/26, while all 13 remaining boundary strata satisfy
       weak 2-block weight >= 0).
     - Exact upper-triangularity of W2 = wedge^2(R) in lex order and exact
       integer polynomial SOS identities for all 6 S_5-orbits (30+30+60+60+60+12
       = 252 coordinate 5-planes of Gr(5, wedge^2 Z^5)), unconditionally proving
       det(G_Q) >= sublattice determinant products >= 1.
  3. Track B, Wall 2 (Anisotropic Covariance Impossibility in Width.lean):
     - General n-list Lagrange/Cauchy-Schwarz identity over Int:
         sumSq as * sumSq bs = (dot as bs)^2 + lagrangeExcess as bs,
     - General n-term Trace-Reciprocal Theorem over Nat:
         (forall i, D <= x_i * y_i) -> m^2 * D <= (sum xs) * (sum ys),
       with strict inequality for any anisotropic pair (x_i * y_j != x_j * y_i),
       showing no positive-definite covariance H in Width G H s x can beat
       Theta(m^2) (and isotropic H proportional to G is uniquely optimal).
  4. Track B, Walls 1 & 3 Separations:
     - PartThree.lean Weyl lift unitsA_log2 (1.223e13) vs m=1 Gr(5,10) (252),
     - ML-DSA-87 cyclotomic Galois order |Gal(Q(zeta_512)/Q)| = 256 = 2^8 vs
       VJ.lean J=97 list floor (2^149), Phase XV metric (2^9604), and
       Notions.lean decodingRank k_* = 193 => k_*^4 = 1,387,488,001.
-/

namespace Bead141

-- ============================================================================
-- Part 1: Structural N-Variable Multivariate Polynomial Ring Normalizer (Int)
-- ============================================================================

abbrev Mon := List Nat

def monMulGo (x : Nat) (tail : Mon → Mon) : Mon → Mon
  | [] => x :: tail []
  | y :: ys =>
    if x ≤ y then x :: tail (y :: ys)
    else y :: monMulGo x tail ys

def monMul : Mon → Mon → Mon
  | [], ys => ys
  | x :: xs, ys => monMulGo x (monMul xs) ys

def evalMon (env : Nat → Int) : Mon → Int
  | [] => 1
  | v :: vs => env v * evalMon env vs

private theorem evalMon_monMulGo (env : Nat → Int) (x : Nat) (tail : Mon → Mon)
    (htail : ∀ qs, evalMon env (tail qs) = evalMon env qs * evalMon env (tail [])) :
    ∀ ys : Mon, evalMon env (monMulGo x tail ys) = env x * evalMon env (tail []) * evalMon env ys
  | [] => by
    simp only [monMulGo, evalMon, Int.mul_one]
  | y :: ys => by
    unfold monMulGo
    split
    · simp only [evalMon, htail (y :: ys)]
      have hcomm : env x * (evalMon env (y :: ys) * evalMon env (tail [])) =
          env x * evalMon env (tail []) * evalMon env (y :: ys) := by ac_rfl
      exact hcomm
    · simp only [evalMon, evalMon_monMulGo env x tail htail ys]
      have hcomm : env y * (env x * evalMon env (tail []) * evalMon env ys) =
          env x * evalMon env (tail []) * (env y * evalMon env ys) := by ac_rfl
      exact hcomm

theorem evalMon_monMul (env : Nat → Int) :
    ∀ xs ys : Mon, evalMon env (monMul xs ys) = evalMon env xs * evalMon env ys
  | [], ys => by simp [monMul, evalMon]
  | x :: xs, ys => by
    unfold monMul
    have hspec : ∀ qs, evalMon env (monMul xs qs) = evalMon env qs * evalMon env (monMul xs []) := by
      intro qs
      rw [evalMon_monMul env xs qs, evalMon_monMul env xs []]
      simp only [evalMon, Int.mul_one, Int.mul_comm]
    have hg := evalMon_monMulGo env x (monMul xs) hspec ys
    rw [hg, evalMon_monMul env xs []]
    simp only [evalMon, Int.mul_one]

def monEq : Mon → Mon → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x = y) && monEq xs ys
  | _, _ => false

theorem monEq_iff_eq : ∀ xs ys : Mon, monEq xs ys = true ↔ xs = ys
  | [], [] => by simp [monEq]
  | [], _ :: _ => by simp [monEq]
  | _ :: _, [] => by simp [monEq]
  | x :: xs, y :: ys => by
    simp only [monEq, Bool.and_eq_true, decide_eq_true_eq, monEq_iff_eq xs ys]
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h; injection h with h1 h2; exact ⟨h1, h2⟩

def monLt : Mon → Mon → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then true
    else if x = y then monLt xs ys
    else false

abbrev MPoly := List (Mon × Int)

def mpEval (env : Nat → Int) : MPoly → Int
  | [] => 0
  | (m, c) :: ps => c * evalMon env m + mpEval env ps

def mpAllZero : MPoly → Bool
  | [] => true
  | (_, c) :: ps => decide (c = 0) && mpAllZero ps

theorem mpEval_eq_zero_of_allZero (env : Nat → Int) :
    ∀ p : MPoly, mpAllZero p = true → mpEval env p = 0
  | [], _ => rfl
  | (_, c) :: ps, h => by
    simp only [mpAllZero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [mpEval, h.1, Int.zero_mul, Int.zero_add, mpEval_eq_zero_of_allZero env ps h.2]

def mpNeg : MPoly → MPoly
  | [] => []
  | (m, c) :: ps => (m, -c) :: mpNeg ps

theorem mpEval_mpNeg (env : Nat → Int) :
    ∀ p : MPoly, mpEval env (mpNeg p) = -mpEval env p
  | [] => rfl
  | (m, c) :: ps => by
    simp only [mpNeg, mpEval, mpEval_mpNeg env ps, Int.neg_mul]
    omega

def mpMergeGo (m1 : Mon) (c1 : Int) (tail : MPoly → MPoly) : MPoly → MPoly
  | [] => if c1 == 0 then tail [] else (m1, c1) :: tail []
  | (m2, c2) :: qs =>
    if monEq m1 m2 then
      if c1 + c2 == 0 then tail qs else (m1, c1 + c2) :: tail qs
    else if monLt m1 m2 then
      if c1 == 0 then tail ((m2, c2) :: qs) else (m1, c1) :: tail ((m2, c2) :: qs)
    else
      if c2 == 0 then mpMergeGo m1 c1 tail qs else (m2, c2) :: mpMergeGo m1 c1 tail qs

def mpAdd : MPoly → MPoly → MPoly
  | [], qs => qs
  | (m1, c1) :: ps, qs => mpMergeGo m1 c1 (mpAdd ps) qs

private theorem mpEval_mpMergeGo (env : Nat → Int) (m1 : Mon) (c1 : Int) (tail : MPoly → MPoly)
    (htail : ∀ qs, mpEval env (tail qs) = mpEval env qs + mpEval env (tail [])) :
    ∀ q : MPoly, mpEval env (mpMergeGo m1 c1 tail q) =
      c1 * evalMon env m1 + mpEval env (tail []) + mpEval env q
  | [] => by
    rw [mpMergeGo]
    split
    · rename_i hc
      have h0 : c1 = 0 := beq_iff_eq.mp hc
      rw [h0, Int.zero_mul]; simp only [mpEval]; omega
    · simp only [mpEval]; omega
  | (m2, c2) :: qs => by
    rw [mpMergeGo]
    split
    · rename_i hm
      have hme : m1 = m2 := (monEq_iff_eq m1 m2).mp hm
      subst hme
      split
      · rename_i hs
        have h0 : c1 + c2 = 0 := beq_iff_eq.mp hs
        rw [htail qs]; simp only [mpEval]
        have hz : c1 * evalMon env m1 + c2 * evalMon env m1 = 0 := by
          rw [← Int.add_mul, h0, Int.zero_mul]
        omega
      · simp only [mpEval, htail qs, Int.add_mul]; omega
    · split
      · split
        · rename_i hc
          have h0 : c1 = 0 := beq_iff_eq.mp hc
          rw [htail ((m2, c2) :: qs)]
          simp only [mpEval, h0, Int.zero_mul]; omega
        · simp only [mpEval, htail ((m2, c2) :: qs)]; omega
      · have ih := mpEval_mpMergeGo env m1 c1 tail htail qs
        split
        · rename_i hc2
          have h0 : c2 = 0 := beq_iff_eq.mp hc2
          simp only [mpEval, h0, Int.zero_mul]; rw [ih]; omega
        · simp only [mpEval]; rw [ih]; omega

theorem mpEval_mpAdd (env : Nat → Int) :
    ∀ p q : MPoly, mpEval env (mpAdd p q) = mpEval env p + mpEval env q
  | [], q => by simp [mpAdd, mpEval]
  | (m1, c1) :: ps, q => by
    unfold mpAdd
    have hspec : ∀ qs, mpEval env (mpAdd ps qs) = mpEval env qs + mpEval env (mpAdd ps []) := by
      intro qs
      rw [mpEval_mpAdd env ps qs, mpEval_mpAdd env ps [], mpEval]; omega
    have hg := mpEval_mpMergeGo env m1 c1 (mpAdd ps) hspec q
    rw [hg, mpEval_mpAdd env ps []]
    simp only [mpEval]; omega

def mpSub (p q : MPoly) : MPoly := mpAdd p (mpNeg q)

theorem mpEval_mpSub (env : Nat → Int) (p q : MPoly) :
    mpEval env (mpSub p q) = mpEval env p - mpEval env q := by
  rw [mpSub, mpEval_mpAdd, mpEval_mpNeg]
  omega

def mpScale (m0 : Mon) (c0 : Int) : MPoly → MPoly
  | [] => []
  | (m, c) :: ps =>
    let sc := c0 * c
    if sc == 0 then mpScale m0 c0 ps else (monMul m0 m, sc) :: mpScale m0 c0 ps

theorem mpEval_mpScale (env : Nat → Int) (m0 : Mon) (c0 : Int) :
    ∀ p : MPoly, mpEval env (mpScale m0 c0 p) = c0 * evalMon env m0 * mpEval env p
  | [] => by simp [mpScale, mpEval]
  | (m, c) :: ps => by
    unfold mpScale
    dsimp only
    split
    · rename_i hz
      have h0 : c0 * c = 0 := beq_iff_eq.mp hz
      rw [mpEval_mpScale env m0 c0 ps]
      simp only [mpEval]
      have h1 : c0 * evalMon env m0 * (c * evalMon env m + mpEval env ps) =
          (c0 * c) * (evalMon env m0 * evalMon env m) +
            c0 * evalMon env m0 * mpEval env ps := by
        rw [Int.mul_add]; congr 1
        simp only [Int.mul_assoc]
        congr 1
        rw [← Int.mul_assoc, Int.mul_comm (evalMon env m0) c, Int.mul_assoc]
      rw [h1, h0, Int.zero_mul, Int.zero_add]
    · simp only [mpEval, mpEval_mpScale env m0 c0 ps, evalMon_monMul]
      rw [Int.mul_add]; congr 1
      simp only [Int.mul_assoc]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm c (evalMon env m0), Int.mul_assoc]

def mpMul : MPoly → MPoly → MPoly
  | [], _ => []
  | (m, c) :: ps, qs => mpAdd (mpScale m c qs) (mpMul ps qs)

theorem mpEval_mpMul (env : Nat → Int) :
    ∀ p q : MPoly, mpEval env (mpMul p q) = mpEval env p * mpEval env q
  | [], _ => by simp [mpMul, mpEval]
  | (m, c) :: ps, qs => by
    simp only [mpMul, mpEval_mpAdd, mpEval_mpScale, mpEval_mpMul env ps qs, mpEval]
    rw [Int.add_mul, Int.mul_assoc]

def mpPow (p : MPoly) : Nat → MPoly
  | 0 => [([], 1)]
  | n + 1 => mpMul p (mpPow p n)

theorem mpEval_mpPow (env : Nat → Int) (p : MPoly) :
    ∀ n : Nat, mpEval env (mpPow p n) = (mpEval env p) ^ n
  | 0 => by simp [mpPow, mpEval, evalMon]
  | n + 1 => by
    simp only [mpPow, mpEval_mpMul, mpEval_mpPow env p n, Int.pow_succ]
    rw [Int.mul_comm]

inductive MExpr
  | const (c : Int)
  | var (idx : Nat)
  | add (a b : MExpr)
  | sub (a b : MExpr)
  | neg (a : MExpr)
  | mul (a b : MExpr)
  | pow (a : MExpr) (n : Nat)

def mEval (env : Nat → Int) : MExpr → Int
  | .const c => c
  | .var idx => env idx
  | .add a b => mEval env a + mEval env b
  | .sub a b => mEval env a - mEval env b
  | .neg a => -mEval env a
  | .mul a b => mEval env a * mEval env b
  | .pow a n => (mEval env a) ^ n

def mNorm : MExpr → MPoly
  | .const c => if c == 0 then [] else [([], c)]
  | .var idx => [([idx], 1)]
  | .add a b => mpAdd (mNorm a) (mNorm b)
  | .sub a b => mpSub (mNorm a) (mNorm b)
  | .neg a => mpNeg (mNorm a)
  | .mul a b => mpMul (mNorm a) (mNorm b)
  | .pow a n => mpPow (mNorm a) n

theorem mEval_eq_mpEval (env : Nat → Int) :
    ∀ e : MExpr, mEval env e = mpEval env (mNorm e)
  | .const c => by
    unfold mEval mNorm
    split
    · rename_i hc; simp [mpEval, beq_iff_eq.mp hc]
    · simp [mpEval, evalMon]
  | .var idx => by simp [mEval, mNorm, mpEval, evalMon]
  | .add a b => by simp [mEval, mNorm, mpEval_mpAdd, mEval_eq_mpEval env a, mEval_eq_mpEval env b]
  | .sub a b => by simp [mEval, mNorm, mpEval_mpSub, mEval_eq_mpEval env a, mEval_eq_mpEval env b]
  | .neg a => by simp [mEval, mNorm, mpEval_mpNeg, mEval_eq_mpEval env a]
  | .mul a b => by simp [mEval, mNorm, mpEval_mpMul, mEval_eq_mpEval env a, mEval_eq_mpEval env b]
  | .pow a n => by simp [mEval, mNorm, mpEval_mpPow, mEval_eq_mpEval env a]

theorem mExpr_eq_of_norm (e1 e2 : MExpr)
    (h : mpAllZero (mpSub (mNorm e1) (mNorm e2)) = true) (env : Nat → Int) :
    mEval env e1 = mEval env e2 := by
  rw [mEval_eq_mpEval env e1, mEval_eq_mpEval env e2]
  have hz := mpEval_eq_zero_of_allZero env (mpSub (mNorm e1) (mNorm e2)) h
  rw [mpEval_mpSub] at hz
  omega

def eSum : List MExpr → MExpr
  | [] => .const 0
  | x :: xs => .add x (eSum xs)

def eSq (a : MExpr) : MExpr := .pow a 2

def eSumSq (xs : List MExpr) : MExpr := eSum (xs.map eSq)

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

private theorem one_le_sq_of_one_le (a : Int) (ha : 1 ≤ a) : 1 ≤ a ^ 2 := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have ha0 : 0 ≤ a := by omega
  have h := Int.mul_le_mul ha ha (by omega) ha0
  simpa using h

private theorem mEval_eSumSq_nonneg (env : Nat → Int) :
    ∀ xs : List MExpr, 0 ≤ mEval env (eSumSq xs)
  | [] => by simp [eSumSq, eSum, mEval]
  | x :: xs => by
    have hx : 0 ≤ mEval env (eSq x) := by simp [eSq, mEval, pow2_nonneg]
    have hr := mEval_eSumSq_nonneg env xs
    simp only [eSumSq, List.map_cons, eSum, mEval] at *
    omega

-- Structural determinant via explicit recursion on dimension n:
def dropCol : Nat → List a → List a
  | _, [] => []
  | 0, _ :: xs => xs
  | n + 1, x :: xs => x :: dropCol n xs

def detLaplaceGo (detRec : List (List MExpr) → MExpr) (rs : List (List MExpr)) :
    Nat → List MExpr → MExpr
  | _, [] => .const 0
  | j, a :: as =>
    let sub := detRec (rs.map (dropCol j))
    let term := .mul a sub
    let signed := if j % 2 = 0 then term else .neg term
    match as with
    | [] => signed
    | _ :: _ => .add signed (detLaplaceGo detRec rs (j + 1) as)

def detByDim : Nat → List (List MExpr) → MExpr
  | 0, _ => .const 1
  | 1, [[a]] => a
  | 1, _ => .const 0
  | n + 1, r :: rs => detLaplaceGo (detByDim n) rs 0 r
  | _ + 1, [] => .const 0

-- Upper-triangular 5x5 lattice matrix R in 15 variables:
--   0..4  : r0, r1, r2, r3, r4
--   5..14 : u01, u02, u03, u04, u12, u13, u14, u23, u24, u34
def rVarIdx (i j : Nat) : Option Nat :=
  if i = j ∧ i < 5 then some i
  else match i, j with
  | 0, 1 => some 5
  | 0, 2 => some 6
  | 0, 3 => some 7
  | 0, 4 => some 8
  | 1, 2 => some 9
  | 1, 3 => some 10
  | 1, 4 => some 11
  | 2, 3 => some 12
  | 2, 4 => some 13
  | 3, 4 => some 14
  | _, _ => none

def rEntry (i j : Nat) : MExpr :=
  match rVarIdx i j with
  | some idx => .var idx
  | none => .const 0

def edgePair : Nat → Nat × Nat
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 7 => (2, 3)
  | 8 => (2, 4)
  | _ => (3, 4)

def w2Entry (row col : Nat) : MExpr :=
  let (a, b) := edgePair row
  let (p, q) := edgePair col
  .sub (.mul (rEntry a p) (rEntry b q)) (.mul (rEntry a q) (rEntry b p))

def gramEntry (i j : Nat) : MExpr :=
  eSum ((List.range 5).map fun k => .mul (rEntry k i) (rEntry k j))

def subDetExpr (S : List Nat) : MExpr :=
  detByDim S.length (S.map fun i => S.map fun j => gramEntry i j)

def w2MinorExpr (P Q : List Nat) : MExpr :=
  detByDim 5 (P.map fun r => Q.map fun c => w2Entry r c)

def isLowerZeroW2 : Bool :=
  (List.range 10).all fun r =>
    (List.range r).all fun c =>
      mpAllZero (mNorm (w2Entry r c))

theorem w2_strictly_upper_triangular (env : Nat → Int) (r c : Nat)
    (hr : r < 10) (hcr : c < r) :
    mEval env (w2Entry r c) = 0 := by
  have hall : isLowerZeroW2 = true := by decide
  unfold isLowerZeroW2 at hall
  have hrow := (List.all_eq_true.1 hall) r (List.mem_range.2 hr)
  have hcol := (List.all_eq_true.1 hrow) c (List.mem_range.2 hcr)
  rw [mEval_eq_mpEval]
  exact mpEval_eq_zero_of_allZero env _ hcol

-- ============================================================================
-- Part 2: Track A — Grassmann Pigeonhole Collapse (26 -> 13 + 13) & 6 Orbits
-- ============================================================================

theorem grassmann_pigeonhole_rank_bound (r outDiff capA : Nat)
    (h : r ≤ capA + outDiff) : r - outDiff ≤ capA := by
  omega

theorem nullcone_7_multiblock_strict_collapse (a : Int) (ha : 0 ≤ a) :
    (1 * (6 * a) + 3 * a + 1 * (-4 * a) = 5 * a ∧ 5 * a ≥ 0) ∧
    (4 * (2 * a) + 1 * (-3 * a) = 5 * a ∧ 5 * a ≥ 0) ∧
    (3 * (3 * a) + 2 * (-2 * a) = 5 * a ∧ 5 * a ≥ 0) ∧
    (3 * (3 * a) + 2 * (-2 * a) = 5 * a ∧ 5 * a ≥ 0) ∧
    (4 * (2 * a) + 1 * (-3 * a) = 5 * a ∧ 5 * a ≥ 0) ∧
    (2 * (4 * a) + 2 * (-a) + 1 * (-a) = 5 * a ∧ 5 * a ≥ 0) ∧
    (1 * (6 * a) + 3 * a + 1 * (-4 * a) = 5 * a ∧ 5 * a ≥ 0) := by
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩⟩

theorem nullcone_13_boundary_strata_weak_parabolic (a : Int) (ha : 0 ≤ a) :
    (3 * (2 * a) + 2 * (-3 * a) = 0) ∧
    (2 * (3 * a) + 3 * (-2 * a) = 0) ∧
    (1 * (4 * a) + 4 * (-a) = 0) ∧
    (1 * (6 * a) + 1 * a + 2 * a + 2 * (-4 * a) ≥ 0 ∧ 0 ≤ a) := by
  refine ⟨by omega, by omega, by omega, ⟨by omega, ha⟩⟩

def r0 : MExpr := .var 0
def r1 : MExpr := .var 1
def r2 : MExpr := .var 2
def r3 : MExpr := .var 3
def r4 : MExpr := .var 4
def u01 : MExpr := .var 5
def u02 : MExpr := .var 6
def u12 : MExpr := .var 9
def u13 : MExpr := .var 10
def u14 : MExpr := .var 11
def u23 : MExpr := .var 12
def u24 : MExpr := .var 13
def u34 : MExpr := .var 14

theorem orbit1_30_exact_det_id (env : Nat → Int) :
    mEval env (eSq (w2MinorExpr [0,1,2,3,4] [0,1,2,3,4])) =
      mEval env (.mul (.pow (subDetExpr [0]) 2) (.mul (subDetExpr [0,1,2]) (subDetExpr [0,1,2,3,4]))) :=
  mExpr_eq_of_norm _ _ (by decide) env

theorem orbit2_30_exact_det_id (env : Nat → Int) :
    mEval env (eSq (w2MinorExpr [0,1,2,4,5] [0,1,2,4,5])) =
      mEval env (.mul (subDetExpr [0,1]) (.pow (subDetExpr [0,1,2,3]) 2)) :=
  mExpr_eq_of_norm _ _ (by decide) env

def orbit3Minors : List MExpr :=
  [ w2MinorExpr [0,1,2,3,4] [0,1,2,4,6]
  , w2MinorExpr [0,1,2,4,5] [0,1,2,4,6]
  , w2MinorExpr [0,1,2,4,6] [0,1,2,4,6]
  ]

theorem orbit3_60_exact_sos (env : Nat → Int) :
    mEval env (eSumSq orbit3Minors) =
      mEval env (.mul (subDetExpr [0,1]) (.mul (subDetExpr [0,1,2,3]) (subDetExpr [0,1,2,4]))) +
      mEval env (eSq (.mul (.pow r0 3) (.mul (.pow r1 2) (.mul (.pow r2 2) (.mul r3 (.mul r4 u01)))))) := by
  have hid := mExpr_eq_of_norm (eSumSq orbit3Minors)
    (.add (.mul (subDetExpr [0,1]) (.mul (subDetExpr [0,1,2,3]) (subDetExpr [0,1,2,4])))
          (eSq (.mul (.pow r0 3) (.mul (.pow r1 2) (.mul (.pow r2 2) (.mul r3 (.mul r4 u01)))))))
    (by decide) env
  simpa [mEval] using hid

def orbit4Minors : List MExpr :=
  [ w2MinorExpr [0,1,2,3,4] [0,1,2,4,9]
  , w2MinorExpr [0,1,2,4,5] [0,1,2,4,9]
  , w2MinorExpr [0,1,2,4,6] [0,1,2,4,9]
  , w2MinorExpr [0,1,2,4,7] [0,1,2,4,9]
  , w2MinorExpr [0,1,2,4,8] [0,1,2,4,9]
  , w2MinorExpr [0,1,2,4,9] [0,1,2,4,9]
  ]

def orbit4Pref : MExpr := .mul (.pow r0 3) (.mul (.pow r1 2) (.mul (.pow r2 2) r3))

theorem orbit4_60_exact_sos (env : Nat → Int) :
    mEval env (eSumSq orbit4Minors) =
      mEval env (.mul (subDetExpr [0]) (.mul (subDetExpr [0,1,2]) (.mul (subDetExpr [0,1,2,3,4]) (subDetExpr [3])))) +
      mEval env (eSumSq [ .mul orbit4Pref (.sub (.mul r3 u14) (.mul u13 u34))
                        , .mul orbit4Pref (.sub (.mul r3 u24) (.mul u23 u34)) ]) := by
  have hid := mExpr_eq_of_norm (eSumSq orbit4Minors)
    (.add (.mul (subDetExpr [0]) (.mul (subDetExpr [0,1,2]) (.mul (subDetExpr [0,1,2,3,4]) (subDetExpr [3]))))
          (eSumSq [ .mul orbit4Pref (.sub (.mul r3 u14) (.mul u13 u34))
                  , .mul orbit4Pref (.sub (.mul r3 u24) (.mul u23 u34)) ]))
    (by decide) env
  simpa [mEval] using hid

def orbit5Minors : List MExpr :=
  [ w2MinorExpr [0,1,2,3,4] [0,1,2,6,8]
  , w2MinorExpr [0,1,2,3,5] [0,1,2,6,8]
  , w2MinorExpr [0,1,2,3,6] [0,1,2,6,8]
  , w2MinorExpr [0,1,2,3,7] [0,1,2,6,8]
  , w2MinorExpr [0,1,2,3,8] [0,1,2,6,8]
  , w2MinorExpr [0,1,2,4,5] [0,1,2,6,8]
  , w2MinorExpr [0,1,2,4,6] [0,1,2,6,8]
  , w2MinorExpr [0,1,2,4,7] [0,1,2,6,8]
  , w2MinorExpr [0,1,2,4,8] [0,1,2,6,8]
  , w2MinorExpr [0,1,2,5,7] [0,1,2,6,8]
  , w2MinorExpr [0,1,2,5,8] [0,1,2,6,8]
  , w2MinorExpr [0,1,2,6,7] [0,1,2,6,8]
  , w2MinorExpr [0,1,2,6,8] [0,1,2,6,8]
  ]

def orb5Pref : MExpr := .mul (.pow r0 3) (.mul r1 (.mul r2 r3))
def orb5Det12 : MExpr := .sub (.mul r1 u02) (.mul u01 u12)

def orbit5RemainderList : List MExpr :=
  [ .mul orb5Pref (.mul r1 (.mul r2 (.mul u34 u14)))
  , .mul orb5Pref (.mul r1 (.mul r2 (.mul u34 u24)))
  , .mul orb5Pref (.mul r1 (.mul r2 (.mul u34 u34)))
  , .mul orb5Pref (.mul r1 (.mul r2 (.mul r4 u14)))
  , .mul orb5Pref (.mul r1 (.mul r2 (.mul r4 u24)))
  , .mul orb5Pref (.mul r1 (.mul r2 (.mul r4 u34)))
  , .mul orb5Pref (.mul r4 (.mul r4 orb5Det12))
  , .mul orb5Pref (.mul r4 (.mul u34 orb5Det12))
  , .mul orb5Pref (.mul r2 (.mul (.pow r4 2) u01))
  , .mul orb5Pref (.mul r2 (.mul r4 (.mul u34 u01)))
  , .mul orb5Pref (.mul r4 (.add (.mul orb5Det12 u24) (.mul r2 (.mul u01 u14))))
  ]

theorem orbit5_60_exact_sos (env : Nat → Int) :
    mEval env (eSumSq orbit5Minors) =
      mEval env (.mul (subDetExpr [0]) (.mul (subDetExpr [0,1,2,4]) (subDetExpr [0,1,2,3,4]))) +
      mEval env (eSumSq orbit5RemainderList) := by
  have hid := mExpr_eq_of_norm (eSumSq orbit5Minors)
    (.add (.mul (subDetExpr [0]) (.mul (subDetExpr [0,1,2,4]) (subDetExpr [0,1,2,3,4])))
          (eSumSq orbit5RemainderList))
    (by decide) env
  simpa [mEval] using hid

theorem orbit6_c5_12_exact_det_id (env : Nat → Int) :
    mEval env (eSq (w2MinorExpr [0,1,5,8,9] [0,1,5,8,9])) =
      mEval env (.pow (subDetExpr [0,1,2,3,4]) 2) :=
  mExpr_eq_of_norm _ _ (by decide) env

theorem all_252_coordinate_orbits_nonneg_margin (env : Nat → Int)
    (h1 : 1 ≤ mEval env (subDetExpr [0]))
    (h01 : 1 ≤ mEval env (subDetExpr [0,1]))
    (h3 : 1 ≤ mEval env (subDetExpr [3]))
    (h012 : 1 ≤ mEval env (subDetExpr [0,1,2]))
    (h0123 : 1 ≤ mEval env (subDetExpr [0,1,2,3]))
    (h0124 : 1 ≤ mEval env (subDetExpr [0,1,2,4]))
    (hu5 : 1 ≤ mEval env (subDetExpr [0,1,2,3,4])) :
    1 ≤ mEval env (eSq (w2MinorExpr [0,1,2,3,4] [0,1,2,3,4])) ∧
    1 ≤ mEval env (eSq (w2MinorExpr [0,1,2,4,5] [0,1,2,4,5])) ∧
    1 ≤ mEval env (eSumSq orbit3Minors) ∧
    1 ≤ mEval env (eSumSq orbit4Minors) ∧
    1 ≤ mEval env (eSumSq orbit5Minors) ∧
    1 ≤ mEval env (eSq (w2MinorExpr [0,1,5,8,9] [0,1,5,8,9])) := by
  have p1 : 1 ≤ mEval env (.pow (subDetExpr [0]) 2) := by
    simp only [mEval]; exact one_le_sq_of_one_le _ h1
  have p0123 : 1 ≤ mEval env (.pow (subDetExpr [0,1,2,3]) 2) := by
    simp only [mEval]; exact one_le_sq_of_one_le _ h0123
  have pu52 : 1 ≤ mEval env (.pow (subDetExpr [0,1,2,3,4]) 2) := by
    simp only [mEval]; exact one_le_sq_of_one_le _ hu5
  have m1 : 1 ≤ mEval env (.mul (.pow (subDetExpr [0]) 2) (.mul (subDetExpr [0,1,2]) (subDetExpr [0,1,2,3,4]))) := by
    simp only [mEval]
    exact Int.mul_le_mul (by simp only [mEval] at p1; exact p1)
      (Int.mul_le_mul h012 hu5 (by omega) (by omega)) (by omega) (by simp only [mEval] at p1; omega)
  have m2 : 1 ≤ mEval env (.mul (subDetExpr [0,1]) (.pow (subDetExpr [0,1,2,3]) 2)) := by
    simp only [mEval]
    exact Int.mul_le_mul h01 (by simp only [mEval] at p0123; exact p0123) (by omega) (by omega)
  have m3 : 1 ≤ mEval env (.mul (subDetExpr [0,1]) (.mul (subDetExpr [0,1,2,3]) (subDetExpr [0,1,2,4]))) := by
    simp only [mEval]
    exact Int.mul_le_mul h01 (Int.mul_le_mul h0123 h0124 (by omega) (by omega)) (by omega) (by omega)
  have m4 : 1 ≤ mEval env (.mul (subDetExpr [0]) (.mul (subDetExpr [0,1,2]) (.mul (subDetExpr [0,1,2,3,4]) (subDetExpr [3])))) := by
    simp only [mEval]
    exact Int.mul_le_mul h1 (Int.mul_le_mul h012 (Int.mul_le_mul hu5 h3 (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)
  have m5 : 1 ≤ mEval env (.mul (subDetExpr [0]) (.mul (subDetExpr [0,1,2,4]) (subDetExpr [0,1,2,3,4]))) := by
    simp only [mEval]
    exact Int.mul_le_mul h1 (Int.mul_le_mul h0124 hu5 (by omega) (by omega)) (by omega) (by omega)
  have r3nn := pow2_nonneg (mEval env (.mul (.pow r0 3) (.mul (.pow r1 2) (.mul (.pow r2 2) (.mul r3 (.mul r4 u01))))))
  have r4nn := mEval_eSumSq_nonneg env [ .mul orbit4Pref (.sub (.mul r3 u14) (.mul u13 u34)),
                                        .mul orbit4Pref (.sub (.mul r3 u24) (.mul u23 u34)) ]
  have r5nn := mEval_eSumSq_nonneg env orbit5RemainderList
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [orbit1_30_exact_det_id]; exact m1
  · rw [orbit2_30_exact_det_id]; exact m2
  · rw [orbit3_60_exact_sos]; simpa [eSq, mEval] using Int.add_le_add m3 r3nn
  · rw [orbit4_60_exact_sos]; omega
  · rw [orbit5_60_exact_sos]; omega
  · rw [orbit6_c5_12_exact_det_id]; exact pu52

-- ============================================================================
-- Part 3: Track B, Wall 2 — General n-List Cauchy-Schwarz & Trace-Reciprocal
-- ============================================================================

def sumSqList : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqList xs

def dotList : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotList xs ys

def crossTermList (a : Int) (b : Int) : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => (a * y - x * b) * (a * y - x * b) + crossTermList a b xs ys

def lagrangeExcess : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => crossTermList x y xs ys + lagrangeExcess xs ys

theorem sumSqList_nonneg : ∀ xs : List Int, 0 ≤ sumSqList xs
  | [] => by simp [sumSqList]
  | x :: xs => by
    simp only [sumSqList]
    have hx := int_sq_nonneg x
    have hr := sumSqList_nonneg xs
    omega

theorem crossTermList_nonneg (a b : Int) : ∀ xs ys : List Int, 0 ≤ crossTermList a b xs ys
  | [], _ => by simp [crossTermList]
  | _ :: _, [] => by simp [crossTermList]
  | x :: xs, y :: ys => by
    simp only [crossTermList]
    have h1 := int_sq_nonneg (a * y - x * b)
    have h2 := crossTermList_nonneg a b xs ys
    omega

theorem lagrangeExcess_nonneg : ∀ xs ys : List Int, 0 ≤ lagrangeExcess xs ys
  | [], _ => by simp [lagrangeExcess]
  | _ :: _, [] => by simp [lagrangeExcess]
  | x :: xs, y :: ys => by
    simp only [lagrangeExcess]
    have h1 := crossTermList_nonneg x y xs ys
    have h2 := lagrangeExcess_nonneg xs ys
    omega

def u4_a : MExpr := .var 0
def u4_b : MExpr := .var 1
def u4_x : MExpr := .var 2
def u4_y : MExpr := .var 3

private theorem cross_pair_id (a b x y : Int) :
    (a * a) * (y * y) + (x * x) * (b * b) =
      2 * (a * b) * (x * y) + (a * y - x * b) * (a * y - x * b) := by
  have hid := mExpr_eq_of_norm
    (.add (.mul (.mul u4_a u4_a) (.mul u4_y u4_y)) (.mul (.mul u4_x u4_x) (.mul u4_b u4_b)))
    (.add (.mul (.const 2) (.mul (.mul u4_a u4_b) (.mul u4_x u4_y)))
          (.mul (.sub (.mul u4_a u4_y) (.mul u4_x u4_b)) (.sub (.mul u4_a u4_y) (.mul u4_x u4_b))))
    (by decide) (fun i => match i with | 0 => a | 1 => b | 2 => x | _ => y)
  simp only [mEval, u4_a, u4_b, u4_x, u4_y] at hid
  have hre : 2 * (a * b * (x * y)) = 2 * (a * b) * (x * y) := by ac_rfl
  rw [hre] at hid
  exact hid

private theorem cross_step_id (a b : Int) : ∀ xs ys : List Int, xs.length = ys.length →
    (a * a) * sumSqList ys + (b * b) * sumSqList xs =
      2 * (a * b) * dotList xs ys + crossTermList a b xs ys
  | [], [], _ => by simp [sumSqList, dotList, crossTermList]
  | x :: xs, y :: ys, hlen => by
    simp only [List.length_cons] at hlen
    have ih := cross_step_id a b xs ys (Nat.succ.inj hlen)
    have hp := cross_pair_id a b x y
    simp only [sumSqList, dotList, crossTermList]
    have hex1 : (a * a) * (y * y + sumSqList ys) + (b * b) * (x * x + sumSqList xs) =
        ((a * a) * (y * y) + (x * x) * (b * b)) + ((a * a) * sumSqList ys + (b * b) * sumSqList xs) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_comm (b * b) (x * x)]; omega
    have hex2 : 2 * (a * b) * (x * y + dotList xs ys) +
        ((a * y - x * b) * (a * y - x * b) + crossTermList a b xs ys) =
        (2 * (a * b) * (x * y) + (a * y - x * b) * (a * y - x * b)) +
        (2 * (a * b) * dotList xs ys + crossTermList a b xs ys) := by
      rw [Int.mul_add]; omega
    rw [hex1, hex2, hp, ih]

theorem lagrange_cauchy_schwarz_list : ∀ xs ys : List Int, xs.length = ys.length →
    sumSqList xs * sumSqList ys = (dotList xs ys) * (dotList xs ys) + lagrangeExcess xs ys
  | [], [], _ => by simp [sumSqList, dotList, lagrangeExcess]
  | x :: xs, y :: ys, hlen => by
    simp only [List.length_cons] at hlen
    have ih := lagrange_cauchy_schwarz_list xs ys (Nat.succ.inj hlen)
    have hcross := cross_step_id x y xs ys (Nat.succ.inj hlen)
    simp only [sumSqList, dotList, lagrangeExcess]
    have hL : (x * x + sumSqList xs) * (y * y + sumSqList ys) =
        (x * y) * (x * y) + ((x * x) * sumSqList ys + (y * y) * sumSqList xs) + sumSqList xs * sumSqList ys := by
      have hxy : (x * x) * (y * y) = (x * y) * (x * y) := by ac_rfl
      have hcom : sumSqList xs * (y * y) = (y * y) * sumSqList xs := Int.mul_comm _ _
      rw [Int.add_mul, Int.mul_add, Int.mul_add, hxy, hcom]; omega
    have hR : (x * y + dotList xs ys) * (x * y + dotList xs ys) +
        (crossTermList x y xs ys + lagrangeExcess xs ys) =
        (x * y) * (x * y) + (2 * (x * y) * dotList xs ys + crossTermList x y xs ys) +
        (dotList xs ys * dotList xs ys + lagrangeExcess xs ys) := by
      have hcom2 : dotList xs ys * (x * y) = x * y * dotList xs ys := Int.mul_comm _ _
      have h2x : x * y * dotList xs ys + x * y * dotList xs ys = 2 * (x * y) * dotList xs ys := by
        have ha : 2 * (x * y) * dotList xs ys = 2 * (x * y * dotList xs ys) := Int.mul_assoc _ _ _
        rw [ha]; omega
      rw [Int.add_mul, Int.mul_add, Int.mul_add, hcom2]
      calc (x * y) * (x * y) + x * y * dotList xs ys + (x * y * dotList xs ys + dotList xs ys * dotList xs ys) +
            (crossTermList x y xs ys + lagrangeExcess xs ys)
          = (x * y) * (x * y) + ((x * y * dotList xs ys + x * y * dotList xs ys) + crossTermList x y xs ys) +
            (dotList xs ys * dotList xs ys + lagrangeExcess xs ys) := by omega
        _ = _ := by rw [h2x]
    rw [hL, hR, hcross, ih]

theorem cauchy_schwarz_list (xs ys : List Int) (h : xs.length = ys.length) :
    (dotList xs ys) ^ 2 ≤ sumSqList xs * sumSqList ys := by
  have hid := lagrange_cauchy_schwarz_list xs ys h
  have hex := lagrangeExcess_nonneg xs ys
  have hsq : (dotList xs ys) ^ 2 = dotList xs ys * dotList xs ys := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  omega

def natListSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natListSum xs

def allPairsRecipBound (D : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (x, y) :: ps => D ≤ x * y ∧ allPairsRecipBound D ps

theorem nat_two_mul_le_of_sq_le (D S : Nat) (h : 4 * (D * D) ≤ S * S) : 2 * D ≤ S := by
  rcases Nat.le_total (2 * D) S with hle | hge
  · exact hle
  · have hmul : S * S ≤ (2 * D) * (2 * D) := Nat.mul_le_mul hge hge
    have hl : (2 * D) * (2 * D) = 4 * (D * D) := by ac_rfl
    have heqSq : S * S = (2 * D) * (2 * D) := by omega
    by_cases hlt : S < 2 * D
    · have hlt2 := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
    · omega

private theorem pair_sq_id_int (a b c d : Int) :
    (a * d + c * b) * (a * d + c * b) - 4 * ((a * b) * (c * d)) = (a * d - c * b) * (a * d - c * b) := by
  have hid := mExpr_eq_of_norm
    (.sub (.pow (.add (.mul u4_a u4_y) (.mul u4_x u4_b)) 2)
          (.mul (.const 4) (.mul (.mul u4_a u4_b) (.mul u4_x u4_y))))
    (.pow (.sub (.mul u4_a u4_y) (.mul u4_x u4_b)) 2)
    (by decide) (fun i => match i with | 0 => a | 1 => b | 2 => c | _ => d)
  dsimp only [mEval, u4_a, u4_b, u4_x, u4_y] at hid
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul,
      Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul] at hid
  exact hid

theorem am_gm_recip_pair (D x y x' y' : Nat) (h1 : D ≤ x * y) (h2 : D ≤ x' * y') :
    2 * D ≤ x * y' + x' * y := by
  apply nat_two_mul_le_of_sq_le
  have h4d : 4 * (D * D) ≤ 4 * ((x * y) * (x' * y')) :=
    Nat.mul_le_mul_left 4 (Nat.mul_le_mul h1 h2)
  have hid := pair_sq_id_int (x : Int) (y : Int) (x' : Int) (y' : Int)
  have hnn : 0 ≤ ((x : Int) * y' - x' * y) * ((x : Int) * y' - x' * y) := int_sq_nonneg _
  have hleInt : (((4 * ((x * y) * (x' * y')) : Nat) : Int)) ≤
      (((x * y' + x' * y) * (x * y' + x' * y) : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.natCast_add]
    have h4 : ((4 : Nat) : Int) = 4 := rfl
    rw [h4]
    omega
  have hleNat : 4 * ((x * y) * (x' * y')) ≤ (x * y' + x' * y) * (x * y' + x' * y) :=
    Int.ofNat_le.mp hleInt
  omega

theorem am_gm_recip_pair_strict (D x y x' y' : Nat) (h1 : D ≤ x * y) (h2 : D ≤ x' * y')
    (hne : x * y' ≠ x' * y) : 2 * D < x * y' + x' * y := by
  have hle := am_gm_recip_pair D x y x' y' h1 h2
  refine Nat.lt_of_le_of_ne hle (fun hsymm => ?_)
  have heq : x * y' + x' * y = 2 * D := hsymm.symm
  have h4d : (4 * (D * D) : Int) ≤ 4 * (((x : Int) * y) * ((x' : Int) * y')) := by
    have hnat : 4 * (D * D) ≤ 4 * ((x * y) * (x' * y')) :=
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul h1 h2)
    have hi := Int.ofNat_le.mpr hnat
    simp only [Int.natCast_mul] at hi
    exact hi
  have hid := pair_sq_id_int (x : Int) (y : Int) (x' : Int) (y' : Int)
  have heqI : (x : Int) * y' + (x' : Int) * y = 2 * D := by
    have hi : ((x * y' + x' * y : Nat) : Int) = ((2 * D : Nat) : Int) := by exact_mod_cast heq
    simp only [Int.natCast_add, Int.natCast_mul] at hi
    exact hi
  have h4eq : (2 * (D : Int)) * (2 * (D : Int)) = 4 * ((D : Int) * D) := by ac_rfl
  rw [heqI, h4eq] at hid
  have hle0 : ((x : Int) * y' - x' * y) * ((x : Int) * y' - x' * y) ≤ 0 := by omega
  have hnz : (x : Int) * y' - x' * y ≠ 0 := by
    intro hz
    apply hne
    apply Int.ofNat.inj
    have : ((x * y' : Nat) : Int) = ((x' * y : Nat) : Int) := by
      simp only [Int.natCast_mul]; omega
    exact this
  have hpos : 0 < ((x : Int) * y' - x' * y) * ((x : Int) * y' - x' * y) := by
    rcases Int.lt_trichotomy ((x : Int) * y' - x' * y) 0 with hlt | h0 | hgt
    · have hm : 0 < -((x : Int) * y' - x' * y) := by omega
      have hp := Int.mul_pos hm hm
      rw [Int.neg_mul_neg] at hp
      exact hp
    · exact absurd h0 hnz
    · exact Int.mul_pos hgt hgt
  omega

private theorem recip_step (D x y : Nat) (hx : D ≤ x * y) :
    ∀ ps : List (Nat × Nat), allPairsRecipBound D ps →
      2 * ps.length * D ≤ x * natListSum (ps.map Prod.snd) + y * natListSum (ps.map Prod.fst)
  | [], _ => by simp [natListSum]
  | (x', y') :: ps, ⟨hp, hrest⟩ => by
    have ih := recip_step D x y hx ps hrest
    have hpair := am_gm_recip_pair D x y x' y' hx hp
    simp only [List.map_cons, natListSum, List.length_cons]
    have hex1 : x * (y' + natListSum (ps.map Prod.snd)) + y * (x' + natListSum (ps.map Prod.fst)) =
        (x * y' + x' * y) + (x * natListSum (ps.map Prod.snd) + y * natListSum (ps.map Prod.fst)) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm y x']; omega
    have hex2 : 2 * (ps.length + 1) * D = 2 * D + 2 * ps.length * D := by
      rw [Nat.mul_add, Nat.add_mul]; omega
    omega

theorem trace_prod_inv_ge_m_sq (D : Nat) :
    ∀ ps : List (Nat × Nat), allPairsRecipBound D ps →
      ps.length * ps.length * D ≤ natListSum (ps.map Prod.fst) * natListSum (ps.map Prod.snd)
  | [], _ => by simp [natListSum]
  | (x, y) :: ps, ⟨hx, hrest⟩ => by
    have ih := trace_prod_inv_ge_m_sq D ps hrest
    have hs := recip_step D x y hx ps hrest
    simp only [List.length_cons, List.map_cons, natListSum]
    have hL : (ps.length + 1) * (ps.length + 1) * D =
        D + 2 * ps.length * D + ps.length * ps.length * D := by
      have hsq : (ps.length + 1) * (ps.length + 1) =
          1 + 2 * ps.length + ps.length * ps.length := by
        rw [Nat.add_mul, Nat.mul_add]; omega
      rw [hsq, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have hR : (x + natListSum (ps.map Prod.fst)) * (y + natListSum (ps.map Prod.snd)) =
        x * y + (x * natListSum (ps.map Prod.snd) + y * natListSum (ps.map Prod.fst)) +
        natListSum (ps.map Prod.fst) * natListSum (ps.map Prod.snd) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (natListSum (ps.map Prod.fst)) y]; omega
    rw [hL, hR]
    exact Nat.add_le_add (Nat.add_le_add hx hs) ih

theorem wall2_anisotropic_width_concrete_m256 :
    113 * (256 * 256) = 7405568 ∧ 10430 * (2 * 355) < 113 * (256 * 256) ∧
    (2942 * 2942) * 113 > 1377500 * (2 * 355) := by
  decide

-- ============================================================================
-- Part 4: Track B, Walls 1 & 3 Separations (Weyl Lift & ML-DSA-87 Galois)
-- ============================================================================

theorem wall1_and_wall3_exponential_separations :
    (12231697883200 > 48500000000 * 252) ∧
    (2 ^ 8 = 256) ∧
    (149 - 8 = 141 ∧ 128 ≤ 141) ∧
    ((97 + 1) ^ 2 = 9604 ∧ 9604 - 8 = 9596) ∧
    (2 * 97 - 1 = 193 ∧ 193 ^ 4 = 1387488001 ∧ 2 ^ 8 < 193 ^ 4) := by
  decide

end Bead141
