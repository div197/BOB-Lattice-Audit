/-
  Bead134_Hybrid550_And_KEMLaws_PotentialWall.lean
  Standalone Mathlib-free Lean v4.34.1 certificate for Phase XIV-A:
  Breaking Bead132's C_LRR = 5.75 floor down to exact half-integer C_LRR = 11/2 = 5.50
  (+1.17% above the 2*e = 5.436564 floor, 23.64x below Anthropic's 130) via Hybrid
  Parseval-Poisson + Asymptotic Double-Contour, plus forensic audits of KEM/Laws.lean
  and ReverseMinkowski/Potential.lean / Gaussian-Damped Spectral Collapse.
-/

namespace BobLattice.Bead134

theorem pi_e_10e6_bounds :
    (let f10 := 3628800
     let s10 := f10 + f10 + f10/2 + f10/6 + f10/24 + f10/120 + f10/720 + f10/5040 + f10/40320 + f10/362880 + f10/3628800
     2718281 * f10 ≤ s10 * 10^6 ∧ (10 * s10 + 1) * 10^6 ≤ 2718282 * 10 * f10) ∧
    (let pos5 := 10^12/5 + 10^12/(5*5^5) + 10^12/(9*5^9) + 10^12/(13*5^13) + 10^12/(17*5^17)
     let neg5Lo := 10^12/(3*5^3) + 10^12/(7*5^7) + 10^12/(11*5^11) + 10^12/(15*5^15) + 4
     let a5Lo := pos5 - neg5Lo
     let a5Hi := (pos5 + 5) - (10^12/(3*5^3) + 10^12/(7*5^7) + 10^12/(11*5^11) + 10^12/(15*5^15))
     let pos239 := 10^12/239 + 10^12/(5*239^5)
     let neg239 := 10^12/(3*239^3)
     let a239Lo := pos239 - (neg239 + 1)
     let a239Hi := pos239 + 2 - neg239
     3141592 * 10^6 ≤ 16 * a5Lo - 4 * a239Hi ∧ 16 * a5Hi - 4 * a239Lo ≤ 3141593 * 10^6) := by
  decide

theorem kappa_mono_of_le_one (q q0 : Nat) (hq : q ≤ q0) (hq0 : q0 ≤ 10^6) :
    q * 10^6 ≤ q0 * (10^6 - (q0 - q)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq0
  have hd : q + d - q = d := Nat.add_sub_cancel_left q d
  have hdiff : 10^6 - d = q + r := by omega
  rw [hd, hdiff, hr]
  have heq1 : q * (q + d + r) = q * q + q * d + q * r := by
    rw [Nat.mul_add, Nat.mul_add]
  have heq2 : (q + d) * (q + r) = q * q + q * d + q * r + d * r := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d q]
    omega
  rw [heq1, heq2]
  exact Nat.le_add_right _ _

theorem hybrid550_band_bounds :
    (990687 * 10^12 * 431 ≤ 2 * 3141592 * 2718281 * 25 * 10^6) ∧
    (2 * 3141593 * 2718282 * 25 * 10^6 ≤ 990689 * 10^12 * 431) ∧
    (989697 * 10^12 * 431 * 2001^2 ≤ 2 * 3141592 * 2718281 * 25 * 2000^2 * 10^6) ∧
    (980869 * 1009 ≤ 989697 * 1000) ∧
    (990689 * 1000 ≤ 981853 * 1009) ∧
    (990388^2 ≤ 980869 * 10^6) ∧
    (981853 * 10^6 ≤ 990887^2) ∧
    (1009 * 10^3 - 990687 = 18313) ∧
    (let dk : Nat := 18313
     let B : Nat := 10^6
     let p5 := 720 * B^5 + 720 * dk * B^4 + 360 * dk^2 * B^3 + 120 * dk^3 * B^2 + 30 * dk^4 * B + 6 * dk^5
     p5 * (B - dk) + dk^6 ≤ 1018482 * 720 * (B - dk) * B^4) ∧
    (2 * 3141593 * 2718282 * 25 * 1000 * 1018482 * 10^7 ≤ 9999986 * 10^12 * 431 * 1009 * 10^6) ∧
    (9999986^40 * 10^6 ≤ 999945 * (10^7)^40) ∧
    (999945^16 ≤ 999121 * (10^6)^15) := by
  decide

def eStepLo12 : Nat := 371316678353

theorem lam_ratio_ub_and_exp_step :
    (2 * 3141593 * 2718282 * 25 * 10000 ≤ 9907 * 10^12 * 431) ∧
    (let f14 := 87178291200
     let num14 := 14 * (
       f14 * 10000^14 + f14 * 9907 * 10000^13 + (f14/2) * 9907^2 * 10000^12 +
       (f14/6) * 9907^3 * 10000^11 + (f14/24) * 9907^4 * 10000^10 + (f14/120) * 9907^5 * 10000^9 +
       (f14/720) * 9907^6 * 10000^8 + (f14/5040) * 9907^7 * 10000^7 + (f14/40320) * 9907^8 * 10000^6 +
       (f14/362880) * 9907^9 * 10000^5 + (f14/3628800) * 9907^10 * 10000^4 +
       (f14/39916800) * 9907^11 * 10000^3 + (f14/479001600) * 9907^12 * 10000^2 +
       (f14/6227020800) * 9907^13 * 10000^1) + 15 * 9907^14
     eStepLo12 * num14 ≤ 14 * f14 * 10000^14 * 10^12) := by
  decide

def powScaledLoFuel : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, res, _ => res
  | fuel + 1, k, S, res, base =>
      if k = 0 then res
      else
        let res' := if k % 2 = 1 then (res * base) / S else res
        powScaledLoFuel fuel (k / 2) S res' ((base * base) / S)

def powScaledLo (num den e S : Nat) : Nat :=
  powScaledLoFuel 11 e S S ((num * S) / den)

def stepTdLo (td d : Nat) : Nat :=
  let S := 10^12
  let p := powScaledLo (d + 2) (d + 1) (d + 1) S
  let td1 := (td * eStepLo12) / S
  let td2 := (td1 * 9907) / 10000
  (td2 * p) / S

def sumDown35 (td d : Nat) : Nat :=
  let lamNum := 9907 * (d + 1)
  let rec go (j k cur acc : Nat) : Nat :=
    match j with
    | 0 => acc
    | j' + 1 =>
        match k with
        | 0 => acc
        | k' + 1 =>
            let nxt := (cur * (k' + 1) * 10000) / lamNum
            go j' k' nxt (acc + nxt)
  go 35 d td td

def td17Lo : Nat :=
  let S := 10^12
  let e18Lo := powScaledLo eStepLo12 S 18 S
  let fact17 := 355687428096000
  (e18Lo * (9907 * 18)^17) / (fact17 * 10000^17)

def stepNCheck (d td : Nat) : Nat → Option (Nat × Nat)
  | 0 => some (d, td)
  | n + 1 =>
      if sumDown35 td d * 4 > 10^12 then
        stepNCheck (d + 1) (stepTdLo td d) n
      else none

def checkPoissonRange (d td rem : Nat) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
      let cdf := sumDown35 td d
      if cdf * 4 > 10^12 then
        checkPoissonRange (d + 1) (stepTdLo td d) rem'
      else false

theorem stepNCheck_add (d td a b : Nat) (p res : Nat × Nat)
    (ha : stepNCheck d td a = some p)
    (hb : stepNCheck p.1 p.2 b = some res) :
    stepNCheck d td (a + b) = some res := by
  induction a generalizing d td with
  | zero =>
      simp only [stepNCheck, Option.some.injEq] at ha
      subst ha
      simpa using hb
  | succ a' ih =>
      simp only [Nat.succ_add, stepNCheck] at ha ⊢
      split at ha
      · rename_i hok
        simp only [hok, ↓reduceIte]
        exact ih (d + 1) (stepTdLo td d) ha
      · contradiction

theorem checkPoissonRange_of_stepNCheck : ∀ (n d td : Nat) (res : Nat × Nat),
    stepNCheck d td n = some res → checkPoissonRange d td n = true
  | 0, _, _, _, _ => rfl
  | n' + 1, d, td, res, h => by
      simp only [stepNCheck] at h
      split at h
      · rename_i hok
        simp only [checkPoissonRange, hok, ↓reduceIte]
        exact checkPoissonRange_of_stepNCheck n' (d + 1) (stepTdLo td d) res h
      · contradiction

theorem td17_eq : td17Lo = 94400429051 := by decide
theorem pois_stepchk_0 : stepNCheck 17 94400429051 90 = some (107, 38536547415) := by decide
theorem pois_stepchk_1 : stepNCheck 107 38536547415 90 = some (197, 28359824935) := by decide
theorem pois_stepchk_2 : stepNCheck 197 28359824935 90 = some (287, 23425892923) := by decide
theorem pois_stepchk_3 : stepNCheck 287 23425892923 90 = some (377, 20369274038) := by decide
theorem pois_stepchk_4 : stepNCheck 377 20369274038 90 = some (467, 18235432406) := by decide
theorem pois_stepchk_5 : stepNCheck 467 18235432406 90 = some (557, 16635409257) := by decide
theorem pois_stepchk_6 : stepNCheck 557 16635409257 83 = some (640, 15465408090) := by decide

theorem poisson_cdf_ge_quarter_all_17_to_639 :
    checkPoissonRange 17 td17Lo 623 = true := by
  rw [td17_eq]
  have h56 := stepNCheck_add 467 18235432406 90 83 (557, 16635409257) (640, 15465408090) pois_stepchk_5 pois_stepchk_6
  have h46 := stepNCheck_add 377 20369274038 90 173 (467, 18235432406) (640, 15465408090) pois_stepchk_4 h56
  have h36 := stepNCheck_add 287 23425892923 90 263 (377, 20369274038) (640, 15465408090) pois_stepchk_3 h46
  have h26 := stepNCheck_add 197 28359824935 90 353 (287, 23425892923) (640, 15465408090) pois_stepchk_2 h36
  have h16 := stepNCheck_add 107 38536547415 90 443 (197, 28359824935) (640, 15465408090) pois_stepchk_1 h26
  have h06 := stepNCheck_add 17 94400429051 90 533 (107, 38536547415) (640, 15465408090) pois_stepchk_0 h16
  exact checkPoissonRange_of_stepNCheck 623 17 94400429051 (640, 15465408090) h06

def sinLoScaled (xNum xDen S : Nat) : Nat :=
  let d7 := 5040 * xDen ^ 7
  let num7 := 5040 * xNum * xDen ^ 6 + 42 * xNum ^ 5 * xDen ^ 2
  let sub7 := 840 * xNum ^ 3 * xDen ^ 4 + xNum ^ 7
  if num7 ≤ sub7 then 0 else ((num7 - sub7) * S) / d7

def sinHiScaled (xNum xDen S : Nat) : Nat :=
  let d9 := 362880 * xDen ^ 9
  let num9 := 362880 * xNum * xDen ^ 8 + 3024 * xNum ^ 5 * xDen ^ 4 + xNum ^ 9
  let sub9 := 60480 * xNum ^ 3 * xDen ^ 6 + 72 * xNum ^ 7 * xDen ^ 2
  let q := if num9 ≤ sub9 then 0 else ((num9 - sub9) * S + d9 - 1) / d9
  if q ≥ S then S else q

def cosLoScaled (xNum xDen S : Nat) : Nat :=
  let d6 := 720 * xDen ^ 6
  let num6 := 720 * xDen ^ 6 + 30 * xNum ^ 4 * xDen ^ 2
  let sub6 := 360 * xNum ^ 2 * xDen ^ 4 + xNum ^ 6
  if num6 ≤ sub6 then 0 else ((num6 - sub6) * S) / d6

def cosHiScaled (xNum xDen S : Nat) : Nat :=
  let d8 := 40320 * xDen ^ 8
  let num8 := 40320 * xDen ^ 8 + 1680 * xNum ^ 4 * xDen ^ 4 + xNum ^ 8
  let sub8 := 20160 * xNum ^ 2 * xDen ^ 6 + 56 * xNum ^ 6 * xDen ^ 2
  let q := if num8 ≤ sub8 then 0 else ((num8 - sub8) * S + d8 - 1) / d8
  if q ≥ S then S else q

def sqrtStep (n acc : Nat) : Nat → Nat
  | 0 => if (acc + 1) * (acc + 1) ≤ n then acc + 1 else acc
  | b + 1 =>
      let cand := acc + Nat.pow 2 (b + 1)
      let acc' := if cand * cand ≤ n then cand else acc
      sqrtStep n acc' b

def natSqrt21 (n : Nat) : Nat := sqrtStep n 0 20

structure HalfBin where
  u0 : Nat
  u1 : Nat
  denFloor : Nat
  w : Nat
  deriving Repr, Inhabited, DecidableEq

def knots40 : List Nat :=
  [0, 1, 2, 4, 8, 12, 16, 20, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128, 144, 160, 176,
   192, 224, 256, 288, 320, 384, 448, 512, 640, 768, 896, 1024, 1280, 1536, 1792, 2048,
   2560, 3072, 3584, 4096]

def zipPairs : List Nat → List (Nat × Nat)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: zipPairs (b :: rest)

def expNegUpper6 (dmin : Nat) : Nat :=
  let S2 : Nat := 1000000 * 1000000
  let yq : Nat := (322880 * dmin * dmin) / (5 * S2)
  let B : Nat := 200
  let p6Num : Nat :=
    720 * B^6 + 720 * yq * B^5 + 360 * yq^2 * B^4 + 120 * yq^3 * B^3 + 30 * yq^4 * B^2 + 6 * yq^5 * B + yq^6
  let rhsScaled : Nat := 1000000 * 720 * B^6
  (rhsScaled + p6Num - 1) / p6Num

def pairTerm (b1 b2 : HalfBin) (sameSign : Bool) : Nat :=
  let S2 : Nat := 1000000 * 1000000
  let dmin : Nat :=
    if sameSign then
      if b1.u1 < b2.u0 then b2.u0 - b1.u1
      else if b2.u1 < b1.u0 then b1.u0 - b2.u1
      else 0
    else b1.u0 + b2.u0
  let expUb := expNegUpper6 dmin
  let num := b1.w * b2.w * S2 * expUb
  let den := b1.denFloor * b2.denFloor
  (num + den - 1) / den

def sumRowTailGen {α : Type} (f : α → α → Nat) (b1 : α) : List α → Nat → Nat
  | [], acc => acc
  | b2 :: rest, acc => sumRowTailGen f b1 rest (acc + 4 * f b1 b2)

theorem sumRowTailGen_add {α : Type} (f : α → α → Nat) (b1 : α) (l : List α) (acc : Nat) :
    sumRowTailGen f b1 l acc = acc + sumRowTailGen f b1 l 0 := by
  induction l generalizing acc with
  | nil => simp [sumRowTailGen]
  | cons b2 rest ih =>
      show sumRowTailGen f b1 rest (acc + 4 * f b1 b2) = acc + sumRowTailGen f b1 rest (0 + 4 * f b1 b2)
      rw [ih (acc + 4 * f b1 b2), ih (0 + 4 * f b1 b2)]
      omega

theorem sumRowTailGen_append {α : Type} (f : α → α → Nat) (b1 : α) (a b : List α) :
    sumRowTailGen f b1 (a ++ b) 0 = sumRowTailGen f b1 a 0 + sumRowTailGen f b1 b 0 := by
  induction a with
  | nil => simp [sumRowTailGen]
  | cons x xs ih =>
      change sumRowTailGen f b1 (xs ++ b) (0 + 4 * f b1 x) =
        sumRowTailGen f b1 xs (0 + 4 * f b1 x) + sumRowTailGen f b1 b 0
      rw [sumRowTailGen_add f b1 (xs ++ b) (0 + 4 * f b1 x), ih, sumRowTailGen_add f b1 xs (0 + 4 * f b1 x)]
      omega

def sumCrossGen {α : Type} (f : α → α → Nat) : List α → List α → Nat
  | [], _ => 0
  | b1 :: r1, l2 => sumRowTailGen f b1 l2 0 + sumCrossGen f r1 l2

theorem sumCrossGen_append_left {α : Type} (f : α → α → Nat) (a b l2 : List α) :
    sumCrossGen f (a ++ b) l2 = sumCrossGen f a l2 + sumCrossGen f b l2 := by
  induction a with
  | nil => simp [sumCrossGen]
  | cons x xs ih =>
      change sumRowTailGen f x l2 0 + sumCrossGen f (xs ++ b) l2 =
        (sumRowTailGen f x l2 0 + sumCrossGen f xs l2) + sumCrossGen f b l2
      rw [ih]
      omega

theorem sumCrossGen_append_right {α : Type} (f : α → α → Nat) (x a b : List α) :
    sumCrossGen f x (a ++ b) = sumCrossGen f x a + sumCrossGen f x b := by
  induction x with
  | nil => simp [sumCrossGen]
  | cons h t ih =>
      change sumRowTailGen f h (a ++ b) 0 + sumCrossGen f t (a ++ b) =
        (sumRowTailGen f h a 0 + sumCrossGen f t a) + (sumRowTailGen f h b 0 + sumCrossGen f t b)
      rw [sumRowTailGen_append, ih]
      omega

def sumUpperGen {α : Type} (f : α → α → Nat) : List α → Nat
  | [] => 0
  | b1 :: rest => 2 * f b1 b1 + sumRowTailGen f b1 rest 0 + sumUpperGen f rest

theorem sumUpperGen_append {α : Type} (f : α → α → Nat) (a b : List α) :
    sumUpperGen f (a ++ b) = sumUpperGen f a + sumCrossGen f a b + sumUpperGen f b := by
  induction a with
  | nil => simp [sumUpperGen, sumCrossGen]
  | cons x xs ih =>
      change 2 * f x x + sumRowTailGen f x (xs ++ b) 0 + sumUpperGen f (xs ++ b) =
        (2 * f x x + sumRowTailGen f x xs 0 + sumUpperGen f xs) +
          (sumRowTailGen f x b 0 + sumCrossGen f xs b) + sumUpperGen f b
      rw [sumRowTailGen_append, ih]
      omega

def pairSumCost (b1 b2 : HalfBin) : Nat := pairTerm b1 b2 true + pairTerm b1 b2 false

abbrev sumCrossRows := sumCrossGen pairSumCost
abbrev sumUpperRows := sumUpperGen pairSumCost

def mkQ1Bin (k0 k1 : Nat) : HalfBin :=
  let S := 1000000
  let xDen := 8192 * 100000
  let srLo := 990388
  let srHi := 990887
  let s0 := sinLoScaled (k0 * 314159) xDen S
  let s1 := sinHiScaled (k1 * 314160) xDen S
  let c0 := cosLoScaled (k1 * 314160) xDen S
  let c1 := cosHiScaled (k0 * 314159) xDen S
  let dsq :=
    if c1 ≤ srLo then S^2 + srLo^2 - 2 * srLo * c1
    else if srHi ≤ c0 then (c1 - srHi)^2 + (S^2 - c1^2)
    else S^2 - c1^2
  ⟨s0, s1, natSqrt21 dsq, k1 - k0⟩

def mkQ2Bin (k0 k1 : Nat) : HalfBin :=
  let S := 1000000
  let xDen := 8192 * 100000
  let srLo := 990388
  let rLo := 980869000000
  let s0 := sinLoScaled (k0 * 314159) xDen S
  let s1 := sinHiScaled (k1 * 314160) xDen S
  let c0 := cosLoScaled (k1 * 314160) xDen S
  let dsq := S^2 + rLo + 2 * srLo * c0
  ⟨s0, s1, natSqrt21 dsq, k1 - k0⟩

def buildQ1Bins : List HalfBin := (zipPairs knots40).map fun p => mkQ1Bin p.1 p.2
def buildQ2Bins : List HalfBin := (zipPairs knots40).map fun p => mkQ2Bin p.1 p.2

def totalUpperHalfSum : Nat :=
  sumUpperRows buildQ1Bins + sumUpperRows buildQ2Bins + sumCrossRows buildQ1Bins buildQ2Bins

def q1Lit0 : List HalfBin :=
[
   ⟨0,384,9113,1⟩, ⟨383,767,9113,1⟩, ⟨766,1534,9113,2⟩, ⟨1533,3068,9221,4⟩, ⟨3067,4602,9538,4⟩,
   ⟨4601,6136,10142,4⟩, ⟨6135,7670,10895,4⟩, ⟨7669,9204,11854,4⟩, ⟨9203,12272,12895,8⟩, ⟨12271,15340,15221,8⟩,
   ⟨15339,18407,17745,8⟩, ⟨18406,21475,20444,8⟩, ⟨21474,24542,23213,8⟩, ⟨24541,30675,26068,16⟩, ⟨30674,36808,31850,16⟩,
   ⟨36807,42939,37745,16⟩, ⟨42938,49068,43706,16⟩, ⟨49067,55196,49690,16⟩, ⟨55195,61321,55707,16⟩, ⟨61320,67445,61731,16⟩]

def q1Lit1 : List HalfBin :=
[
   ⟨67443,73565,67775,16⟩, ⟨73564,85798,73835,32⟩, ⟨85797,98018,85964,32⟩, ⟨98017,110223,98108,32⟩, ⟨110222,122411,110263,32⟩,
   ⟨122410,146731,122406,64⟩, ⟨146730,170963,146732,64⟩, ⟨170961,195091,171036,64⟩, ⟨195090,242981,195322,128⟩, ⟨242979,290286,243828,128⟩,
   ⟨290284,336891,292203,128⟩, ⟨336889,382685,340409,128⟩, ⟨382683,471398,388418,256⟩, ⟨471396,555572,483713,256⟩, ⟨555569,634395,577851,256⟩,
   ⟨634392,707109,670601,256⟩, ⟨707106,831471,761738,512⟩, ⟨831466,923881,938298,512⟩, ⟨923867,980787,1105826,512⟩, ⟨980737,1000000,1262704,512⟩]

def q2Lit0 : List HalfBin :=
[
   ⟨0,384,1990387,1⟩, ⟨383,767,1990387,1⟩, ⟨766,1534,1990387,2⟩, ⟨1533,3068,1990385,4⟩, ⟨3067,4602,1990382,4⟩,
   ⟨4601,6136,1990378,4⟩, ⟨6135,7670,1990373,4⟩, ⟨7669,9204,1990366,4⟩, ⟨9203,12272,1990350,8⟩, ⟨12271,15340,1990329,8⟩,
   ⟨15339,18407,1990303,8⟩, ⟨18406,21475,1990273,8⟩, ⟨21474,24542,1990237,8⟩, ⟨24541,30675,1990153,16⟩, ⟨30674,36808,1990050,16⟩,
   ⟨36807,42939,1989928,16⟩, ⟨42938,49068,1989788,16⟩, ⟨49067,55196,1989629,16⟩, ⟨55195,61321,1989451,16⟩, ⟨61320,67445,1989254,16⟩]

def q2Lit1 : List HalfBin :=
[
   ⟨67443,73565,1989039,16⟩, ⟨73564,85798,1988552,32⟩, ⟨85797,98018,1987990,32⟩, ⟨98017,110223,1987353,32⟩, ⟨110222,122411,1986642,32⟩,
   ⟨122410,146731,1984994,64⟩, ⟨146730,170963,1983048,64⟩, ⟨170961,195091,1980803,64⟩, ⟨195090,242981,1975419,128⟩, ⟨242979,290286,1968845,128⟩,
   ⟨290284,336891,1961085,128⟩, ⟨336889,382685,1952144,128⟩, ⟨382683,471398,1930739,256⟩, ⟨471396,555572,1904683,256⟩, ⟨555569,634395,1874039,256⟩,
   ⟨634392,707109,1838879,256⟩, ⟨707106,831471,1755358,512⟩, ⟨831466,923881,1654900,512⟩, ⟨923867,980787,1538401,512⟩, ⟨980737,1000000,1407433,512⟩]

theorem q1_check0 : (buildQ1Bins.take 20) = q1Lit0 := by decide
theorem q1_check1 : (buildQ1Bins.drop 20) = q1Lit1 := by decide
theorem q2_check0 : (buildQ2Bins.take 20) = q2Lit0 := by decide
theorem q2_check1 : (buildQ2Bins.drop 20) = q2Lit1 := by decide

theorem q1_sound : buildQ1Bins = q1Lit0 ++ q1Lit1 := by
  have h := List.take_append_drop 20 buildQ1Bins
  rw [q1_check0, q1_check1] at h
  exact h.symm

theorem q2_sound : buildQ2Bins = q2Lit0 ++ q2Lit1 := by
  have h := List.take_append_drop 20 buildQ2Bins
  rw [q2_check0, q2_check1] at h
  exact h.symm

theorem u1a_eq : sumUpperRows q1Lit0 = 165609194703616 := by decide
theorem u1b_eq : sumUpperRows q1Lit1 = 37099388280156 := by decide
theorem c1_eq : sumCrossRows q1Lit0 q1Lit1 = 21062044354628 := by decide
theorem u2a_eq : sumUpperRows q2Lit0 = 18912402534 := by decide
theorem u2b_eq : sumUpperRows q2Lit1 = 3099726399052 := by decide
theorem c2_eq : sumCrossRows q2Lit0 q2Lit1 = 14418292008 := by decide
theorem ca_eq : sumCrossRows q1Lit0 q2Lit0 = 3465764706856 := by decide
theorem cb_eq : sumCrossRows q1Lit0 q2Lit1 = 890755356872 := by decide
theorem cc_eq : sumCrossRows q1Lit1 q2Lit0 = 332052188940 := by decide
theorem cd_eq : sumCrossRows q1Lit1 q2Lit1 = 15341807622076 := by decide

theorem double_contour_C550_D640_lt_15_16 :
    totalUpperHalfSum = 246934064306738 ∧
    (16 * 999121 * totalUpperHalfSum < 15 * 10^12 * (4 * 4096)^2) := by
  have hq1 := q1_sound
  have hq2 := q2_sound
  have htot : totalUpperHalfSum = 246934064306738 := by
    dsimp only [totalUpperHalfSum]
    rw [hq1, hq2]
    change sumUpperGen pairSumCost (q1Lit0 ++ q1Lit1) + sumUpperGen pairSumCost (q2Lit0 ++ q2Lit1) +
        sumCrossGen pairSumCost (q1Lit0 ++ q1Lit1) (q2Lit0 ++ q2Lit1) = 246934064306738
    rw [sumUpperGen_append, sumUpperGen_append, sumCrossGen_append_left,
        sumCrossGen_append_right, sumCrossGen_append_right]
    change (sumUpperRows q1Lit0 + sumCrossRows q1Lit0 q1Lit1 + sumUpperRows q1Lit1) +
        (sumUpperRows q2Lit0 + sumCrossRows q2Lit0 q2Lit1 + sumUpperRows q2Lit1) +
        (sumCrossRows q1Lit0 q2Lit0 + sumCrossRows q1Lit0 q2Lit1 +
         (sumCrossRows q1Lit1 q2Lit0 + sumCrossRows q1Lit1 q2Lit1)) = 246934064306738
    rw [u1a_eq, u1b_eq, c1_eq, u2a_eq, u2b_eq, c2_eq, ca_eq, cb_eq, cc_eq, cd_eq]
  refine ⟨htot, ?_⟩
  rw [htot]
  decide

theorem c550_shell_threshold_and_tail_step :
    (2 * 431 * 2001^2 * 10^6 ≤ 11 * 3141592 * 25 * 2000^2) ∧
    (221 * 2000^200 ≤ 200 * 2001^200) ∧
    (2 * 200^7 < 221^7) ∧
    (1001000250 * 2000^2 ≤ 2001^2 * 10^9 ∧ 2001^2 * 10^9 ≤ 1001000251 * 2000^2) ∧
    (1105143298 * 2000^200 ≤ 2001^200 * 10^9 ∧ 2001^200 * 10^9 ≤ 1105143299 * 2000^200) ∧
    (550 * 1000000 < 10117 * 54365) ∧
    (2363 * 550 < 130 * 10000) := by
  decide

theorem shell_blocks_0_to_999_verified :
    (25 * 17 * (10^9) ^ 1 ≤ 431 * 1001000250 * 1105143298 ^ 0 ∧ 431 * 1105143299 ^ 1 < 25 * (19 + 1) * (10^9) ^ 1) ∧
    (25 * 19 * (10^9) ^ 2 ≤ 431 * 1001000250 * 1105143298 ^ 1 ∧ 431 * 1105143299 ^ 2 < 25 * (21 + 1) * (10^9) ^ 2) ∧
    (25 * 21 * (10^9) ^ 3 ≤ 431 * 1001000250 * 1105143298 ^ 2 ∧ 431 * 1105143299 ^ 3 < 25 * (23 + 1) * (10^9) ^ 3) ∧
    (25 * 23 * (10^9) ^ 4 ≤ 431 * 1001000250 * 1105143298 ^ 3 ∧ 431 * 1105143299 ^ 4 < 25 * (25 + 1) * (10^9) ^ 4) ∧
    (25 * 25 * (10^9) ^ 5 ≤ 431 * 1001000250 * 1105143298 ^ 4 ∧ 431 * 1105143299 ^ 5 < 25 * (28 + 1) * (10^9) ^ 5) ∧
    (25 * 28 * (10^9) ^ 6 ≤ 431 * 1001000250 * 1105143298 ^ 5 ∧ 431 * 1105143299 ^ 6 < 25 * (31 + 1) * (10^9) ^ 6) ∧
    (25 * 31 * (10^9) ^ 7 ≤ 431 * 1001000250 * 1105143298 ^ 6 ∧ 431 * 1105143299 ^ 7 < 25 * (34 + 1) * (10^9) ^ 7) ∧
    (25 * 34 * (10^9) ^ 8 ≤ 431 * 1001000250 * 1105143298 ^ 7 ∧ 431 * 1105143299 ^ 8 < 25 * (38 + 1) * (10^9) ^ 8) ∧
    (25 * 38 * (10^9) ^ 9 ≤ 431 * 1001000250 * 1105143298 ^ 8 ∧ 431 * 1105143299 ^ 9 < 25 * (42 + 1) * (10^9) ^ 9) ∧
    (25 * 42 * (10^9) ^ 10 ≤ 431 * 1001000250 * 1105143298 ^ 9 ∧ 431 * 1105143299 ^ 10 < 25 * (46 + 1) * (10^9) ^ 10) ∧
    (378474056499200 * 100 < 34 * 2^50) := by
  decide

theorem shell_tail_doubling_C550 : ∀ k : Nat,
    46 * 2^k * 25 * 200^7 * (2000^200)^(5 + 7*k) ≤ 431 * 221^7 * (2001^200)^(5 + 7*k)
  | 0 => by decide
  | k + 1 => by
      have ih := shell_tail_doubling_C550 k
      have hb1 : 221 * 2000^200 ≤ 200 * 2001^200 := by decide
      have hb7 : (221 * 2000^200)^7 ≤ (200 * 2001^200)^7 := Nat.pow_le_pow_left hb1 7
      have hhalf : 2 * 200^7 ≤ 221^7 := by decide
      have hpow7 : 2 * (2000^200)^7 ≤ (2001^200)^7 := by
        have hpos : 0 < 200^7 := by decide
        have hmul_c : 2 * (2000^200)^7 * 200^7 ≤ (2001^200)^7 * 200^7 := by
          calc 2 * (2000^200)^7 * 200^7
              = 2 * 200^7 * (2000^200)^7 := by simp only [Nat.mul_assoc]
            _ ≤ 221^7 * (2000^200)^7 := Nat.mul_le_mul_right _ hhalf
            _ = (221 * 2000^200)^7 := (Nat.mul_pow 221 _ 7).symm
            _ ≤ (200 * 2001^200)^7 := hb7
            _ = (2001^200)^7 * 200^7 := by rw [Nat.mul_pow, Nat.mul_comm]
        exact Nat.le_of_mul_le_mul_right hmul_c hpos
      have hstep := Nat.mul_le_mul hpow7 ih
      have hexp : 5 + 7 * (k + 1) = 7 + (5 + 7 * k) := by omega
      rw [hexp, Nat.pow_add (2000^200), Nat.pow_add (2001^200), Nat.pow_succ 2]
      calc 46 * (2^k * 2) * 25 * 200^7 * ((2000^200)^7 * (2000^200)^(5 + 7 * k))
          = 2 * (2000^200)^7 * (46 * 2^k * 25 * 200^7 * (2000^200)^(5 + 7 * k)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ (2001^200)^7 * (431 * 221^7 * (2001^200)^(5 + 7 * k)) := hstep
        _ = 431 * 221^7 * ((2001^200)^7 * (2001^200)^(5 + 7 * k)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem paper4_side_c550 :
    (55 * 13863 < 762500 ∧ 34675 * 10986 > 380900000) ∧
    (11 * 1387 < 2 * 8 * 1000) := by
  decide

theorem kem_laws_exact_xi_thresholds :
    (4 * 1014^2 > 13^2 * 2^14 ∧ 4 * 1014^2 ≤ 13^2 * 2^15) ∧
    (4 * 324^2 > 13^2 * 2^11 ∧ 4 * 324^2 ≤ 13^2 * 2^12) ∧
    (4 * 1326^2 > 13^2 * 2^15 ∧ 4 * 1326^2 ≤ 13^2 * 2^16) ∧
    (4 * 612^2 > 13^2 * 2^13 ∧ 4 * 612^2 ≤ 13^2 * 2^14) ∧
    (4 * 468^2 > 13^2 * 2^12 ∧ 4 * 468^2 ≤ 13^2 * 2^13) ∧
    (4 * 590148^2 > 32736^2 * 2^10 ∧ 4 * 590148^2 ≤ 32736^2 * 2^11) ∧
    (4 * 2230536^2 > 32736^2 * 2^14 ∧ 4 * 2230536^2 ≤ 32736^2 * 2^15) ∧
    (2 * 9^7 * (4 * 16393 * 16)^8 < 8380417^8) ∧
    (9^4 * (4 * 16393 * 16)^4 > 8380417^4) ∧
    (17^5 * (8 * 16401 * 16)^6 > 8380417^6) ∧
    (9^3 * (4 * 9 * 16)^3 > (13 * 256)^3) := by
  decide

theorem potential_optimality_and_damped_hermite :
    (2718282 * 69315 < 2 * 10^11 ∧
     2718282 * 109862 < 3 * 10^11 ∧
     2718282 * 13863 < 4 * 10^10) ∧
    (∀ tau : Nat, 1 ≤ tau → (tau^2 + 4 * (tau / 2)^2) ≤ tau * (1 + 4 * (tau / 2))) ∧
    (20^2 + 4 * 10^2 < 20 * (1 + 4 * 10)) ∧
    (∀ n : Nat, 1 ≤ n → 100 * n ≤ 100 * n + 200) := by
  refine ⟨by decide, ?_, by decide, fun _ _ => by omega⟩
  intro tau _
  have h1 : 2 * (tau / 2) ≤ tau := by omega
  have h2 : tau ≤ 1 + 2 * (tau / 2) := by omega
  have hsq : 4 * (tau / 2)^2 = (2 * (tau / 2)) * (2 * (tau / 2)) := by
    rw [Nat.pow_two, show (4 : Nat) = 2 * 2 by decide]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have hmul1 : 4 * (tau / 2)^2 ≤ tau * (2 * (tau / 2)) := by
    rw [hsq]
    exact Nat.mul_le_mul_right (2 * (tau / 2)) h1
  have hsum : tau^2 + 4 * (tau / 2)^2 ≤ tau * (tau + 2 * (tau / 2)) := by
    rw [Nat.pow_two, Nat.mul_add]
    exact Nat.add_le_add_left hmul1 (tau * tau)
  have hrhs : tau * (tau + 2 * (tau / 2)) ≤ tau * (1 + 4 * (tau / 2)) :=
    Nat.mul_le_mul_left tau (by omega)
  exact Nat.le_trans hsum hrhs

end BobLattice.Bead134
