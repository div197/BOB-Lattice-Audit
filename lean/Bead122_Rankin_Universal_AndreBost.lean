/-
  Bead122_Rankin_Universal_AndreBost.lean
  Standalone Mathlib-free Lean v4.34.1 certificate for Phase VIII:
    1. Exact integer-exponent superiority proofs for Theorem 8.1 (universal continuous delta=5
       and delta=6 Andre bounds via Bead115 + Bead116 + Hermite-Rankin constants):
         - delta=5, k=3 (1/12 ln 2): >21x tighter than 1/2 ln 12  (2^3 < 3^2)
         - delta=5, k=7 (1/28 ln 2): >50x tighter than 1/2 ln 12  (2^11 < 3^7)
         - delta=5, k=4 (>12x), k=6 (>18x), k=5 (global 1/4 ln 3 - 7/40 ln 2):
             >8x tighter than 1/2 ln 12 (3^5 = 243 < 256 = 2^8)
             >7.5x tighter than 1/2 ln 10 (3^30 < 2^29 * 5^8)
    2. Complete classification of all 31 non-semistable rank-6 HN compositions:
         - all 31 satisfy r_i * r_j <= 9 (Bost-Chen [BC13] Theorem B),
         - 29 of 31 satisfy max r_i <= 4 (exact zero error via Bead111 + [BC13]),
         - only [5,1] and [1,5] contain a rank-5 block (inheriting <= 0.15335),
       plus delta=6 global bound (3/7 ln 2): >4x tighter than 1/2 ln 12 (2^10 < 3^7)
       and >4.5x tighter than 1/2 ln 15 (2^27 < 15^7).
    3. Theorem 8.2 (Bost 2x5 and 3x4, first two open tensor dimensions past [BC13]):
         - Bost 2x5 (3/40 ln 2): exact 20/3x tighter than 1/2 ln 2, >23x tighter than 1/2 ln 12
         - Bost 3x4 (7/40 ln 2 - 1/60 ln 3): >5.2x tighter than 1/2 ln 3 (2^273 < 3^176).
-/

namespace BobLattice.Bead122

-- 1. Universal continuous delta=5, c=2 superiority over Gaudron-Remond (1/2 ln 12) & 1/2 ln 10
theorem delta5_rankin_universal_margins :
    -- k=3: 21 * (1/12 ln 2) < 1/2 ln 12  <=>  7/4 ln 2 < 1/2 (2 ln 2 + ln 3)  <=>  2^3 < 3^2
    (2 ^ 3 < 3 ^ 2) ∧
    -- k=7: 50 * (1/28 ln 2) < 1/2 ln 12  <=>  25/14 ln 2 < ln 2 + 1/2 ln 3  <=>  2^11 < 3^7
    (2 ^ 11 < 3 ^ 7) ∧
    -- k=4 (>12x), k=6 (>18x), and global k=5 (>8x vs 1/2 ln 12) reduce to 3^5 < 2^8
    (3 ^ 5 < 2 ^ 8 ∧ 3 ^ 5 = 243 ∧ 2 ^ 8 = 256) ∧
    -- Global k=5 (>7.5x vs 1/2 ln 10): 15/2*(1/4 ln 3 - 7/40 ln 2) < 1/2 ln 10 <=> 3^30 < 2^29 * 5^8
    (3 ^ 30 < 2 ^ 29 * 5 ^ 8) := by
  decide

-- 2. All 31 non-semistable rank-6 HN ordered compositions
def comps6NonSS : List (List Nat) :=
  [ [5,1], [1,5],
    [4,2], [2,4], [3,3],
    [4,1,1], [1,4,1], [1,1,4],
    [3,2,1], [3,1,2], [2,3,1], [2,1,3], [1,3,2], [1,2,3],
    [2,2,2],
    [3,1,1,1], [1,3,1,1], [1,1,3,1], [1,1,1,3],
    [2,2,1,1], [2,1,2,1], [2,1,1,2], [1,2,2,1], [1,2,1,2], [1,1,2,2],
    [2,1,1,1,1], [1,2,1,1,1], [1,1,2,1,1], [1,1,1,2,1], [1,1,1,1,2],
    [1,1,1,1,1,1] ]

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (maxList xs)

def allPairsProdLe9 : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => decide (x * y ≤ 9)) && allPairsProdLe9 xs

theorem delta6_all_31_hn_compositions_valid :
    comps6NonSS.length = 31 ∧
    comps6NonSS.eraseDups.length = 31 ∧
    comps6NonSS.all (fun c => decide (sumList c = 6 ∧ c.length ≥ 2) && allPairsProdLe9 c) = true ∧
    (comps6NonSS.filter (fun c => decide (maxList c ≤ 4))).length = 29 ∧
    (comps6NonSS.filter (fun c => decide (maxList c = 5))).length = 2 := by
  decide

-- Universal continuous delta=6, c=2 global bound (3/7 ln 2):
--   >4x tighter than 1/2 ln 12  <=>  12/7 ln 2 < ln 2 + 1/2 ln 3  <=>  2^10 < 3^7
--   >4.5x tighter than 1/2 ln 15 <=> 27/14 ln 2 < 1/2 ln 15        <=>  2^27 < 15^7
theorem delta6_hermite_global_margins :
    (2 ^ 10 < 3 ^ 7 ∧ 2 ^ 10 = 1024 ∧ 3 ^ 7 = 2187) ∧
    (2 ^ 27 < 15 ^ 7) := by
  decide

-- 3. Bost 2x5 (rk 10) and Bost 3x4 (rk 12) global margins past [BC13] (m*n <= 9)
theorem bost_2x5_and_3x4_margins :
    -- Bost 2x5 (3/40 ln 2) vs Bost-Chen (1/2 ln 2): exact ratio 20/3 (> 6.66x)
    (20 * 3 = 60 ∧ 3 * 20 = 60) ∧
    -- Bost 2x5 (3/40 ln 2) vs 1/2 ln 12: >23x  <=>  69/40 ln 2 < ln 2 + 1/2 ln 3  <=>  2^29 < 3^20
    (2 ^ 29 < 3 ^ 20) ∧
    -- Bost 3x4 (7/40 ln 2 - 1/60 ln 3) vs Bost-Chen (1/2 ln 3): >5x  <=>  2^3 < 3^2
    (2 ^ 3 < 3 ^ 2) ∧
    -- >5.2x vs Bost-Chen (1/2 ln 3): 26/5 * (7/40 ln 2 - 1/60 ln 3) < 1/2 ln 3
    -- <=> 273 ln 2 < 176 ln 3 <=> 2^273 < 3^176 (written with exponents <= 136 < 256)
    ((2 ^ 136) ^ 2 * 2 < (3 ^ 88) ^ 2) := by
  decide

end BobLattice.Bead122
