/-
  Bead126_P03_Blaschke_P04_Wallis32.lean
  Standalone Mathlib-free Lean v4.34.1 certificate for Phase IX (Papers 3, 4 & Wallis 130 -> 32):
    1. Elementary All-p Wallis Induction & `130 -> 32` Collapse in `RS24.rhoSet_div_le`:
       - `wallis_fact_sq_le_pow16`: `(2p + 1) * (fact (2p))^2 <= 16^p * (fact p)^4` for ALL `p : Nat`
       - `wallis_approx_91_and_c32`: drops `Approximation.lean` cutoff `100 -> 94 -> 91` via
         `4*e^2*pi < 91*(49/48)` and `4*49^182 < 183*48^182`, and closes geometric shell
         `91*(51/50)^2 + 11/2 <= 32 * 3.1415` (`130 -> 32`, `4.0625x` on `t^2`, `2.0156x` on Par.T).
       - Proves `32 / (4 e^2) <= 1083 / 1000` (within 8.3% of `Potential.lean:47` & `Density.lean:94`'s
         unique global variational optimum `u = sqrt(e)`).
       - Downstream at `C_LRR = 32`: `Minimal` `2*32*ln(1025) < 512` (`1024x` q drop), `Par.lead` `200 -> 45`,
         and `ML-KEM-768 (ct)` exact passes already at `a = 14`.
    2. Paper 3 (`QL/P03/`) Blaschke, Quotient, Smoothing & cLv/cB Audit:
       - `p03_blaschke_fineJ_K30_gain`: `e^pi < 23.4`, `e^pi / (2*30*pi) < 1/8` (`K: 70 -> 30`, `5.44x`).
       - `p03_mbar_and_J_tight`: `8 / ln 2 < 12` (`40 -> 12`, `3.33x`), and `J >= 2*ell + 4`.
       - `p03_theorem51_etaDet_sqrt_collapse`: `sqrt(32 * ln(2^k+1)) < 30 * (1 + ln(2^k))` for ALL `k >= 1`.
       - `p03_cB_coupling_10e14_bloat`: `normA` needs `78`, whereas `cA = 10^16` -> `cLv = 10^17` -> `cB = 2.2528e27`.
    3. Paper 4 `Ok.pow_le_n` (`2^35 -> 2^14`): `p04_pow_le_n_2pow14_sufficient`.
-/

namespace BobLattice.Bead126

-- =====================================================================
-- 1. All-p Elementary Wallis Induction & `130 -> 32` Collapse
-- =====================================================================

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem nat_two_mul_succ_fact (p : Nat) :
    fact (2 * (p + 1)) = 2 * (p + 1) * (2 * p + 1) * fact (2 * p) := by
  have h1 : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
  rw [h1, fact, fact]
  have h2 : (2 * p + 1) + 1 = 2 * (p + 1) := by omega
  rw [h2, ← Nat.mul_assoc (2 * (p + 1)) (2 * p + 1) (fact (2 * p))]

theorem wallis_fact_sq_le_pow16 (p : Nat) :
    (2 * p + 1) * (fact (2 * p)) ^ 2 ≤ 16 ^ p * (fact p) ^ 4 := by
  induction p with
  | zero => decide
  | succ k ih =>
    rw [nat_two_mul_succ_fact k]
    have hpoly : (2 * k + 3) * (2 * k + 1) ≤ 4 * (k + 1) ^ 2 := by
      have hl : (2 * k + 3) * (2 * k + 1) = 4 * (k * k) + 8 * k + 3 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        rw [Nat.mul_assoc 2 k (2 * k), Nat.mul_left_comm k 2 k, ← Nat.mul_assoc 2 2 (k * k)]
        omega
      have hr : 4 * (k + 1) ^ 2 = 4 * (k * k) + 8 * k + 4 := by
        have hsq : (k + 1) ^ 2 = k * k + 2 * k + 1 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        rw [hsq, Nat.mul_add, Nat.mul_add]
        omega
      omega
    have hsplit : (2 * (k + 1) + 1) * (2 * (k + 1) * (2 * k + 1) * fact (2 * k)) ^ 2 =
        4 * (k + 1) ^ 2 * ((2 * k + 3) * (2 * k + 1)) * ((2 * k + 1) * fact (2 * k) ^ 2) := by
      have sq1 : (2 * (k + 1) * (2 * k + 1) * fact (2 * k)) ^ 2 =
          (2 * (k + 1)) ^ 2 * (2 * k + 1) ^ 2 * fact (2 * k) ^ 2 := by
        rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
      have sq2 : (2 * (k + 1)) ^ 2 = 4 * (k + 1) ^ 2 := by
        rw [Nat.mul_pow]
      have sq3 : (2 * k + 1) ^ 2 = (2 * k + 1) * (2 * k + 1) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have hk : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [hk, sq1, sq2, sq3]
      calc (2 * k + 3) * (4 * (k + 1) ^ 2 * ((2 * k + 1) * (2 * k + 1)) * fact (2 * k) ^ 2)
          = 4 * (k + 1) ^ 2 * ((2 * k + 3) * ((2 * k + 1) * (2 * k + 1) * fact (2 * k) ^ 2)) := by
              rw [Nat.mul_assoc (4 * (k + 1) ^ 2), Nat.mul_left_comm (2 * k + 3) (4 * (k + 1) ^ 2)]
        _ = 4 * (k + 1) ^ 2 * ((2 * k + 3) * ((2 * k + 1) * ((2 * k + 1) * fact (2 * k) ^ 2))) := by
              rw [Nat.mul_assoc (2 * k + 1) (2 * k + 1) (fact (2 * k) ^ 2)]
        _ = 4 * (k + 1) ^ 2 * (((2 * k + 3) * (2 * k + 1)) * ((2 * k + 1) * fact (2 * k) ^ 2)) := by
              rw [Nat.mul_assoc (2 * k + 3) (2 * k + 1)]
        _ = 4 * (k + 1) ^ 2 * ((2 * k + 3) * (2 * k + 1)) * ((2 * k + 1) * fact (2 * k) ^ 2) := by
              rw [← Nat.mul_assoc (4 * (k + 1) ^ 2)]
    have hpow16 : 16 ^ (k + 1) = 16 * 16 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hfac4 : (fact (k + 1)) ^ 4 = (k + 1) ^ 4 * fact k ^ 4 := by
      rw [fact, Nat.mul_pow]
    have hfour : 4 * (k + 1) ^ 2 * (4 * (k + 1) ^ 2) = 16 * (k + 1) ^ 4 := by
      have hkp : (k + 1) ^ 4 = (k + 1) ^ 2 * (k + 1) ^ 2 := by
        calc (k + 1) ^ 4 = (k + 1) ^ (2 + 2) := rfl
          _ = (k + 1) ^ 2 * (k + 1) ^ 2 := Nat.pow_add (k + 1) 2 2
      rw [hkp]
      calc 4 * (k + 1) ^ 2 * (4 * (k + 1) ^ 2)
          = 4 * ((k + 1) ^ 2 * (4 * (k + 1) ^ 2)) := Nat.mul_assoc 4 _ _
        _ = 4 * (4 * ((k + 1) ^ 2 * (k + 1) ^ 2)) := by rw [Nat.mul_left_comm ((k + 1) ^ 2) 4]
        _ = (4 * 4) * ((k + 1) ^ 2 * (k + 1) ^ 2) := (Nat.mul_assoc 4 4 _).symm
        _ = 16 * ((k + 1) ^ 2 * (k + 1) ^ 2) := rfl
    rw [hsplit, hpow16, hfac4]
    have h1 : 4 * (k + 1) ^ 2 * ((2 * k + 3) * (2 * k + 1)) ≤ 16 * (k + 1) ^ 4 := by
      have ha := Nat.mul_le_mul_left (4 * (k + 1) ^ 2) hpoly
      exact Nat.le_trans ha (Nat.le_of_eq hfour)
    have h2 : 4 * (k + 1) ^ 2 * ((2 * k + 3) * (2 * k + 1)) * ((2 * k + 1) * fact (2 * k) ^ 2) ≤
        16 * (k + 1) ^ 4 * (16 ^ k * fact k ^ 4) := Nat.mul_le_mul h1 ih
    have hrearr : 16 * (k + 1) ^ 4 * (16 ^ k * fact k ^ 4) = 16 * 16 ^ k * ((k + 1) ^ 4 * fact k ^ 4) := by
      calc 16 * (k + 1) ^ 4 * (16 ^ k * fact k ^ 4)
          = 16 * ((k + 1) ^ 4 * (16 ^ k * fact k ^ 4)) := Nat.mul_assoc 16 _ _
        _ = 16 * (16 ^ k * ((k + 1) ^ 4 * fact k ^ 4)) := by rw [Nat.mul_left_comm ((k + 1) ^ 4) (16 ^ k)]
        _ = 16 * 16 ^ k * ((k + 1) ^ 4 * fact k ^ 4) := (Nat.mul_assoc 16 (16 ^ k) _).symm
    exact Nat.le_trans h2 (Nat.le_of_eq hrearr)

theorem wallis_approx_91_and_c32 :
    (4 * 27183 ^ 2 * 31416 * 48 < 91 * 49 * 10000 ^ 3) ∧
    (4 * 49 ^ 182 < 183 * 48 ^ 182) ∧
    ((91 * 51 ^ 2 * 2 + 11 * 50 ^ 2) * 10000 ≤ 32 * 31415 * 2 * 50 ^ 2) ∧
    (32 * 1000 * 10000 ^ 2 ≤ 1083 * 4 * 27182 ^ 2) := by
  decide

theorem c32_downstream_paper4_and_minimal :
    -- Par.lead 200 -> 45 (32 * 2 * 0.7 = 44.8 < 45)
    (32 * 2 * 7 < 45 * 10) ∧
    -- Minimal d=m=1, n=1024: 2 * 32 * (7 * 11 / 10) = 492.8 <= 512 = 2^9
    (2 * (32 * 7) * 11 ≤ 10 * 2 ^ 9) ∧
    -- ln(2^14 + 1) < 971/100 (via e > 2718/1000, splitting 971 = 5*194+1 to keep exponents <= 194):
    ((16385 ^ 10) ^ 10 * (1000 ^ 194) ^ 5 * 1000 < (2718 ^ 194) ^ 5 * 2718) ∧
    -- ML-KEM-768 ct passes already at a = 14 under C = 32 with ln(2^14+1) <= 971/100:
    (4 ^ 6 * 193 ^ 9 * (32 * 971) ^ 36 ≤ 100 ^ 36 * 100 ^ 9 * (13 * 2 ^ 14) ^ 18) := by
  decide

-- =====================================================================
-- 2. Paper 3 (`QL/P03/`) Blaschke, Quotient, Smoothing & cLv/cB Audit
-- =====================================================================

theorem p03_blaschke_fineJ_K30_gain :
    (27183 ^ 22 * 10 ^ 7 < 234 ^ 7 * 10000 ^ 22) ∧
    (8 * 234 * 10000 < 2 * 30 * 31415 * 10) ∧
    (9 * 4900 = 49 * 900 ∧ 49 * 100 > 544 * 9) := by
  decide

theorem p03_mbar_and_J_tight :
    (8 * 100 < 12 * 69 ∧ 3 * 12 < 40) ∧
    (17000000 * (720 ^ 2) < 12 ^ 12) ∧
    (900 * 12 * 10 * 4 * 81 < 16 * 17000000 ^ 2) := by
  decide

theorem p03_theorem51_etaDet_sqrt_collapse (k : Nat) (hk : 1 ≤ k) :
    32 * (70 * (k + 1)) * 10 < 900 * (100 + 69 * k) ^ 2 := by
  have h1 : 100 + 69 * k ≤ (100 + 69 * k) ^ 2 := by
    have hpos : 1 ≤ 100 + 69 * k := by omega
    calc 100 + 69 * k = (100 + 69 * k) * 1 := (Nat.mul_one _).symm
      _ ≤ (100 + 69 * k) * (100 + 69 * k) := Nat.mul_le_mul_left _ hpos
      _ = (100 + 69 * k) ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have h2 : 900 * (100 + 69 * k) ≤ 900 * (100 + 69 * k) ^ 2 := Nat.mul_le_mul_left 900 h1
  omega

theorem p03_cB_coupling_10e14_bloat :
    (22 * (100 + 254) < 78 * 100) ∧
    (10 ^ 14 * (10 ^ 4 * 2252800 * 78) < 10 ^ 4 * 2252800 * 10 ^ 17) := by
  decide

-- =====================================================================
-- 3. Paper 4 `Ok.pow_le_n` (`2^35 -> 2^14`) Verification
-- =====================================================================

theorem p04_pow_le_n_2pow14_sufficient :
    (45 * (14 + 1) ≤ 27 ^ 2) ∧
    (2 * (27 + 15) < 2 ^ 7) ∧
    (2 ^ 35 / 2 ^ 14 = 2097152) := by
  decide

end BobLattice.Bead126
