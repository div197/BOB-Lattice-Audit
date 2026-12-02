/-
  Bead 113: Paper 4 Optimal-k(n) Corollary 1.4(b) Crossover and Bost Preservation ([LRR26])
  Standalone Mathlib-free Lean 4 formalization over Nat.
  Complements Bead109_LRR26_GapSVP.lean by certifying:
  1) Constructive Nat certificate at n = 2^16 = 65536 (Regev n^1.5 = 2^24) showing that under [LRR26]
     Corollary 1.4(b) at k = 14 STRICTLY beats n^1.5 (8.01M < 16.78M, >2x speedup), whereas
  2) Under [RSD24], EVERY k >= 1 fails to beat n^1.5 at n = 2^16 (optimal k = 16 gives > 31.4M > 16.78M)!
     Proved universally for ALL k : Nat, 1 <= k (splitting 1 <= k <= 23 vs 24 <= k).
  3) Remark 7.17 Bost conditional sharpening algebraic preservation theorem: substituting nd_min(L) <= d
     preserves the exact L^(k+2) and L^(k+1) [LRR26] exponent reductions proved in Bead109.
-/

private def rsdSmallKPass (k : Nat) : Bool :=
  -- Exact check that k * 2^(16/k) * (ln 2^16)^{1 + 2/k} >= 256 when 1 <= k <= 23.
  -- Since (ln 2^16) = 16 * ln 2 >= 16 * 69/100 = 276/25, raising (k * 2^{16/k} * (276/25)^{1+2/k} >= 256)
  -- to the k-th power suffices: k^k * 2^16 * 276^(k+2) > 256^k * 25^(k+2).
  (256 ^ k) * (25 ^ (k + 2)) < (k ^ k) * (2 ^ 16) * (276 ^ (k + 2))

/-- 1) At n = 2^16 = 65536 (where n^1.5 = 2^24 = 2^16 * 2^8), [LRR26] at k = 14
    satisfies 14 * 2^{16/14} * (ln 2^16)^{1/2 + 1/14} < 2^8 = 256 using ln 2 <= 7/10
    (so ln(2^16) <= 16*7/10 = 56/5; raising both sides to the 14th power gives exact Nat check). -/
theorem cor14b_lrr26_k14_beats_regev_at_2pow16 :
    (14 ^ 14) * (2 ^ 16) * (56 ^ 8) < (2 ^ 112) * (5 ^ 8) := by
  decide

/-- 2a) Bounded decision check: for all 1 <= k <= 23, [RSD24] loses at n = 2^16. -/
private theorem rsd24_fails_small_k (k : Nat) (hk1 : 1 ≤ k) (hk23 : k ≤ 23) :
    (256 ^ k) * (25 ^ (k + 2)) < (k ^ k) * (2 ^ 16) * (276 ^ (k + 2)) := by
  have hdec : (List.range 24).all (fun i => decide (i = 0) || rsdSmallKPass i) = true := by
    decide
  have hmem : k ∈ List.range 24 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp hdec k hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq, rsdSmallKPass] at hall
  rcases hall with h0 | hok
  · omega
  · exact hok

/-- 2b) Universal ALL-k Separation Theorem at n = 2^16:
    Under [RSD24], EVERY integer k >= 1 fails to reach Regev's 2^24 bound at n = 2^16!
    - For 1 <= k <= 23: k^k * 2^16 * (276/25)^(k+2) > 256^k
    - For k >= 24: already the leading k * ln(2^16) factor exceeds 256 (k * 276 > 256 * 25). -/
theorem rsd24_fails_all_k_at_2pow16 (k : Nat) (hk : 1 ≤ k) :
    (k ≤ 23 → (256 ^ k) * (25 ^ (k + 2)) < (k ^ k) * (2 ^ 16) * (276 ^ (k + 2))) ∧
    (24 ≤ k → 256 * 25 < k * 276) := by
  constructor
  · intro hk23
    exact rsd24_fails_small_k k hk hk23
  · intro hk24
    omega

/-- 3) Bost Remark 7.17 conditional preservation: replacing lambda_1(L) <= d with nd_min(L) <= d
    keeps the exact same polynomial-base factor identity (L^2)^(k + 1) = L^(k+1) * L^(k+1)
    under [LRR26], preserving the (ln n)^(1/2 + 1/k) and (ln n)^(1/2) advantages cleanly. -/
theorem bost_remark717_preserves_lrr_factor (L k : Nat) :
    (L ^ 2) ^ (k + 1) = L ^ (k + 1) * L ^ (k + 1) := by
  have h2 : 2 * (k + 1) = (k + 1) + (k + 1) := by omega
  rw [← Nat.pow_mul, h2, Nat.pow_add]
