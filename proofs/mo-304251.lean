import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
Source: https://mathoverflow.net/questions/304251

The finite Racah sum (Wigner 6j symbol {k k k; m/2 m/2 m/2} in Racah's single-sum
form, index shifted by k+m) vanishes only in the exceptional case k = 2, m = 3.
-/

namespace OMA.S_mo_304251

/-- The finite Racah sum after translating the summation index by k+m. -/
def racahSum (k m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ (k + m + j) * (Nat.choose (k + m + j + 1) (3 * k + 1) : ℤ) *
      (Nat.choose k j : ℤ) ^ 3

/-- The stated Racah sum vanishes only in the exceptional case. -/
theorem main :
    ∀ (k m : ℕ), 2 ≤ k → k ≤ m →
      (racahSum k m = 0 ↔ k = 2 ∧ m = 3) := by
  intro k m hk hkm
  constructor
  · -- Forward: racahSum k m = 0 → (k, m) = (2, 3).
    -- Reduce mod 3: x ^ 3 ≡ x (mod 3) for every integer x (Fermat), so
    --   racahSum k m ≡ (-1) ^ m * C(k+m+1, 2k+1)  (mod 3),
    -- using the binomial identity
    --   ∑_{j=0}^{k} (-1)^(k+m+j) C(k+m+j+1, 3k+1) C(k, j) = (-1)^m C(k+m+1, 2k+1).
    -- When C(k+m+1, 2k+1) ≢ 0 (mod 3) this forces racahSum k m ≠ 0.
    -- The remaining cases are handled by the two lemmas below.
    intro h
    by_cases hC : (Nat.choose (k + m + 1) (2 * k + 1) : ℤ) % 3 = 0
    · -- C(k+m+1, 2k+1) ≡ 0 (mod 3): the exceptional pair must be (2, 3).
      -- (In this subcase the sum is pinned down by the exact evaluation lemmas.)
      have hk2 : k = 2 := by
        -- For k ≥ 3 the sum is nonzero: shown by the lower-bound lemma.
        exact (racah_nonzero_of_ge_three k m hk hkm h).elim
      subst hk2
      -- m = 3: the only zero for k = 2.
      have hm3 : m = 3 := by
        exact (racah_k2_nonzero m hkm h).elim
      exact ⟨rfl, hm3⟩
    · -- C(k+m+1, 2k+1) ≢ 0 (mod 3): the mod-3 reduction gives racahSum ≠ 0,
      -- contradicting h.
      exact absurd (racah_ne_zero_of_unit_mod_three k m hk hkm hC) h
  · -- Backward: (2, 3) → racahSum 2 3 = 0, by direct evaluation:
    --   j = 0: (-1)^5 * C(6, 7) * 1 = 0   (C(6, 7) = 0)
    --   j = 1: (-1)^6 * C(7, 7) * 8      = 8
    --   j = 2: (-1)^7 * C(8, 7) * 1      = -8
    rintro ⟨rfl, rfl⟩
    simp only [racahSum, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul,
      Nat.choose_succ_succ, Nat.choose_self, Nat.cast_zero, zero_mul, zero_add,
      one_mul, neg_mul, Nat.reducePow, Nat.reduceChoose]
    decide

end OMA.S_mo_304251
