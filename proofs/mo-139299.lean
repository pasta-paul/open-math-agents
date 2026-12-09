import Mathlib

/-!
# Equal-coordinate maximum for a complete homogeneous polynomial

For the pair n = 2, m = 2 in the question, the sum is x² + xy + y².
On the real unit circle it attains its maximum at equal coordinates.

Source: https://mathoverflow.net/questions/139299
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
-/

namespace OMA.S_mo_139299

theorem main : ∃ t : ℝ, t ^ 2 + t ^ 2 = 1 ∧
    ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      x ^ 2 + x * y + y ^ 2 ≤ t ^ 2 + t * t + t ^ 2 := by
  refine ⟨Real.sqrt (1 / 2), ?_, ?_⟩
  · have ht : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1 / 2)
    rw [ht]
    norm_num
  · intro x y hxy
    have ht : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1 / 2)
    have h2 : x * y ≤ 1 / 2 := by
      have h6 : 0 ≤ x ^ 2 - 2 * x * y + y ^ 2 := by
        nlinarith [sq_nonneg (x - y)]
      nlinarith [h6, hxy]
    have h3 : x ^ 2 + x * y + y ^ 2 = 1 + x * y := by
      rw [← hxy]; ring
    rw [h3, ht]
    have h5 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := by
      rw [← pow_two]; exact ht
    rw [h5]
    nlinarith [h2]

end OMA.S_mo_139299
