import Mathlib

/-!
# Clearing denominators in a two-term reciprocal sum
The question notes that the root problem can be reduced to a polynomial
problem by multiplying denominators. This is the case of two terms and p = 1,
away from the two poles.

Source: https://mathoverflow.net/questions/120545
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_120545

theorem main : ∀ a b c d u v x : ℝ, a+b*x ≠ 0 → c+d*x ≠ 0 →
    (u/(a+b*x) + v/(c+d*x) = 0 ↔ u*(c+d*x)+v*(a+b*x) = 0) := by
  intro a b c d u v x h1 h2
  have h3 : (a + b * x) * (c + d * x) ≠ 0 := mul_ne_zero h1 h2
  constructor
  · intro h
    have h4 : (u / (a + b * x) + v / (c + d * x)) * ((a + b * x) * (c + d * x)) = 0 := by
      rw [h, mul_zero]
    rw [div_add_div _ _ h1 h2] at h4
    simp only [div_mul_eq_mul_div, div_eq_zero_iff, h3, or_false] at h4
    rwa [add_mul, add_mul] at h4
  · intro h
    have h4 : (u * (c + d * x) + v * (a + b * x)) * ((a + b * x) * (c + d * x)) = 0 := by
      rw [h, mul_zero]
    rw [add_mul, add_mul] at h4
    rw [div_add_div _ _ h1 h2]
    simp only [div_mul_eq_mul_div, div_eq_zero_iff, h3, or_false]
    exact h4

end OMA.S_mo_120545
