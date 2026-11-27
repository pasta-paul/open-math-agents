import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1

-- Step Erdos137.erdos_137.variants.multiple_powerful_factors.R1.H1: hypothesis H1 of reduction Erdos137.erdos_137.variants.multiple_powerful_factors.R1
-- Credit: @pasta-paul
-- H1 := ∀ a : ℕ, 0 < a → ∀ᶠ b in Filter.atTop, ∀ t : ℕ, b ≤ t → t + b / a ≤ b ^ 2 →     ∃ x p : ℕ, t < x ∧ x ≤ t + b / a ∧ b < p ∧ p.Prime ∧ p ∣ x  /-- Above the square threshold, find a single term with a large prime factor of multiplicity one in an interval of length a fixed fraction of b. Under abc, Theorem 1' of A. Granville, On the scarcity of powerful binomial coefficients (1999), gives this for the binomial coefficient with top t + b/a and bottom b/a. The logarithm of the product of primes at most b is O(b), whereas Granville's lower bound has logarithm at least a constant times (b/a) log b for each fixed positive a and all sufficiently large b. -/

theorem OMA.solution : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1.H1 := by
  sorry

