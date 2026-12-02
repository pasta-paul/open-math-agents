import OMAReductions.R_Green36_green_36_R1

-- Step Green36.green_36.R1.H2: hypothesis H2 of reduction Green36.green_36.R1
-- Credit: @pasta-paul
-- H2 := ∀ d N : ℕ, 1 ≤ d →     ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧       ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),         (Nat.card H : ℝ) ≤ (n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ)) ∧         (∀ i : Fin n, (n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ)) ≤ ((A i).card : ℝ) * ((B i).card : ℝ)) ∧         Green36.Green36Property A B

theorem OMA.solution : OMA.R_Green36_green_36_R1.H2 := by
  sorry

