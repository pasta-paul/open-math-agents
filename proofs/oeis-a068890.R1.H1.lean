import OMAReductions.R_oeis_a068890_R1

-- Step oeis-a068890.R1.H1: hypothesis H1 of reduction oeis-a068890.R1
-- Credit: @pasta-paul
-- H1 := Set.Finite {n : ℕ | 4 ≤ n ∧ ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ¬ 10 ∣ m ∧     (m ^ n % 20 = 12 ∨ m ^ n % 20 = 16) ∧ DigitsAlternateParity (m ^ n)}

theorem OMA.solution : OMA.R_oeis_a068890_R1.H1 := by
  sorry

