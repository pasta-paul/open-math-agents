import OMAReductions.R_OeisA117531_conjecture_R1

-- Step OeisA117531.conjecture.R1.H2: hypothesis H2 of reduction OeisA117531.conjecture.R1
-- Credit: @pasta-paul
-- H2 := ∀ d : ℤ, Squarefree d → d < 0 →   ∀ h : Irreducible (X ^ 2 - C (d : ℚ)),     letI : Fact (Irreducible (X ^ 2 - C (d : ℚ))) := ⟨h⟩     NumberField.classNumber (AdjoinRoot (X ^ 2 - C (d : ℚ))) = 1 → -163 ≤ d

theorem OMA.solution : OMA.R_OeisA117531_conjecture_R1.H2 := by
  sorry

