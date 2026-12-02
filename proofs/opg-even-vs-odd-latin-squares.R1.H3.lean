import OMAReductions.R_opg_even_vs_odd_latin_squares_R1

-- Step opg-even-vs-odd-latin-squares.R1.H3: hypothesis H3 of reduction opg-even-vs-odd-latin-squares.R1
-- Credit: @pasta-paul
-- H3 := ∀ m : ℕ, Even (m+1) → ¬ m.Prime → ¬ (m+2).Prime →   let R := {L : LatinSquare (m+1) // (∀ j, L.val 0 j = j) ∧ ∀ i, L.val i 0 = i}   Nat.card {L : R // sign L.val = 1} ≠ Nat.card {L : R // sign L.val = -1}

theorem OMA.solution : OMA.R_opg_even_vs_odd_latin_squares_R1.H3 := by
  sorry

