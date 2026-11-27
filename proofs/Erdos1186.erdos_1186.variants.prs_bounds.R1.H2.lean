import OMAReductions.R_Erdos1186_erdos_1186_variants_prs_bounds_R1

-- Step Erdos1186.erdos_1186.variants.prs_bounds.R1.H2: hypothesis H2 of reduction Erdos1186.erdos_1186.variants.prs_bounds.R1
-- Credit: @pasta-paul
-- H2 := ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (c : ℕ → Bool),     let X := ((Icc 1 n ×ˢ Icc 1 n).filter       (fun p => c p.1 ≠ c p.2 ∧ p.1 + 1 ≤ 2 * p.2 ∧ 2 * p.2 ≤ p.1 + n)).card     (X : ℝ) ≤ (4469 / 16384 : ℝ) * (n : ℝ) ^ 2 + C * n  /-- Count ordered progressions by their three mixed pairs, and bound oppositely colored endpoints of equal parity. -/

theorem OMA.solution : OMA.R_Erdos1186_erdos_1186_variants_prs_bounds_R1.H2 := by
  sorry

