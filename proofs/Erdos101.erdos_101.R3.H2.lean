import OMAReductions.R_Erdos101_erdos_101_R3

-- Step Erdos101.erdos_101.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3
-- Credit: @pasta-paul
-- H2 := ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →     NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →     (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,       a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧       p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →     s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard < T.card ^ 2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3.H2 := by
  sorry

