import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2.R3
-- Credit: @pasta-paul
-- H3 := ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →     (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →     ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧       (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧       ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → p ≤ M * (t + 1) - 1 → ∀ i ≤ k,         p ∣ M * (t + 1) - 1 - i →         ∃ r : ℕ, p ≤ 2 * ((M * (t + 1) - 1) / p ^ r % p)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R3.H3 := by
  sorry

