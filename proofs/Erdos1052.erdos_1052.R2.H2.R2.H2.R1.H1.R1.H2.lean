import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1
-- Credit: @pasta-paul
-- H2 := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →     ∀ M : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,       let b := 2^a*c       let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)       5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →       (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →       u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →       ∀ q ∈ S, q ∣ 2^a+1 →       (∀ ell : ℕ, ell.Prime → ell ∣ a/(orderOf (2 : ZMod q)/2) → ell ≤ M) →       ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →         p*r ∣ 1+q → min p r ≤ B

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1.H2 := by
  sorry

