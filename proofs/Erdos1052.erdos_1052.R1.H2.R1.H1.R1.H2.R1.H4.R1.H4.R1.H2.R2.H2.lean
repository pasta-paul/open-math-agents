import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R2
-- Credit: @pasta-paul
-- H2 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →     z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →     (n.factorization z % 64 = 0 ∧ (z ∈ ({11, 17, 19, 23, 41, 53, 257} : Finset ℕ) → n.factorization z % 256 = 0)) →     padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →     padicValNat 2 n % 4 = 2 →     padicValNat 2 n ≤ A  -- H3: z = 257, a = 8 mod 16, and 256 divides the repeated exponent.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2.H2 := by
  sorry

