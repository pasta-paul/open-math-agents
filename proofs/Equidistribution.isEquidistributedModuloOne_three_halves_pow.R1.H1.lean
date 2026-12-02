import OMAReductions.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1

-- Step Equidistribution.isEquidistributedModuloOne_three_halves_pow.R1.H1: hypothesis H1 of reduction Equidistribution.isEquidistributedModuloOne_three_halves_pow.R1
-- Credit: @pasta-paul
-- H1 := ∀ h : ℕ, 0 < h → ¬ 2 ∣ h → ¬ 3 ∣ h →     Tendsto       (fun N : ℕ =>         (∑ m ∈ Finset.range N,           Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))) /           (N : ℂ))       atTop (𝓝 0)

theorem OMA.solution : OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1.H1 := by
  sorry

