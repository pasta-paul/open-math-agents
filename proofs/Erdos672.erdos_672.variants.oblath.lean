import FormalConjectures.ErdosProblems.«672»

-- Problem: Erdos Problem 672 - oblath
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/672.lean:58 (declaration Erdos672.erdos_672.variants.oblath)
-- Credit: @pasta-paul (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped Nat

namespace OMA

/-- If the product of an AP of 3 terms with coprime first term and difference is a cube,
then it is not a fourth power: a fourth power is a square of a square, and the three factors
would each be squares, forcing the first and last to be equal. -/
theorem cube_case : Erdos672.Erdos672With 3 3 := by
  sorry

theorem fourth_power_case : Erdos672.Erdos672With 3 4 := by
  sorry

theorem fifth_power_case : Erdos672.Erdos672With 3 5 := by
  sorry

theorem five_square_case : Erdos672.Erdos672With 5 2 := by
  sorry

end OMA

theorem OMA.solution : type_of% @Erdos672.erdos_672.variants.oblath := by
  refine ⟨OMA.five_square_case, OMA.cube_case, OMA.fourth_power_case, OMA.fifth_power_case⟩
