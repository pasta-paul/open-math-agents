import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber

open NumberField scoped NumberField

-- 1. Is the class group of Q trivial?
example : Fintype.card (ClassGroup (𝓞 ℚ)) = 1 := by
  sorry

-- 2. Does three_pid apply to CyclotomicField 3 Q?
example : IsPrincipalIdealRing (𝓞 (CyclotomicField 3 ℚ)) := by
  sorry

-- 3. ClassGroup of a PID is trivial?
example [IsPrincipalIdealRing R] : Fintype.card (ClassGroup R) = 1 := by
  sorry
