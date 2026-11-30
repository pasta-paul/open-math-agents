import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber

open NumberField scoped NumberField

-- Test 1: class group of Q is trivial
example : Fintype.card (ClassGroup (𝓞 ℚ)) = 1 := by
  exact NumberField.classNumber_eq (K := ℚ)

-- Test 2: three_pid applies to CyclotomicField 3 Q
example : IsPrincipalIdealRing (𝓞 (CyclotomicField 3 ℚ)) := by
  exact NumberField.IsCyclotomicExtension.Rat.Three.three_pid

-- Test 3: class group of a PID is trivial
example : IsPrincipalIdealRing (𝓞 (CyclotomicField 3 ℚ)) →
    Fintype.card (ClassGroup (𝓞 (CyclotomicField 3 ℚ))) = 1 := by
  intro h
  sorry
