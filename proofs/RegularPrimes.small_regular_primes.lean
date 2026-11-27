import FormalConjectures.Wikipedia.RegularPrimes

-- Problem: Infinite Regular Primes - small regular primes
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/RegularPrimes.lean:56 (declaration RegularPrimes.small_regular_primes)
-- Credit: @pasta-paul (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open NumberField
open scoped NumberField

theorem OMA.solution : type_of% @RegularPrimes.small_regular_primes := by
  sorry
