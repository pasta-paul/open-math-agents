import FormalConjectures.Wikipedia.RegularPrimes

open NumberField scoped NumberField

-- Explore: what is IsRegularPrime unfolded for p = 2?
-- IsRegularPrime p := p.Coprime (Fintype.card (ClassGroup (𝓞 (CyclotomicField p ℚ))))
#check @RegularPrimes.IsRegularPrime
#check @RegularPrimes.regularPrimes
#check @ClassGroup
#check @CyclotomicField
