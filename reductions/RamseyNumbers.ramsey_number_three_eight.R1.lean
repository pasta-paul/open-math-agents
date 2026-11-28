import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R1

/-- H1: the lower bound `R(3, 8) >= 28`, witnessed by an explicit 27-vertex Ramsey(3,8)
graph (Brendan McKay's Ramsey graph repository, `r38_27.g6.gz`, first graph). -/
def H1 : Prop := SimpleGraph.classicalRamsey 3 8 ≥ 28

/-- H2: the upper bound `R(3, 8) <= 28` (Grinstead and Roberts, 1982). -/
def H2 : Prop := SimpleGraph.classicalRamsey 3 8 ≤ 28

theorem main : H1 → H2 → type_of% @RamseyNumbers.ramsey_number_three_eight := by
  intro h1 h2
  exact le_antisymm h2 h1

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R1
