import Mathlib

/-!
# Seymour's self-minor conjecture (countable case)

Source: https://www.openproblemgarden.org/op/seymours_self_minor_conjecture
Credit: the statement is the Open Problem Garden's countable form of Seymour's
conjecture ("every countably infinite graph is a proper minor of itself").

Oporowski (JGT 14(5), 1990) refuted the unrestricted form with an uncountable graph;
the countable case is the open problem. A branch-set model of `G` in itself is a
family `B : V → Set V` of pairwise disjoint nonempty connected subsets of `V` such
that every edge of `G` is realized by an edge of `G` between the corresponding branch
sets. The model is *proper* when it is not the identity model: either some vertex of
`G` lies in no branch set (the deletion alternative), or the induced vertex map
`V → V` is not injective (the contraction alternative).

Conventions: `IsSelfMinorModel G B` says `B` is a minor model of `G` in `G` itself;
`IsProperModel G B` says the model is proper (not the identity model).
-/

namespace OMA.S_opg_seymours_self_minor_conjecture

/-- `B` is a branch-set model of `G` as a minor of `G` itself: pairwise disjoint
nonempty connected branch sets, and every edge of `G` is realized by an edge of `G`
between the corresponding branch sets. -/
def IsSelfMinorModel {V : Type*} (G : SimpleGraph V) (B : V → Set V) : Prop :=
  (∀ v, (G.induce (B v)).Connected ∧ (B v).Nonempty) ∧
    (Pairwise fun i j => Disjoint (B i) (B j)) ∧
    (∀ u v, G.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y)

/-- The model is *proper*: it is not the identity model. Either some vertex of `G`
lies in no branch set (the deletion alternative), or the induced vertex map is not
injective (the contraction alternative). -/
def IsProperModel {V : Type*} (G : SimpleGraph V) (B : V → Set V) : Prop :=
  (∃ v : V, ∀ w : V, v ∉ B w) ∨
    (¬ ∃ f : V → V, (∀ w, f w ∈ B w) ∧ Function.Injective f)

/-- **Seymour's self-minor conjecture (countable case).** Every countably infinite
graph is a proper minor of itself. -/
theorem main : ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  sorry

end OMA.S_opg_seymours_self_minor_conjecture
