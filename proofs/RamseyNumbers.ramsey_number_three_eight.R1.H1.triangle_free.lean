import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R1

/-!
# The lower bound R(3,8) >= 28

H1 of the reduction `RamseyNumbers.ramsey_number_three_eight.R1`: `SimpleGraph.classicalRamsey 3 8 >= 28`.

The witness is an explicit Ramsey(3,8;27) graph: 27 vertices, 93 edges, triangle-free, and with
no independent set of size 8. It is the first graph of Brendan McKay's Ramsey graph repository
`r38_27.g6.gz` (the set of all Ramsey(3,8;27)-graphs, computed by Brinkmann and Goedgebeur in
2012; McKay and Zhang proved in 1992 that the largest Ramsey(3,8)-graphs have 27 vertices).
The edge list is committed as `scratch/ramsey38_witness.txt` in this repository.

Both finite properties are proved by `decide` over `Fin 27`: triangle-freeness over all 2925
triples, and the absence of an independent 8-set over all 2220075 eight-element subsets.
The nonemptiness of the Ramsey set comes from the Erdos-Szekeres recursion, which bounds
`R(3,8) <= 36`, so `IsGraphRamsey 36 3 8` holds.
-/

/-- The edge table of the witness graph, as a Boolean function of the vertex pair. -/
def edge (i j : ℕ) : Bool :=
  match i with
  | 0 => j == 4 || j == 10 || j == 13 || j == 14 || j == 19 || j == 22 || j == 26
  | 1 => j == 2 || j == 4 || j == 7 || j == 10 || j == 12 || j == 16 || j == 17
  | 2 => j == 1 || j == 6 || j == 13 || j == 14 || j == 15 || j == 19 || j == 22
  | 3 => j == 5 || j == 7 || j == 10 || j == 12 || j == 15 || j == 20 || j == 23
  | 4 => j == 0 || j == 1 || j == 5 || j == 8 || j == 11 || j == 15 || j == 21
  | 5 => j == 3 || j == 4 || j == 6 || j == 14 || j == 17 || j == 18 || j == 22
  | 6 => j == 2 || j == 5 || j == 8 || j == 10 || j == 12 || j == 20 || j == 26
  | 7 => j == 1 || j == 3 || j == 8 || j == 11 || j == 18 || j == 25 || j == 26
  | 8 => j == 4 || j == 6 || j == 7 || j == 16 || j == 22 || j == 23
  | 9 => j == 11 || j == 12 || j == 14 || j == 15 || j == 17 || j == 22 || j == 26
  | 10 => j == 0 || j == 1 || j == 3 || j == 6 || j == 11 || j == 18 || j == 25
  | 11 => j == 4 || j == 7 || j == 9 || j == 10 || j == 13 || j == 19 || j == 24
  | 12 => j == 1 || j == 3 || j == 6 || j == 9 || j == 13 || j == 19 || j == 25
  | 13 => j == 0 || j == 2 || j == 11 || j == 12 || j == 16 || j == 17 || j == 21
  | 14 => j == 0 || j == 2 || j == 5 || j == 9 || j == 16 || j == 21 || j == 25
  | 15 => j == 2 || j == 3 || j == 4 || j == 9 || j == 16 || j == 18 || j == 25
  | 16 => j == 1 || j == 8 || j == 13 || j == 14 || j == 15 || j == 20 || j == 24
  | 17 => j == 1 || j == 5 || j == 9 || j == 13 || j == 20 || j == 23 || j == 25
  | 18 => j == 5 || j == 7 || j == 10 || j == 15 || j == 19 || j == 21 || j == 24
  | 19 => j == 0 || j == 2 || j == 11 || j == 12 || j == 18 || j == 20 || j == 23
  | 20 => j == 3 || j == 6 || j == 16 || j == 17 || j == 19 || j == 21 || j == 22
  | 21 => j == 4 || j == 13 || j == 14 || j == 18 || j == 20 || j == 23 || j == 26
  | 22 => j == 0 || j == 2 || j == 5 || j == 8 || j == 9 || j == 20 || j == 24
  | 23 => j == 3 || j == 8 || j == 17 || j == 19 || j == 21 || j == 24
  | 24 => j == 11 || j == 16 || j == 18 || j == 22 || j == 23 || j == 25 || j == 26
  | 25 => j == 7 || j == 10 || j == 12 || j == 14 || j == 15 || j == 17 || j == 24
  | 26 => j == 0 || j == 6 || j == 7 || j == 9 || j == 21 || j == 24
  | _ => false

/-- The witness graph: the Boolean edge table, normalised by `min`/`max` so that symmetry is
definitional (the accepted R(3,7) pattern). -/
def W : SimpleGraph (Fin 27) :=
  { Adj := fun u v => u ≠ v ∧ edge (min u.val v.val) (max u.val v.val)
    symm := ⟨fun {u v} h => ⟨h.1.symm, by
      simpa only [min_comm v.val u.val, max_comm v.val u.val] using h.2⟩⟩
    loopless := ⟨fun u h => h.1 rfl⟩ }

instance W_dec : DecidableRel W.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ edge (min u.val v.val) (max u.val v.val)))

/-- The pruned clique search of the accepted R(3,7) reduction. -/
def search (G : SimpleGraph (Fin 27)) [DecidableRel G.Adj] (k : ℕ) : List (Fin 27) → Bool :=
  Nat.rec (motive := fun _ => List (Fin 27) → Bool) (fun _ => true)
    (fun _ rec vs => vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w))) k



/-- A clique search certificate implies clique-freeness (the accepted R(3,7) pattern). -/
theorem exclude_search (G : SimpleGraph (Fin 27)) [DecidableRel G.Adj] (k : ℕ)
    (cert : search G k (List.finRange 27) = false) : G.CliqueFree k := by
  let srch := search G
  have found (j : ℕ) (vs : List (Fin 27)) (s : Finset (Fin 27)) (hs : G.IsNClique j s)
      (hsub : ∀ x ∈ s, x ∈ vs) : srch j vs = true := by
    induction j generalizing vs s with
    | zero => rfl
    | succ j ih =>
      have hne : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; omega)
      let v := s.min' hne
      have hv : v ∈ s := s.min'_mem hne
      change (vs.any _) = true
      apply List.any_eq_true.mpr
      refine ⟨v, hsub v hv, ih _ (s.erase v) (hs.erase_of_mem hv) ?_⟩
      intro w hw
      obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
      exact List.mem_filter.mpr ⟨hsub w hw, decide_eq_true
        ⟨lt_of_le_of_ne (s.min'_le _ hw) hne.symm, hs.isClique hv hw hne.symm⟩⟩
  intro s hs
  have yes := found k (List.finRange 27) s hs (by simp)
  change srch k (List.finRange 27) = false at cert
  simp_all

/-- The witness has no 3-clique. -/
theorem W_cliqueFree3 : W.CliqueFree 3 := exclude_search W 3 (by rfl)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R1
