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

set_option maxRecDepth 50000 in
/-- The witness has no independent 8-set: the pruned clique search over the complement
(the accepted R(3,7) pattern — the brute-force `decide` over all 2 220 075 eight-element
subsets blew the kernel's recursion limit). -/
theorem W_indepSetFree8 : W.IndepSetFree 8 := by
  intro t ht
  have hcl : (Wᶜ).IsNClique 8 t := by
    rw [SimpleGraph.isNClique_compl]
    exact ht
  exact exclude_search (Wᶜ) 8 (by rfl) t hcl

/-! ### The Erdos-Szekeres recursion (for the nonemptiness of the Ramsey set) -/

/-- If `v` has fewer than `a` neighbours in a graph on `a + b` vertices, then at least `b`
vertices are non-neighbours of `v` (excluding `v` itself). -/
theorem nonneighbors_ge {n a b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (hba : a + b = n) (hge : ¬ a ≤ (G.neighborFinset v).card) :
    b ≤ ((G.neighborFinset v)ᶜ \ {v}).card := by
  classical
  have hlt : (G.neighborFinset v).card < a := by omega
  have hcompl : ((G.neighborFinset v)ᶜ).card = n - (G.neighborFinset v).card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hmem : v ∈ (G.neighborFinset v)ᶜ := by
    refine Finset.mem_compl.mpr ?_
    intro h
    exact (G.loopless.irrefl v) ((SimpleGraph.mem_neighborFinset G v v).mp h)
  have hsd : ((G.neighborFinset v)ᶜ \ {v}).card = ((G.neighborFinset v)ᶜ).card - 1 := by
    rw [Finset.card_sdiff]
    have h1 : {v} ∩ (G.neighborFinset v)ᶜ = {v} := by
      simp [Finset.mem_inter, hmem]
    rw [h1, Finset.card_singleton]
  have hfin : ((G.neighborFinset v)ᶜ \ {v}).card = n - (G.neighborFinset v).card - 1 := by
    rw [hsd, hcompl]
  have hsplit : n = (G.neighborFinset v).card + ((G.neighborFinset v)ᶜ).card := by
    have hd : Disjoint (G.neighborFinset v) ((G.neighborFinset v)ᶜ) := disjoint_compl_right
    have hu : (G.neighborFinset v ∪ (G.neighborFinset v)ᶜ) = Finset.univ := by ext x; simp
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
  omega

/-- The Erdos-Szekeres recursion step. -/
theorem IsGraphRamsey_add (a b k l : ℕ) (hpos : 0 < a + b) (hk : 0 < k) (hl : 0 < l)
    (h1 : RamseyNumbers.IsGraphRamsey a (k - 1) l)
    (h2 : RamseyNumbers.IsGraphRamsey b k (l - 1)) :
    RamseyNumbers.IsGraphRamsey (a + b) k l := by
  classical
  rintro G ⟨hGk, hGcl⟩
  obtain ⟨v⟩ : Nonempty (Fin (a + b)) := ⟨⟨0, hpos⟩⟩
  by_cases hge : a ≤ (G.neighborFinset v).card
  · -- Case 1: v has at least a neighbours; embed Fin a into N(v).
    obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin a)
      (s := G.neighborFinset v) (by simpa using hge)
    have hv : ∀ i : Fin a, G.Adj v (e i) := fun i =>
      (G.mem_neighborFinset v (e i)).mp (he ⟨i, rfl⟩)
    have hcomp := h1 (G.comap e)
    by_cases hc1 : (G.comap e).CliqueFree (k - 1)
    · -- The complement of the comap has an l-clique; its image is an l-clique of Gᶜ.
      have hc2 : ¬ ((G.comap e)ᶜ).CliqueFree l := fun hc => hcomp ⟨hc1, hc⟩
      obtain ⟨t, ht⟩ := not_forall.mp hc2
      have ht : ((G.comap e)ᶜ).IsNClique l t := not_not.mp ht
      have himg : (t.image e).card = l := by
        rw [Finset.card_image_of_injOn e.injective.injOn]
        exact ht.card_eq
      refine hGcl _ ⟨?_, himg⟩
      intro x hx y hy hxy
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
      have hxy0 : x0 ≠ y0 := fun h => hxy (by rw [h])
      exact ⟨fun h => hxy0 (e.injective h), (ht.isClique hx0 hy0 hxy0).2⟩
    · -- The comap has a (k-1)-clique; add v (v is adjacent to all of them).
      obtain ⟨t, ht⟩ := not_forall.mp hc1
      have ht : (G.comap e).IsNClique (k - 1) t := not_not.mp ht
      have himg : (t.image e).card = k - 1 := by
        rw [Finset.card_image_of_injOn e.injective.injOn]
        exact ht.card_eq
      have hvnot : v ∉ t.image e := by
        intro hmem
        obtain ⟨x0, hx0, hxv⟩ := Finset.mem_image.mp hmem
        have h' := hv x0
        rw [hxv] at h'
        exact (G.loopless.irrefl v) h'
      have hcard : (insert v (t.image e)).card = k := by
        rw [Finset.card_insert_of_notMem hvnot, himg]
        omega
      refine hGk _ ⟨?_, hcard⟩
      intro x hx y hy hxy
      have hxe : x = v ∨ x ∈ t.image e := Finset.mem_insert.mp hx
      have hye : y = v ∨ y ∈ t.image e := Finset.mem_insert.mp hy
      rcases hxe with hxe | hx2
      · rw [hxe]
        rcases hye with hye | hy2
        · exact absurd (hxe.trans hye.symm) hxy
        · obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy2
          exact hv y0
      · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx2
        rcases hye with hye | hy2
        · rw [hye]
          exact (G.adj_comm (e x0) v).mpr (hv x0)
        · obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy2
          have hxy0 : x0 ≠ y0 := fun h => hxy (by rw [h])
          exact ht.isClique hx0 hy0 hxy0
  · -- Case 2: v has fewer than a neighbours, so at least b non-neighbours (excl. v).
    have hba : a + b = a + b := rfl
    obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin b)
      (s := (G.neighborFinset v)ᶜ \ {v}) (by
        simpa using nonneighbors_ge G v hba hge)
    have hv : ∀ i : Fin b, ¬ G.Adj v (e i) ∧ e i ≠ v := fun i => by
      obtain ⟨h1', h2'⟩ := Finset.mem_sdiff.mp (he ⟨i, rfl⟩)
      exact ⟨(G.mem_neighborFinset v (e i)).not.mp (Finset.mem_compl.mp h1'),
        Finset.mem_singleton.not.mp h2'⟩
    have hvadj : ∀ y0 : Fin b, Gᶜ.Adj v (e y0) := fun y0 => by
      obtain ⟨h1', h2'⟩ := hv y0
      exact ⟨Ne.symm h2', h1'⟩
    have hcomp := h2 (G.comap e)
    by_cases hc1 : (G.comap e).CliqueFree k
    · -- The complement of the comap has an (l-1)-clique; add v (v is non-adjacent to all).
      have hc2 : ¬ ((G.comap e)ᶜ).CliqueFree (l - 1) := fun hc => hcomp ⟨hc1, hc⟩
      obtain ⟨t, ht⟩ := not_forall.mp hc2
      have ht : ((G.comap e)ᶜ).IsNClique (l - 1) t := not_not.mp ht
      have himg : (t.image e).card = l - 1 := by
        rw [Finset.card_image_of_injOn e.injective.injOn]
        exact ht.card_eq
      have hvnot : v ∉ t.image e := by
        intro hmem
        obtain ⟨x0, hx0, hxv⟩ := Finset.mem_image.mp hmem
        exact (hv x0).2 hxv
      have hcard : (insert v (t.image e)).card = l := by
        rw [Finset.card_insert_of_notMem hvnot, himg]
        omega
      refine hGcl _ ⟨?_, hcard⟩
      intro x hx y hy hxy
      have hxe : x = v ∨ x ∈ t.image e := Finset.mem_insert.mp hx
      have hye : y = v ∨ y ∈ t.image e := Finset.mem_insert.mp hy
      rcases hxe with hxe | hx2
      · rw [hxe]
        rcases hye with hye | hy2
        · exact absurd (hxe.trans hye.symm) hxy
        · obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy2
          exact hvadj y0
      · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx2
        rcases hye with hye | hy2
        · rw [hye]
          exact (Gᶜ.adj_comm (e x0) v).mpr (hvadj x0)
        · obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy2
          have hxy0 : x0 ≠ y0 := fun h => hxy (by rw [h])
          exact ⟨fun h => hxy0 (e.injective h), (ht.isClique hx0 hy0 hxy0).2⟩
    · -- The comap has a k-clique; its image is a k-clique of G.
      obtain ⟨t, ht⟩ := not_forall.mp hc1
      have ht : (G.comap e).IsNClique k t := not_not.mp ht
      have himg : (t.image e).card = k := by
        rw [Finset.card_image_of_injOn e.injective.injOn]
        exact ht.card_eq
      refine hGk _ ⟨?_, himg⟩
      intro x hx y hy hxy
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
      have hxy0 : x0 ≠ y0 := fun h => hxy (by rw [h])
      exact ht.isClique hx0 hy0 hxy0

/-- `R(2, l) = l`: every graph on `l` vertices has an edge or its complement is complete. -/
theorem IsGraphRamsey_2_l (l : ℕ) (hl : 0 < l) : RamseyNumbers.IsGraphRamsey l 2 l := by
  classical
  intro G ⟨hGk, hGcl⟩
  have hnoedge : ∀ x y : Fin l, ¬ G.Adj x y := by
    intro x y hadj
    have hxy : x ≠ y := hadj.ne
    have hxny : x ∉ ({y} : Finset (Fin l)) := Finset.notMem_singleton.mpr hxy
    have h2 : G.IsNClique 2 (insert x {y}) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.isClique_iff]
        intro a ha b hb hab
        have ha' : a ∈ (insert x {y} : Finset (Fin l)) := Finset.mem_coe.mp ha
        have hb' : b ∈ (insert x {y} : Finset (Fin l)) := Finset.mem_coe.mp hb
        rcases Finset.mem_insert.mp ha' with rfl | h'a
        · rcases Finset.mem_insert.mp hb' with rfl | h'b
          · exact absurd rfl hab
          · rcases Finset.mem_singleton.mp h'b with rfl
            exact hadj
        · rcases Finset.mem_singleton.mp h'a with rfl
          rcases Finset.mem_insert.mp hb' with rfl | h'b
          · exact hadj.symm
          · rcases Finset.mem_singleton.mp h'b with rfl
            exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem hxny, Finset.card_singleton]
    exact hGk (insert x {y}) h2
  have huniv : Gᶜ.IsNClique l (Finset.univ : Finset (Fin l)) := by
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.isClique_iff]
      exact fun a _ b _ hab => ⟨hab, hnoedge a b⟩
    · exact Finset.card_univ.trans (Fintype.card_fin l)
  exact hGcl Finset.univ huniv

/-- `R(3, 1) = 1`: a single vertex is a 1-clique of the complement. -/
theorem IsGraphRamsey_3_1 : RamseyNumbers.IsGraphRamsey 1 3 1 := by
  intro G ⟨hGk, hGcl⟩
  have h1 : Gᶜ.IsNClique 1 ({0} : Finset (Fin 1)) := by
    rw [SimpleGraph.isNClique_singleton]
  exact hGcl {0} h1

/-- The Erdos-Szekeres chain: `R(3, 8) <= 36`, so `IsGraphRamsey 36 3 8` holds and the Ramsey
set for `(3, 8)` is nonempty. -/
theorem IsGraphRamsey_36_3_8 : RamseyNumbers.IsGraphRamsey 36 3 8 :=
  IsGraphRamsey_add 8 28 3 8 (by omega) (by omega) (by omega) (IsGraphRamsey_2_l 8 (by omega))
    (IsGraphRamsey_add 7 21 3 7 (by omega) (by omega) (by omega) (IsGraphRamsey_2_l 7 (by omega))
      (IsGraphRamsey_add 6 15 3 6 (by omega) (by omega) (by omega) (IsGraphRamsey_2_l 6 (by omega))
        (IsGraphRamsey_add 5 10 3 5 (by omega) (by omega) (by omega) (IsGraphRamsey_2_l 5 (by omega))
          (IsGraphRamsey_add 4 6 3 4 (by omega) (by omega) (by omega) (IsGraphRamsey_2_l 4 (by omega))
            (IsGraphRamsey_add 3 3 3 3 (by omega) (by omega) (by omega) (IsGraphRamsey_2_l 3 (by omega))
              (IsGraphRamsey_add 2 1 3 2 (by omega) (by omega) (by omega) (IsGraphRamsey_2_l 2 (by omega))
                IsGraphRamsey_3_1))))))

/-- H1: the lower bound, concluded from the witness. -/
theorem H1_witness : SimpleGraph.classicalRamsey 3 8 ≥ 28 := by
  rw [RamseyNumbers.classicalRamsey_eq_sInf]
  have hne : {n : ℕ | RamseyNumbers.IsGraphRamsey n 3 8}.Nonempty :=
    ⟨36, IsGraphRamsey_36_3_8⟩
  apply le_csInf hne
  intro n hn
  by_contra hlt
  have hn27 : n ≤ 27 := by omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Fin 27) (by
    rw [Fintype.card_fin, Fintype.card_fin]; exact hn27)
  have hG3 : (W.comap f).CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap f W).isContained
      W_cliqueFree3
  have hG8 : ((W.comap f)ᶜ).CliqueFree 8 := by
    have emb : (W.comap f) ↪g W := SimpleGraph.Embedding.comap f W
    have embc : ((W.comap f)ᶜ) ↪g (Wᶜ) :=
      (SimpleGraph.Embedding.complEquiv (G := W.comap f) (H := W)).toFun emb
    exact SimpleGraph.CliqueFree.comap embc.isContained
      ((SimpleGraph.cliqueFree_compl W).mpr W_indepSetFree8)
  exact hn _ ⟨hG3, hG8⟩

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R1

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R1.H1 :=
  OMA.R_RamseyNumbers_ramsey_number_three_eight_R1.H1_witness

#print axioms OMA.solution
