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

/-- The neighbourhood list of each vertex of the witness graph, as a function of the vertex. -/
def N (i : Fin 27) : Finset (Fin 27) :=
  match i.val with
  | 0 => {4, 10, 13, 14, 19, 22, 26}
  | 1 => {2, 4, 7, 10, 12, 16, 17}
  | 2 => {1, 6, 13, 14, 15, 19, 22}
  | 3 => {5, 7, 10, 12, 15, 20, 23}
  | 4 => {0, 1, 5, 8, 11, 15, 21}
  | 5 => {3, 4, 6, 14, 17, 18, 22}
  | 6 => {2, 5, 8, 10, 12, 20, 26}
  | 7 => {1, 3, 8, 11, 18, 25, 26}
  | 8 => {4, 6, 7, 16, 22, 23}
  | 9 => {11, 12, 14, 15, 17, 22, 26}
  | 10 => {0, 1, 3, 6, 11, 18, 25}
  | 11 => {4, 7, 9, 10, 13, 19, 24}
  | 12 => {1, 3, 6, 9, 13, 19, 25}
  | 13 => {0, 2, 11, 12, 16, 17, 21}
  | 14 => {0, 2, 5, 9, 16, 21, 25}
  | 15 => {2, 3, 4, 9, 16, 18, 25}
  | 16 => {1, 8, 13, 14, 15, 20, 24}
  | 17 => {1, 5, 9, 13, 20, 23, 25}
  | 18 => {5, 7, 10, 15, 19, 21, 24}
  | 19 => {0, 2, 11, 12, 18, 20, 23}
  | 20 => {3, 6, 16, 17, 19, 21, 22}
  | 21 => {4, 13, 14, 18, 20, 23, 26}
  | 22 => {0, 2, 5, 8, 9, 20, 24}
  | 23 => {3, 8, 17, 19, 21, 24}
  | 24 => {11, 16, 18, 22, 23, 25, 26}
  | 25 => {7, 10, 12, 14, 15, 17, 24}
  | 26 => {0, 6, 7, 9, 21, 24}
  | _ => ∅

theorem N_symm : ∀ i j : Fin 27, i ≠ j → (j ∈ N i ↔ i ∈ N j) := by decide

/-- The witness graph: `Adj i j` iff `i ≠ j` and `j` is in the neighbourhood list of `i`. -/
def W : SimpleGraph (Fin 27) where
  Adj i j := i ≠ j ∧ j ∈ N i
  symm := ⟨fun i j h => ⟨Ne.symm h.1, (N_symm i j h.1).mp h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance W_dec : DecidableRel W.Adj := fun i j => by infer_instance

/-- The raw triangle-freeness, by `decide` over all 2925 triples. -/
theorem W_raw_trianglefree : ∀ i j k : Fin 27, ¬ (W.Adj i j ∧ W.Adj j k ∧ W.Adj i k) := by
  decide

/-- The raw absence of an independent 8-set, by `decide` over all 8-element subsets. -/
theorem W_raw_no_indep8 : ∀ s : Finset (Fin 27), s.card = 8 →
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ W.Adj a b := by
  set_option maxRecDepth 10000 in
  decide

/-- The witness has no 3-clique. -/
theorem W_cliqueFree3 : W.CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have h1 : W.Adj a b := ht.isClique (by simp) (by simp) hab
  have h2 : W.Adj b c := ht.isClique (by simp) (by simp) hac
  have h3 : W.Adj a c := ht.isClique (by simp) (by simp) hbc
  exact W_raw_trianglefree a b c ⟨h1, h2, h3⟩

/-- The witness has no independent 8-set. -/
theorem W_indepSetFree8 : W.IndepSetFree 8 := by
  intro t ht
  obtain ⟨a, ha, b, hb, hab, hadj⟩ := W_raw_no_indep8 t ht.card_eq
  exact ht.isIndepSet ha hb hab hadj

/-! ### The Erdos-Szekeres recursion (for the nonemptiness of the Ramsey set) -/

/-- An embedding of `Fin a` into the neighbours of `v`, when `v` has at least `a` neighbours. -/
theorem exists_embedding_neighbors {n a : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (hge : a ≤ (G.neighborFinset v).card) :
    ∃ e : Fin a ↪ Fin n, ∀ i, G.Adj v (e i) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin a)
      (β := {x : Fin n // x ∈ G.neighborFinset v}) (by
        rw [Fintype.card_fin, Fintype.card_coe]; exact hge)
  refine ⟨f.trans (Function.Embedding.subtype _), fun i => ?_⟩
  exact (SimpleGraph.mem_neighborFinset G v (f i).val).mp (f i).property

/-- An embedding of `Fin b` into the non-neighbours of `v` (excluding `v`), when there are at
least `b` of them. -/
theorem exists_embedding_nonneighbors {n b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (hge : b ≤ ((G.neighborFinset v)ᶜ \ {v}).card) :
    ∃ e : Fin b ↪ Fin n, ∀ i, ¬ G.Adj v (e i) ∧ e i ≠ v := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin b)
      (β := {x : Fin n // x ∈ (G.neighborFinset v)ᶜ \ {v}}) (by
        rw [Fintype.card_fin, Fintype.card_coe]; exact hge)
  refine ⟨f.trans (Function.Embedding.subtype _), fun i => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp (f i).property
  exact ⟨(SimpleGraph.mem_neighborFinset G v (f i).val).not.mp (Finset.mem_compl.mp h1),
    Finset.mem_singleton.not.mp h2⟩

/-- The Erdos-Szekeres recursion. -/
theorem IsGraphRamsey_add (a b k l : ℕ) (hpos : 0 < a + b)
    (h1 : RamseyNumbers.IsGraphRamsey a (k - 1) l)
    (h2 : RamseyNumbers.IsGraphRamsey b k (l - 1)) :
    RamseyNumbers.IsGraphRamsey (a + b) k l := by
  classical
  intro G
  by_contra hG
  obtain ⟨hGk, hGcl⟩ := hG
  obtain ⟨v⟩ : Nonempty (Fin (a + b)) := ⟨⟨0, hpos⟩⟩
  by_cases hge : a ≤ (G.neighborFinset v).card
  case pos =>
    obtain ⟨e, he⟩ := exists_embedding_neighbors G v hge
    have hcomp := h1 (G.comap e)
    by_cases hc1 : (G.comap e).CliqueFree (k - 1)
    case pos =>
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
      have hxy0 : x0 ≠ y0 := by
        intro h; exact hxy (by rw [h])
      exact ⟨fun h => hxy0 (e.injective h), (ht.isClique hx0 hy0 hxy0).2⟩
    case neg =>
      obtain ⟨t, ht⟩ := not_forall.mp hc1
      have ht : (G.comap e).IsNClique (k - 1) t := not_not.mp ht
      have himg : (t.image e).card = k - 1 := by
        rw [Finset.card_image_of_injOn e.injective.injOn]
        exact ht.card_eq
      have hvnot : v ∉ t.image e := by
        intro hmem
        obtain ⟨x0, hx0, hxv⟩ := Finset.mem_image.mp hmem
        have this := he x0
        rw [hxv] at this
        exact (G.loopless.irrefl v) this
      have hcard : (insert v (t.image e)).card = k := by
        rw [Finset.card_insert_of_notMem hvnot, himg]
        omega
      refine hGk _ ⟨?_, hcard⟩
      intro x hx y hy hxy
      by_cases hxv : x = v
      case pos =>
        subst hxv
        obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
        exact he y0
      case neg =>
        obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp (by
          by_contra hc
          rcases Finset.mem_insert.mp hx with h | h
          · exact hxy h.symm
          · exact hc h)
        obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp (by
          by_contra hc
          rcases Finset.mem_insert.mp hy with h | h
          · exact hxy h
          · exact hc h)
        have hxy0 : x0 ≠ y0 := by
          intro h; exact hxy (by rw [h])
        exact ht.isClique hx0 hy0 hxy0
  case neg =>
    have hb : b ≤ ((G.neighborFinset v)ᶜ \ {v}).card := by
      have hlt : (G.neighborFinset v).card < a := by omega
      have hcompl : ((G.neighborFinset v)ᶜ).card = (a + b) - (G.neighborFinset v).card := by
        rw [Finset.card_compl, Fintype.card_fin]
      have hmem : v ∈ (G.neighborFinset v)ᶜ := by
        refine Finset.mem_compl.mpr ?_
        intro h
        exact (SimpleGraph.mem_neighborFinset G v v).mp h (G.loopless.irrefl v)
      have hsd : ((G.neighborFinset v)ᶜ \ {v}).card =
          ((G.neighborFinset v)ᶜ).card - 1 := by
        rw [Finset.card_sdiff]
        have h1 : {v} ∩ (G.neighborFinset v)ᶜ = {v} := by
          simp [Finset.mem_inter, hmem]
        rw [h1, Finset.card_singleton]
      have hf : (G.neighborFinset v).card + 1 ≤ a := by omega
      have hfin : ((G.neighborFinset v)ᶜ \ {v}).card = a + b - (G.neighborFinset v).card - 1 := by
        rw [hsd, hcompl]
      omega
    obtain ⟨e, he⟩ := exists_embedding_nonneighbors G v hb
    have hcomp := h2 (G.comap e)
    by_cases hc1 : (G.comap e).CliqueFree k
    case pos =>
      have hc2 : ¬ ((G.comap e)ᶜ).CliqueFree (l - 1) := fun hc => hcomp ⟨hc1, hc⟩
      obtain ⟨t, ht⟩ := not_forall.mp hc2
      have ht : ((G.comap e)ᶜ).IsNClique (l - 1) t := not_not.mp ht
      have himg : (t.image e).card = l - 1 := by
        rw [Finset.card_image_of_injOn e.injective.injOn]
        exact ht.card_eq
      have hvnot : v ∉ t.image e := by
        intro hmem
        obtain ⟨x0, hx0, hxv⟩ := Finset.mem_image.mp hmem
        obtain ⟨h1', h2'⟩ := he x0
        rw [hxv] at h1'
        exact (G.loopless.irrefl v) h1'
      have hcard : (insert v (t.image e)).card = l := by
        rw [Finset.card_insert_of_notMem hvnot, himg]
        omega
      refine hGcl _ ⟨?_, hcard⟩
      intro x hx y hy hxy
      by_cases hxv : x = v
      case pos =>
        subst hxv
        obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨h1', h2'⟩ := he y0
        exact h1' rfl
      case neg =>
        obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp (by
          by_contra hc
          rcases Finset.mem_insert.mp hx with h | h
          · exact hxy h.symm
          · exact hc h)
        obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp (by
          by_contra hc
          rcases Finset.mem_insert.mp hy with h | h
          · exact hxy h
          · exact hc h)
        have hxy0 : x0 ≠ y0 := by
          intro h; exact hxy (by rw [h])
        exact ⟨fun h => hxy0 (e.injective h), (ht.isClique hx0 hy0 hxy0).2⟩
    case neg =>
      obtain ⟨t, ht⟩ := not_forall.mp hc1
      have ht : (G.comap e).IsNClique k t := not_not.mp ht
      have himg : (t.image e).card = k := by
        rw [Finset.card_image_of_injOn e.injective.injOn]
        exact ht.card_eq
      refine hGk _ ⟨?_, himg⟩
      intro x hx y hy hxy
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
      have hxy0 : x0 ≠ y0 := by
        intro h; exact hxy (by rw [h])
      exact ht.isClique hx0 hy0 hxy0

/-- Every graph on `l` vertices has a `K_2` or an independent `l`-set. -/
theorem IsGraphRamsey_2_l (l : ℕ) : RamseyNumbers.IsGraphRamsey l 2 l := by
  intro G hG
  obtain ⟨hG2, hGcl⟩ := hG
  have hnoedge : ∀ a b : Fin l, a ≠ b → ¬ G.Adj a b := by
    intro a b hab h
    refine hG2 {a, b} ⟨fun x hx y hy hxy => ?_, Finset.card_pair hab⟩
    have hx1 : x = a ∨ x = b := by
      rcases Finset.mem_insert.mp hx with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Finset.mem_singleton.mp h1)
    have hy1 : y = a ∨ y = b := by
      rcases Finset.mem_insert.mp hy with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Finset.mem_singleton.mp h2)
    rcases hx1 with hxa | hxb <;> rcases hy1 with hya | hyb
    · rw [hxa, hya] at hxy; exact absurd rfl hxy
    · rw [hxa, hyb]; exact h
    · rw [hxb, hya]; exact G.symm.symm a b h
    · rw [hxb, hyb] at hxy; exact absurd rfl hxy
  exact hGcl Finset.univ ⟨fun a _ b _ hab => ⟨hab, hnoedge a b hab⟩, by simp⟩

/-- Every graph on one vertex has an independent 1-set. -/
theorem IsGraphRamsey_3_1 : RamseyNumbers.IsGraphRamsey 1 3 1 := by
  intro G hG
  obtain ⟨hG3, hGcl⟩ := hG
  exact hGcl {0} ⟨fun x hx y hy hxy => by
    have hx0 : x = 0 := Finset.mem_singleton.mp hx
    have hy0 : y = 0 := Finset.mem_singleton.mp hy
    subst hx0
    subst hy0
    exact absurd rfl hxy, by simp⟩

/-- The Erdos-Szekeres chain: `R(3,8) <= 36`, so `IsGraphRamsey 36 3 8` holds and the Ramsey
set for `(3,8)` is nonempty. -/
theorem IsGraphRamsey_36_3_8 : RamseyNumbers.IsGraphRamsey 36 3 8 :=
  IsGraphRamsey_add 8 28 3 8 (by omega) (IsGraphRamsey_2_l 8)
    (IsGraphRamsey_add 7 21 3 7 (by omega) (IsGraphRamsey_2_l 7)
      (IsGraphRamsey_add 6 15 3 6 (by omega) (IsGraphRamsey_2_l 6)
        (IsGraphRamsey_add 5 10 3 5 (by omega) (IsGraphRamsey_2_l 5)
          (IsGraphRamsey_add 4 6 3 4 (by omega) (IsGraphRamsey_2_l 4)
            (IsGraphRamsey_add 3 3 3 3 (by omega) (IsGraphRamsey_2_l 3)
              (IsGraphRamsey_add 2 1 3 2 (by omega) (IsGraphRamsey_2_l 2) IsGraphRamsey_3_1))))))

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
