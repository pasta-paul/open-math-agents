/-!
# R(3,8) >= 28 — the 27-vertex witness, formalized in pure Lean 4 (no imports)

Witness graph: McKay/Brinkmann-Goedgebeur Ramsey(3,8;27) graph
(source: https://users.cecs.anu.edu.au/~bdm/data/r38_27.g6.gz),
93 edges on vertices {0..26}.  Validated externally (Python): 0 triangles,
0 independent 8-sets over all C(27,8) = 2,220,075 subsets.

Theorem `r38_lower`: there is a 2-colouring of K_27 with no red triangle
and no blue K_8 — hence R(3,8) >= 28.
-/

/-- Lower-triangle edge table of the witness graph (93 edges, a < b). -/
def isEdgeU (i j : Nat) : Bool :=
  match i, j with
  | 0, 4 => true
  | 0, 10 => true
  | 0, 13 => true
  | 0, 14 => true
  | 0, 19 => true
  | 0, 22 => true
  | 0, 26 => true
  | 1, 2 => true
  | 1, 4 => true
  | 1, 7 => true
  | 1, 10 => true
  | 1, 12 => true
  | 1, 16 => true
  | 1, 17 => true
  | 2, 6 => true
  | 2, 13 => true
  | 2, 14 => true
  | 2, 15 => true
  | 2, 19 => true
  | 2, 22 => true
  | 3, 5 => true
  | 3, 7 => true
  | 3, 10 => true
  | 3, 12 => true
  | 3, 15 => true
  | 3, 20 => true
  | 3, 23 => true
  | 4, 5 => true
  | 4, 8 => true
  | 4, 11 => true
  | 4, 15 => true
  | 4, 21 => true
  | 5, 6 => true
  | 5, 14 => true
  | 5, 17 => true
  | 5, 18 => true
  | 5, 22 => true
  | 6, 8 => true
  | 6, 10 => true
  | 6, 12 => true
  | 6, 20 => true
  | 6, 26 => true
  | 7, 8 => true
  | 7, 11 => true
  | 7, 18 => true
  | 7, 25 => true
  | 7, 26 => true
  | 8, 16 => true
  | 8, 22 => true
  | 8, 23 => true
  | 9, 11 => true
  | 9, 12 => true
  | 9, 14 => true
  | 9, 15 => true
  | 9, 17 => true
  | 9, 22 => true
  | 9, 26 => true
  | 10, 11 => true
  | 10, 18 => true
  | 10, 25 => true
  | 11, 13 => true
  | 11, 19 => true
  | 11, 24 => true
  | 12, 13 => true
  | 12, 19 => true
  | 12, 25 => true
  | 13, 16 => true
  | 13, 17 => true
  | 13, 21 => true
  | 14, 16 => true
  | 14, 21 => true
  | 14, 25 => true
  | 15, 16 => true
  | 15, 18 => true
  | 15, 25 => true
  | 16, 20 => true
  | 16, 24 => true
  | 17, 20 => true
  | 17, 23 => true
  | 17, 25 => true
  | 18, 19 => true
  | 18, 21 => true
  | 18, 24 => true
  | 19, 20 => true
  | 19, 23 => true
  | 20, 21 => true
  | 20, 22 => true
  | 21, 23 => true
  | 21, 26 => true
  | 22, 24 => true
  | 23, 24 => true
  | 24, 25 => true
  | 24, 26 => true
  | _, _ => false

/-- Symmetric adjacency predicate on Fin 27 (red edges of the colouring). -/
def isEdge (i j : Fin 27) : Bool := isEdgeU i.val j.val || isEdgeU j.val i.val

theorem isEdge_symm (i j : Fin 27) : isEdge i j = isEdge j i := by
  simp only [isEdge, Bool.or_comm]

theorem isEdgeU_diag : ∀ i : Fin 27, isEdgeU i.val i.val = false := by
  decide

theorem isEdge_irrefl (i : Fin 27) : isEdge i i = false := by
  simp only [isEdge, Bool.or_self]
  exact isEdgeU_diag i

/-- **No red triangle**: no three mutually adjacent vertices in the witness. -/
theorem triangleFree : ∀ i j k : Fin 27,
    isEdge i j = true ∧ isEdge j k = true ∧ isEdge i k = true → False := by
  decide

/-- Symmetric adjacency on raw vertex numbers. -/
def isEdgeN (x y : Nat) : Bool := isEdgeU x y || isEdgeU y x

/-- Some pair of DISTINCT vertices in `l` is adjacent. -/
def hasAdjList : List Nat → Bool
  | [] => false
  | x :: xs => (xs.any (fun y => x != y && isEdgeN x y)) || hasAdjList xs

/-- `checkAux v chosen`: every 8-element set `S` with `chosen ⊆ S ⊆ chosen ∪ {0..v-1}`
contains an adjacent pair (the pool `{0..v-1}` shrinks as `v` decreases). -/
def checkAux : Nat → List Nat → Bool
  | 0, chosen => if chosen.length == 8 then hasAdjList chosen else true
  | v+1, chosen => checkAux v (v :: chosen) && checkAux v chosen

/-- The finite check: every 8-subset of {0..26} contains an adjacent pair. -/
theorem check : checkAux 27 [] = true := by
  native_decide

/-! ### The bridge -/

theorem length_le_of_subset_nodup : ∀ {S chosen : List Nat},
    S.Nodup → S ⊆ chosen → S.length ≤ chosen.length := by
  intro S
  induction S with
  | nil => intro chosen _ _; simp
  | cons x xs ih =>
    intro chosen hnodup hsub
    have hx : x ∈ chosen := hsub (List.mem_cons_self)
    have hxs_nodup : xs.Nodup := (List.nodup_cons.mp hnodup).2
    have hx_nin_xs : x ∉ xs := (List.nodup_cons.mp hnodup).1
    have hsub2 : xs ⊆ chosen.erase x := by
      intro z hz
      have hz1 : z ∈ chosen := hsub (List.mem_cons_of_mem _ hz)
      have hz2 : z ≠ x := by
        intro h
        exact hx_nin_xs (h ▸ hz)
      exact (List.mem_erase_of_ne hz2).mpr hz1
    have hxs : xs.length ≤ (chosen.erase x).length := ih hxs_nodup hsub2
    by_cases hxm : x ∈ chosen
    · have hpos : 0 < chosen.length := by
        cases chosen with
        | nil => simp at hxm
        | cons y ys => simp
      calc (x :: xs).length = xs.length + 1 := rfl
        _ ≤ (chosen.erase x).length + 1 := by omega
        _ ≤ chosen.length := by
            have h3 : (chosen.erase x).length = chosen.length - 1 := List.length_erase_of_mem hxm
            omega
    · exact absurd hx hxm

theorem hasAdjList_spec : ∀ l, hasAdjList l = true →
    ∃ x y, x ∈ l ∧ y ∈ l ∧ x ≠ y ∧ isEdgeN x y = true := by
  intro l
  induction l with
  | nil => intro h; simp [hasAdjList] at h
  | cons x xs ih =>
    intro h
    simp only [hasAdjList, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · have ⟨y, hy, hcond⟩ := List.any_eq_true.mp h1
      have hsplit := (Bool.and_eq_true _ _).mp hcond
      have hy' : y ∈ x :: xs := List.mem_cons_of_mem _ hy
      have hne : x ≠ y := bne_iff_ne.mp hsplit.1
      exact ⟨x, y, List.mem_cons_self, hy', hne, hsplit.2⟩
    · obtain ⟨a, b, ha, hb, hab, hcon⟩ := ih h2
      exact ⟨a, b, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hab, hcon⟩

theorem checkAux_spec : ∀ v chosen, (∀ x ∈ chosen, v ≤ x) → chosen.Nodup →
    checkAux v chosen = true →
    ∀ S : List Nat, S.Nodup → S.length = 8 → (chosen ⊆ S) → (∀ x ∈ S, x ∉ chosen → x < v) →
    ∃ x y, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ isEdgeN x y = true := by
  intro v
  induction v with
  | zero =>
    intro chosen hge hnd hcheck S hSnd hSlen hsub hlt
    have hSsub : S ⊆ chosen := by
      intro z hz
      by_cases hzc : z ∈ chosen
      · exact hzc
      · have := hlt z hz hzc
        omega
    have h1 : S.length ≤ chosen.length := length_le_of_subset_nodup hSnd hSsub
    have h2 : chosen.length ≤ S.length := length_le_of_subset_nodup hnd hsub
    have hcl : chosen.length = 8 := by omega
    have hcheck' : hasAdjList chosen = true := by
      simp only [checkAux, hcl] at hcheck
      exact hcheck
    obtain ⟨x, y, hx, hy, hxy, hcon⟩ := hasAdjList_spec _ hcheck'
    exact ⟨x, y, hsub hx, hsub hy, hxy, hcon⟩
  | succ v ih =>
    intro chosen hge hnd hcheck S hSnd hSlen hsub hlt
    simp only [checkAux, Bool.and_eq_true] at hcheck
    obtain ⟨h1, h2⟩ := hcheck
    by_cases hvs : v ∈ S
    · have hge' : ∀ x ∈ v :: chosen, v ≤ x := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · omega
        · have := hge z hz'
          omega
      have hnd' : (v :: chosen).Nodup := by
        refine List.nodup_cons.mpr ⟨?_, hnd⟩
        intro hmem
        have := hge v hmem
        omega
      have hsub' : v :: chosen ⊆ S := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hvs
        · exact hsub hz'
      have hlt' : ∀ x ∈ S, x ∉ v :: chosen → x < v := by
        intro z hzS hznc
        have h1 : z ≠ v := by
          intro h
          exact hznc (by rw [h]; exact List.mem_cons_self)
        have h2 : z ∉ chosen := by
          intro h
          exact hznc (List.mem_cons_of_mem _ h)
        have := hlt z hzS h2
        omega
      exact ih (v :: chosen) hge' hnd' h1 S hSnd hSlen hsub' hlt'
    · have hge' : ∀ x ∈ chosen, v ≤ x := by
        intro z hz
        have := hge z hz
        omega
      have hlt' : ∀ x ∈ S, x ∉ chosen → x < v := by
        intro z hzS hznc
        have hzv : z ≠ v := by
          intro h
          exact hvs (h ▸ hzS)
        have := hlt z hzS hznc
        omega
      exact ih chosen hge' hnd h2 S hSnd hSlen hsub hlt'

/-! ### No independent 8-set -/

theorem nodup_map_of_inj : ∀ (α β : Type) (_ : DecidableEq β) (l : List α) (g : α → β),
    l.Nodup → (∀ a b, g a = g b → a = b) → (l.map g).Nodup := by
  intro α β _ l g hnd hinj
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h1 : x ∉ xs := (List.nodup_cons.mp hnd).1
    have h2 : xs.Nodup := (List.nodup_cons.mp hnd).2
    refine List.nodup_cons.mpr ⟨?_, ih h2⟩
    intro hmem
    obtain ⟨z, hz, hgz⟩ := List.mem_map.mp hmem
    have hzx : z = x := hinj z x hgz
    exact h1 (hzx ▸ hz)

theorem noIndep8 : ∀ f : Fin 8 → Fin 27, Function.Injective f →
    ∃ i j : Fin 8, i ≠ j ∧ isEdge (f i) (f j) = true := by
  intro f hf
  have hinj : ∀ a b : Fin 8, (f a).val = (f b).val → a = b := by
    intro a b h
    exact hf (Fin.val_inj.mp h)
  have hLnodup : ((List.finRange 8).map (fun k => (f k).val)).Nodup :=
    nodup_map_of_inj (Fin 8) Nat inferInstance (List.finRange 8) (fun k => (f k).val)
      (List.nodup_finRange 8) (fun a b h => hinj a b h)
  have hLlen : ((List.finRange 8).map (fun k => (f k).val)).length = 8 := by
    simp [List.length_map, List.length_finRange]
  have hLlt : ∀ x ∈ (List.finRange 8).map (fun k => (f k).val), x < 27 := by
    intro x hx
    obtain ⟨k, _, hkx⟩ := List.mem_map.mp hx
    have := (f k).isLt
    omega
  have hspec := checkAux_spec 27 [] (by simp) (by simp) check
    ((List.finRange 8).map (fun k => (f k).val))
    hLnodup hLlen (by simp)
    (by intro z hz hzc; exact hLlt z hz)
  obtain ⟨x, y, hx, hy, hxy, hcon⟩ := hspec
  obtain ⟨i, _, hfi⟩ := List.mem_map.mp hx
  obtain ⟨j, _, hfj⟩ := List.mem_map.mp hy
  refine ⟨i, j, ?_, ?_⟩
  · intro h
    apply hxy
    rw [← hfi, ← hfj, h]
  · have hEq : isEdge (f i) (f j) = isEdgeN (f i).val (f j).val := rfl
    rw [hEq, hfi, hfj]
    exact hcon

/-! ### The Ramsey lower bound -/

theorem r38_lower : ∃ col : Fin 27 → Fin 27 → Bool,
    (∀ i j k : Fin 27, col i j = true ∧ col j k = true ∧ col i k = true → False) ∧
    (∀ f : Fin 8 → Fin 27, Function.Injective f →
      ∃ i j : Fin 8, i ≠ j ∧ col (f i) (f j) = true) := by
  exact ⟨isEdge, triangleFree, noIndep8⟩

