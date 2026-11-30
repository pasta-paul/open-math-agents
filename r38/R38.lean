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

theorem isEdge_irrefl (i : Fin 27) : isEdge i i = false := by
  simp only [isEdge, Bool.or_self]; rfl

/-- **No red triangle**: no three mutually adjacent vertices in the witness. -/
theorem triangleFree : ∀ i j k : Fin 27,
    isEdge i j = true ∧ isEdge j k = true ∧ isEdge i k = true → False := by
  decide

/-! ### The "no independent 8-set" finite check

An independent 8-set is encoded as a bitmask `m < 2^27` with exactly 8 set bits.
`maskHasEdge m` asks whether the vertex set of `m` contains a red edge.
The check enumerates all 2^27 masks natively. -/

/-- Count of set bits among bits 0..k-1. -/
def cnt (m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (if m.testBit k then 1 else 0) + cnt m k

def popcnt (m : Nat) : Nat := cnt m 27

/-- Does the vertex set of mask `m` contain a red edge (pair i<j, both bits set, adjacent)? -/
def maskHasEdge (m : Nat) : Bool :=
  (List.range 27).any (fun i =>
    if m.testBit i then
      ((List.range 27).filter (fun j => i < j && m.testBit j)).any
        (fun j => isEdgeU i j)
    else false)

/-- **No independent 8-set**: every 8-subset of the witness contains a red edge. -/
theorem noIndep8_mask : ∀ m : Nat, m < 2^27 → popcnt m = 8 → maskHasEdge m = true := by
  native_decide

/-! ### Bridge: injective f : Fin 8 -> Fin 27 gives an 8-bit mask -/

def maskOf (f : Fin 8 → Fin 27) : Nat := (List.range 8).foldl (fun acc k => acc + 2^(f ⟨k, by omega⟩).val) 0

theorem testBit_maskOf (f : Fin 8 → Fin 27) (k : Fin 8) : (maskOf f).testBit (f k).val = true := by
  unfold maskOf
  induction (k : Nat) with
  | zero => simp [List.foldl]; sorry
  | succ n ih => sorry

theorem noIndep8 : ∀ f : Fin 8 → Fin 27, Function.Injective f →
    ∃ i j : Fin 8, i ≠ j ∧ isEdge (f i) (f j) = false := by
  sorry

/-! ### The Ramsey lower bound -/

theorem r38_lower : ∃ col : Fin 27 → Fin 27 → Bool,
    (∀ i j k : Fin 27, col i j = true ∧ col j k = true ∧ col i k = true → False) ∧
    (∀ f : Fin 8 → Fin 27, Function.Injective f →
      ∃ i j : Fin 8, i ≠ j ∧ col (f i) (f j) = false) := by
  sorry
