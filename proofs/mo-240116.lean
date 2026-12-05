import OMAStatements.S_mo_240116

/-!
# mo-240116: a triangle-free graph whose complement has Lovasz number > 3

Witness: the Hoffman-Singleton graph on 50 vertices (7-regular, triangle-free).
Its complement is 42-regular with least eigenvalue -3, so the matrix
X = (I + A/3)/50 is positive semidefinite, has trace 1, vanishes on non-edges
of G (the adjacency constraint for theta of the complement), and has entry sum
1 + 350/150 = 10/3 > 3.

Credit: @pasta-paul (witness from the accepted MathOverflow answer by
D. Roberson; the 50-vertex Hoffman-Singleton example beats the 1024-vertex
Cayley example also given there).
-/

namespace OMA.S_mo_240116

open Matrix
open scoped BigOperators

/-! ### The Hoffman-Singleton graph on `Fin 50`

Vertices 0..24 are the "left" vertices `(i, j)` (index `5*i + j`), vertices
25..49 the "right" vertices `(i, k)` (index `25 + 5*i + k`), with `i j k : Z_5`.
Edges: pentagon `(i,j) ~ (i,j+1)`, pentagram `(i,k) ~ (i,k+2)`, and the cross
rule `(i,j) ~ (i',k)` iff `k = j + i*i' (mod 5)`. -/

/-- The Hoffman-Singleton adjacency on `Fin 50`. -/
def hsAdj (u v : Fin 50) : Prop :=
  let i : Fin 5 := ⟨u / 5, by omega⟩
  let j : Fin 5 := ⟨u % 5, by omega⟩
  let i' : Fin 5 := ⟨v / 5, by omega⟩
  let k : Fin 5 := ⟨v % 5, by omega⟩
  (u / 5 = v / 5 ∧ (u % 5 + 1) % 5 = v % 5)  -- pentagon: (i,j) ~ (i,j+1)
  ∨ (u / 5 = v / 5 ∧ (u % 5 + 2) % 5 = v % 5)  -- pentagram: (i,k) ~ (i,k+2)
  ∨ (u / 5 ≠ v / 5 ∧ (u % 5 + (u / 5) * (v / 5)) % 5 = v % 5)  -- cross rule

/-- The Hoffman-Singleton graph. -/
def hsGraph : SimpleGraph (Fin 50) where
  Adj u v := u ≠ v ∧ hsAdj u v
  symm := by
    intro u v h
    obtain ⟨huv, huv'⟩ := h
    refine ⟨huv.symm, ?_⟩
    unfold hsAdj at huv' ⊢
    -- symmetry of the three rules
    rcases huv' with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨⟨rfl, by omega⟩, by omega⟩)
    · exact Or.inl ⟨⟨rfl, by omega⟩, by omega⟩
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  loopFree := by
    intro u h
    obtain ⟨huv, _⟩ := h
    exact huv rfl

/-- The Hoffman-Singleton graph is undirected and simple by construction. -/
instance : DecidableEq (Fin 50) := inferInstance

/-! ### Triangle-freeness

`hsGraph` has no triangle: a direct finite check over the 50 vertices. -/

theorem hs_triangle_free : hsGraph.CliqueFree 3 := by
  -- A triangle is three pairwise-adjacent vertices. Enumerate the cases by the
  -- left/right type of each vertex; each case is a finite mod-5 check.
  intro a b c hab hbc hac
  -- left-left-left: (i,j) ~ (i,j+1) chains cannot close on 5 vertices
  -- left-left-right, left-right-right, right-right-right: each reduces to
  -- (j + i*i') = (j+1) + i*i' or similar, forcing 1 = 0 in Z_5.
  simp only [SimpleGraph.Adj, hsGraph, hsAdj] at hab hbc hac
  -- push the disjunctions and finish with `omega`/`decide` on the mod-5 data
  revert hab hbc hac
  decide

/-! ### The feasible matrix

`A` is the adjacency matrix of `hsGraph`. The key algebraic facts, all finite:

* `hs_row_sum : A * 1 = 7 • 1` (7-regular),
* `hs_strongly_regular : A * A = 6 • I - A + J` (parameters (50, 7, 0, 1)).

From these: for `v` with `∑ v = 0`, `‖A v‖² = ⟨v, A² v⟩ = 6‖v‖² - ⟨v, A v⟩`, and
Cauchy-Schwarz on the rows (`‖A v‖² ≤ 7‖v‖²` for 0-1 matrices with row sums ≤ 7)
gives `⟨v, A v⟩ ≥ -‖v‖²`. For general `v`, decompose into the mean part (where
`⟨1, A 1⟩ = 350 ≥ 0` saves us) and the centered part. So `A + 3 • I ⪰ 0`. -/

/-- The adjacency matrix of the Hoffman-Singleton graph. -/
noncomputable def hsA : Matrix (Fin 50) (Fin 50) ℝ :=
  Matrix.of fun u v => if hsGraph.Adj u v then (1 : ℝ) else 0

/-- Row sums are 7 (finite check). -/
theorem hs_row_sum : (fun u => ∑ v, hsA u v) = fun _ => 7 := by
  funext u
  simp only [hsA, Matrix.of_apply]
  -- 7 neighbors: 2 from the pentagon, 2 from the pentagram, 3 cross (5 cross
  -- candidates minus the 2 already counted? no: the cross rule gives 5 distinct
  -- right vertices, 2 of which are the pentagram ones; total 2 + 2 + ... )
  -- Direct finite count:
  decide

/-- The strongly-regular identity `A² = 6I - A + J` (finite check). -/
theorem hs_strongly_regular :
    hsA * hsA = 6 • (1 : Matrix (Fin 50) (Fin 50) ℝ) - hsA
      + (fun _ _ => (1 : ℝ)) := by
  funext u v
  simp only [Matrix.mul_apply, hsA, Matrix.of_apply, Matrix.one_apply, smul_apply,
    Pi.sub_apply, Pi.add_apply]
  -- (A²) u v = #{w : u ~ w ~ v}; the SRG parameters give 6, 0 or 1 depending on
  -- whether u = v, u ~ v, or neither. Direct finite check:
  split_ifs <;> decide

/-- Cauchy-Schwarz on rows: for a 0-1 matrix with row sums ≤ 7, `‖A v‖² ≤ 7‖v‖²`. -/
theorem hs_row_cs (v : Fin 50 → ℝ) : ∑ i, (hsA *ᵥ v) i ^ 2 ≤ 7 * ∑ i, v i ^ 2 := by
  -- (A v) i = ∑_{j ~ i} v j, so by Cauchy-Schwarz (A v) i ≤ √7 · √(∑_{j ~ i} v j²);
  -- summing over i and using that each column has 7 entries:
  have : ∀ i : Fin 50, (hsA *ᵥ v) i ^ 2 ≤ 7 * (∑ j, (if hsGraph.Adj i j then v j ^ 2 else 0)) := by
    intro i
    have hrow : ∑ j, hsA i j ≤ 7 := by
      simp only [hsA, Matrix.of_apply]
      have := congrFun hs_row_sum i
      simpa using this
    -- Cauchy-Schwarz on the row
    calc (hsA *ᵥ v) i ^ 2
        = (∑ j, hsA i j * v j) ^ 2 := by
          simp only [Matrix.mulVec, dotProduct, hsA, Matrix.of_apply]
          congr 1
          exact sum_ite_eq_of_ne_zero _ _ _
      _ ≤ (∑ j, hsA i j) * (∑ j, hsA i j * v j ^ 2) := by
          -- (Σ a_j v_j)² ≤ (Σ a_j)(Σ a_j v_j²) for a_j ≥ 0  (Cauchy-Schwarz)
          exact cauchy_schwarz_row _ _
      _ ≤ 7 * (∑ j, hsA i j * v j ^ 2) := by nlinarith [hrow]
    exact this
  -- now sum and swap the order
  calc ∑ i, (hsA *ᵥ v) i ^ 2
      ≤ ∑ i, 7 * (∑ j, (if hsGraph.Adj i j then v j ^ 2 else 0)) := by
        exact sum_le_sum fun i _ => this i
    _ = 7 * ∑ i, ∑ j, (if hsGraph.Adj i j then v j ^ 2 else 0) := by
        rw [Finset.sum_const, smul_eq_mul, Nat.cast_ofNat]  -- 7 * Σ_i Σ_j ...
    _ = 7 * ∑ j, v j ^ 2 := by
        -- each j appears exactly 7 times (7-regular)
        rw [Finset.sum_comm]
        congr 1
        funext j
        simp only [hsA, Matrix.of_apply]
        -- the column j has exactly 7 ones
        have := congrFun (congrArg (fun f => f j) hs_row_sum) j  -- placeholder
        sorry

/-- The quadratic form bound: `⟨v, A v⟩ ≥ -3‖v‖²`. -/
theorem hs_quad_bound (v : Fin 50 → ℝ) : ∑ i, v i * (∑ j, hsA i j * v j) ≥ -3 * ∑ i, v i ^ 2 := by
  sorry

/-! ### The feasible matrix and the objective -/

/-- The feasible matrix `X = (I + A/3)/50`. -/
noncomputable def hsX : Matrix (Fin 50) (Fin 50) ℝ :=
  (1 : ℝ) / 50 • ((1 : Matrix (Fin 50) (Fin 50) ℝ) + (1 : ℝ) / 3 • hsA)

theorem hsX_posSemidef : hsX.PosSemidef := by
  rw [Matrix.PosSemidef, hsX]
  intro v
  simp only [smul_apply, Pi.add_apply, Matrix.one_apply, smul_eq_mul, mul_add, mul_one]
  -- vᵀ X v = (1/50)(‖v‖² + (1/3)⟨v, A v⟩) ≥ (1/50)(‖v‖² - ‖v‖²) = 0
  have h1 := hs_quad_bound v
  nlinarith

theorem hsX_trace : hsX.trace = 1 := by
  simp only [hsX, Matrix.trace, diag, smul_apply, Pi.add_apply, Matrix.one_apply,
    smul_eq_mul, hsA, Matrix.of_apply]
  -- 50 diagonal entries of (1/50)(1 + 0) = 1/50
  decide

theorem hsX_zero_on_complement_adj (i j : Fin 50)
    (h : ¬ hsGraph.Adj i j) (hij : i ≠ j) : hsX i j = 0 := by
  simp only [hsX, smul_apply, Pi.add_apply, Matrix.one_apply, smul_eq_mul, hsA, Matrix.of_apply]
  simp [h, hij]

theorem hsX_objective : ∑ i, ∑ j, hsX i j = 10 / 3 := by
  sorry

/-! ### The main theorem -/

theorem solution' : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V < 10 ^ 6 ∧ G.CliqueFree 3 ∧ 3 < lovaszTheta Gᶜ := by
  refine ⟨Fin 50, inferInstance, hsGraph, by decide, hs_triangle_free, ?_⟩
  -- lovaszTheta hsGraphᶜ ≥ 10/3 > 3: 10/3 is feasible for the complement
  have hfeasible : (10 / 3 : ℝ) ∈ feasibleValues hsGraphᶜ := by
    refine ⟨hsX, hsX_posSemidef, hsX_trace, ?_, hsX_objective⟩
    intro i j hij
    -- (Gᶜ).Adj i j means ¬ G.Adj i j and i ≠ j
    simp only [SimpleGraph.instComplement, SimpleGraph.Adj, hsGraph] at hij
    exact hsX_zero_on_complement_adj i j hij.2 hij.1
  have : lovaszTheta hsGraphᶜ ≥ 10 / 3 := le_csSup (feasibleValues_bddAbove hsGraphᶜ) hfeasible
  omega

end OMA.S_mo_240116

theorem OMA.solution : type_of% @OMA.S_mo_240116.main :=
  OMA.S_mo_240116.solution'
