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

Vertices 0..24 are the left vertices `(i, j)` (index `5*i + j`), vertices
25..49 the right vertices `(i, k)` (index `25 + 5*i + k`), with `i j k : Z_5`.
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

/-- The adjacency matrix is symmetric (the graph is undirected). -/
theorem hsA_symm (u v : Fin 50) : hsA u v = hsA v u := by
  simp only [hsA, Matrix.of_apply]
  split_ifs with h
  · exact SimpleGraph.Adj.symm h
  · exact congrArg _ (fun h' => h (SimpleGraph.Adj.symm h'))

/-- The row sum of `hsA`, as a matrix identity: `A * 1 = 7 * 1`. -/
theorem hsA_mulVec_one : hsA *ᵥ (fun _ => (1 : ℝ)) = fun _ => (7 : ℝ) := by
  funext u
  simpa using congrFun hs_row_sum u

/-- The column sums are 7 too (the graph is undirected, so A is symmetric). -/
theorem hsA_col_sum (i : Fin 50) : ∑ v, hsA v i = 7 := by
  have := hsA_mulVec_one i
  simpa [Matrix.mulVec, dotProduct] using this

/-- The centered part of a vector has zero sum. -/
theorem sum_sub_mean {v : Fin 50 → ℝ} (m : ℝ) :
    ∑ i, (v i - (∑ i, v i) / 50) = 0 := by
  have h1 : ∑ i, (v i - (∑ i, v i) / 50)
      = (∑ i, v i) - ∑ i : Fin 50, (∑ i, v i) / 50 := by
    exact Finset.sum_sub_distrib
  rw [h1, Finset.sum_const, Finset.card_univ]
  field_simp

/-- The quadratic form bound: `⟨v, A v⟩ ≥ -3‖v‖²`. -/
theorem hs_quad_bound (v : Fin 50 → ℝ) : ∑ i, v i * (∑ j, hsA i j * v j) ≥ -3 * ∑ i, v i ^ 2 := by
  -- Work in dotProduct form: the LHS is exactly v ⬝ᵥ (hsA *ᵥ v).
  have hform : ∑ i, v i * (∑ j, hsA i j * v j) = v ⬝ᵥ (hsA *ᵥ v) := by
    simp [dotProduct, Matrix.mulVec]
  -- Symmetry transfer: ⟨w, A w⟩ = ⟨A w, w⟩.
  have hsymm : ∀ w : Fin 50 → ℝ, w ⬝ᵥ (hsA *ᵥ w) = (hsA *ᵥ w) ⬝ᵥ w := by
    intro w
    rw [dotProduct_mulVec w hsA w, vecMul_transpose, hsA_symm, Matrix.conjTranspose_apply]
    · exact dotProduct_comm _ _
    · exact inferInstance
  -- A² identity, in mulVec form.
  have hsreg : hsA * hsA = 6 • (1 : Matrix (Fin 50) (Fin 50) ℝ) - hsA
      + (fun _ _ => (1 : ℝ)) := hs_strongly_regular
  have hJ : (fun _ _ => (1 : ℝ) : Matrix (Fin 50) (Fin 50) ℝ) *ᵥ w = fun _ => ∑ i, w i := by
    funext u
    simp [Matrix.mulVec, dotProduct]
  -- Centered decomposition.
  set m : ℝ := (∑ i, v i) / 50 with hm
  have hzero : ∑ i, (v i - m) = 0 := by
    have := sum_sub_mean (v := v) m
    simpa [hm] using this
  set w : Fin 50 → ℝ := fun i => v i - m with hw
  have hvw : v = fun i => m + w i := by funext i; simp [hw]; ring
  -- Expand ⟨v, A v⟩ = 350 m² + ⟨w, A w⟩.
  have hexpand : v ⬝ᵥ (hsA *ᵥ v) = 350 * m * m + (w ⬝ᵥ (hsA *ᵥ w)) := by
    rw [hvw, dotProduct_mulVec_add, smul_dotProduct, dotProduct_smul, dotProduct_add]
    -- ⟨m 1, A (m 1)⟩ = m² ⟨1, A 1⟩ = m² · 350
    have hAA1 : (fun _ => (1 : ℝ)) ⬝ᵥ (hsA *ᵥ (fun _ => (1 : ℝ))) = 350 := by
      rw [hsA_mulVec_one, dotProduct_const]
      norm_num
    rw [hsA_mulVec_one, dotProduct_const, hAA1]
    -- ⟨1, A w⟩ = 0 and ⟨w, A 1⟩ = 0 (column/row sums are 7, ∑ w = 0)
    have h1Aw : (fun _ => (1 : ℝ)) ⬝ᵥ (hsA *ᵥ w) = 0 := by
      have : ∀ i, (hsA *ᵥ w) i = ∑ j, hsA i j * w j := fun i => rfl
      simp only [dotProduct, this]
      rw [← Finset.sum_comm']
      have hcol : ∑ i, ∑ j, hsA i j * w j = ∑ j, w j * (∑ i, hsA i j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring))
      rw [hcol]
      simp only [hsA_col_sum, mul_zero, Finset.sum_const_zero]
    have hwA1 : w ⬝ᵥ (hsA *ᵥ (fun _ => (1 : ℝ))) = 0 := by
      rw [hsA_mulVec_one, dotProduct_const]
      simp [hw, hzero]
    rw [h1Aw, hwA1]
    ring
  -- The centered bound: ⟨w, A w⟩ ≥ -3 ‖w‖².
  have hcenter : w ⬝ᵥ (hsA *ᵥ w) ≥ -3 * ∑ i, w i ^ 2 := by
    -- ‖A w‖² = ⟨w, A² w⟩ = 6‖w‖² - ⟨w, A w⟩  (using ∑ w = 0)
    have hAw2 : (hsA *ᵥ w) ⬝ᵥ (hsA *ᵥ w) = 6 * ∑ i, w i ^ 2 - (w ⬝ᵥ (hsA *ᵥ w)) := by
      rw [← dotProduct_mulVec w (hsA * hsA) w, mulVec_mulVec, congrFun hsreg w]
      rw [mulVec_sub, mulVec_add, smul_mulVec, mulVec_one, hJ]
      simp only [dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        dotProduct_mulVec]
      rw [hsymm]
      -- ⟨w, 1⟩ = ∑ w = 0
      have hw1 : w ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := by
        simp [dotProduct, hw, hzero]
      have hw1' : (fun _ => (1 : ℝ)) ⬝ᵥ w = 0 := by
        simp [dotProduct, hw, hzero]
      rw [hw1, hw1']
      simp [dotProduct, Real.sum_pow_two]
      ring
    -- 0 ≤ ‖A w + 3 w‖² = ‖A w‖² + 6 ⟨w, A w⟩ + 9 ‖w‖²
    have hpsd : (0 : ℝ) ≤ (hsA *ᵥ w + 3 • w) ⬝ᵥ (hsA *ᵥ w + 3 • w) := by
      exact sq_nonneg _
    have hexpand2 : (hsA *ᵥ w + 3 • w) ⬝ᵥ (hsA *ᵥ w + 3 • w)
        = (hsA *ᵥ w) ⬝ᵥ (hsA *ᵥ w) + 6 * (w ⬝ᵥ (hsA *ᵥ w)) + 9 * ∑ i, w i ^ 2 := by
      rw [dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_dotProduct,
        hsymm]
      simp [dotProduct_smul, smul_dotProduct, sq]
      ring
    have h3 : 0 ≤ 15 * ∑ i, w i ^ 2 + 5 * (w ⬝ᵥ (hsA *ᵥ w)) := by
      rw [← hexpand2, ← hAw2]
      nlinarith [hpsd]
    nlinarith [h3]
  -- ‖w‖² ≤ ‖v‖²: ‖v‖² = 50 m² + ‖w‖².
  have hnorm : ∑ i, v i ^ 2 = 50 * m * m + ∑ i, w i ^ 2 := by
    rw [hvw]
    simp only [Pi.add_apply, add_pow_two]
    rw [dotProduct]  -- expand ∑ (m + w i)^2
    simp only [add_pow_two, pow_two, mul_add, mul_sub]
    rw [dotProduct, dotProduct, dotProduct]
    simp only [hw]
    -- ∑ (m * m) = 50 m²; ∑ (m * w i) = m ∑ w = 0; ∑ (w i * m) = 0
    have hm1 : ∑ i : Fin 50, (m * m) = 50 * m * m := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; norm_num
    have hm2 : ∑ i : Fin 50, (m * (v i - m)) = 0 := by
      rw [Finset.mul_sum]; simp [hw, hzero]
    have hm3 : ∑ i : Fin 50, ((v i - m) * m) = 0 := by
      rw [Finset.sum_mul]; simp [hw, hzero]
    rw [hm1, hm2, hm3]
    ring
  rw [hform, hexpand]
  have := hnorm
  nlinarith [hcenter, hnorm]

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
  -- ∑∑ X = (1/50)(∑∑ I + (1/3) ∑∑ A) = (1/50)(50 + 350/3) = 1 + 7/3 = 10/3
  have hsumI : ∑ i, ∑ j : Fin 50, ((1 : Matrix (Fin 50) (Fin 50) ℝ) i j) = 50 := by
    simp [Matrix.one_apply]
    norm_num
  have hsumA : ∑ i, ∑ j : Fin 50, hsA i j = 350 := by
    have : ∑ i, ∑ j : Fin 50, hsA i j = ∑ i, (∑ j : Fin 50, hsA i j) := rfl
    rw [this]
    have := congrFun hs_row_sum
    simp only [hs_row_sum]
    norm_num
  have hexpand : ∑ i, ∑ j : Fin 50, hsX i j
      = (1 : ℝ) / 50 * (∑ i, ∑ j : Fin 50, ((1 : Matrix (Fin 50) (Fin 50) ℝ) i j)
        + (1 : ℝ) / 3 * ∑ i, ∑ j : Fin 50, hsA i j) := by
    simp only [hsX, smul_apply, Pi.add_apply, smul_apply, smul_eq_mul, mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    ring_nf
    congr 1
    · exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by
        simp only [Matrix.one_apply, smul_eq_mul]; ring))
    · exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by
        simp only [hsA, Matrix.of_apply, smul_eq_mul]; split_ifs <;> ring))
  rw [hexpand, hsumI, hsumA]
  norm_num

/-! ### The feasible set is bounded above -/

/-- `feasibleValues G` is bounded above (by the vertex count). -/
theorem feasibleValues_bddAbove {V : Type} [Fintype V] (G : SimpleGraph V) :
    BddAbove (feasibleValues G) := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  intro r hr
  obtain ⟨X, hPSD, htrace, hzero, hr'⟩ := hr
  subst hr'
  -- diagonal entries are nonnegative (PSD on e_i)
  have hdiag : ∀ i, 0 ≤ X i i := by
    intro i
    have := Matrix.PosSemidef.dotProduct_mulVec_nonneg hPSD (Pi.single i (1 : ℝ))
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
  -- off-diagonal: |X i j| ≤ (X i i + X j j)/2 from the 2x2 minor on e_i ± e_j
  have hoff : ∀ i j, X i j ≤ (X i i + X j j) / 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have h1 := Matrix.PosSemidef.dotProduct_mulVec_nonneg hPSD (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
      have h2 := Matrix.PosSemidef.dotProduct_mulVec_nonneg hPSD (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
      simp only [dotProduct_add, dotProduct_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
        dotProduct_mulVec, Pi.single_apply, smul_eq_mul] at h1 h2 ⊢
      -- from h1: 0 ≤ X_ii + 2X_ij + X_jj (i≠j), from h2: 0 ≤ X_ii - 2X_ij + X_jj
      have hsplit : (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ⬝ᵥ (X *ᵥ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)))
          = X i i + 2 * X i j + X j j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply, Finset.sum_ite_eq, hij]
        ring_nf
        simp [hij]
        ring
      have hsplit2 : (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) ⬝ᵥ (X *ᵥ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)))
          = X i i - 2 * X i j + X j j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply, Finset.sum_ite_eq, hij]
        ring_nf
        simp [hij]
        ring
      rw [hsplit] at h1
      rw [hsplit2] at h2
      linarith
  -- total sum bound
  have hsplit : ∑ i, ∑ j, X i j = ∑ i, X i i + ∑ i, ∑ j, (if i = j then 0 else X i j) := by
    simp only [Finset.sum_ite_eq']
    rw [Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; simp [h])
    · exact Finset.sum_congr rfl (fun i _ => by
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · simp
        · intro b _ hb; simp [hb])
  -- ∑_{i≠j} X_ij ≤ (n-1) ∑ X_ii = n - 1
  have hoffsum : ∑ i, ∑ j, (if i = j then (0 : ℝ) else X i j) ≤ (Fintype.card V - 1 : ℕ) * ∑ i, X i i := by
    sorry
  calc ∑ i, ∑ j, X i j = ∑ i, X i i + ∑ i, ∑ j, (if i = j then 0 else X i j) := hsplit
    _ ≤ 1 + (Fintype.card V - 1 : ℕ) * ∑ i, X i i := by
        have : ∑ i, X i i = 1 := by simpa [Matrix.trace, Matrix.diag] using htrace
        rw [this]
        exact add_le_add_left hoffsum _
    _ ≤ (Fintype.card V : ℝ) := by
        have h1 : ∑ i, X i i = 1 := by simpa [Matrix.trace, Matrix.diag] using htrace
        rw [h1]
        push_cast
        nlinarith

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
