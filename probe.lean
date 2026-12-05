import Mathlib

/-! Probe v3: verify the exact shapes needed for the mo-240116 rewrite. -/

open Matrix
open scoped BigOperators

-- 1. Std.Symm / Std.Irrefl: exact field shape (structures with a field)
def probeAdj (u v : Nat) : Prop := u ≠ v ∧ u < v

def probeGraph : SimpleGraph Nat where
  Adj u v := u ≠ v ∧ probeAdj u v
  symm := ⟨fun a b h => ⟨h.1.symm, ⟨h.2.2, h.1⟩⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

-- 2. IsNClique structure: card_eq + isClique; CliqueFree = ∀ t, ¬IsNClique 3 t
example : (probeGraph : SimpleGraph Nat).CliqueFree 3 := by
  intro t ht
  exact ht.card_eq.symm ▸ Nat.lt_irrefl 3

-- 3. PosSemidef via of_dotProduct_mulVec_nonneg (star = id on ℝ)
example (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.IsHermitian)
    (h2 : ∀ x : Fin 3 → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)) : M.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h h2

-- 4. IsHermitian for a symmetric matrix on ℝ
example (A : Matrix (Fin 3) (Fin 3) ℝ) (h : ∀ i j, A i j = A j i) : A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_apply]
  funext i j
  exact h i j

-- 5. dotProduct lemmas that exist (names verified in Mul.lean)
example (v w : Fin 3 → ℝ) : v ⬝ᵥ w = w ⬝ᵥ v := dotProduct_comm _ _
example (A : Matrix (Fin 3) (Fin 3) ℝ) (v w : Fin 3 → ℝ) :
    v ⬝ᵥ (A *ᵥ w) = (v ᵥ* A) ⬝ᵥ w := dotProduct_mulVec v A w
example (v w u : Fin 3 → ℝ) : v ⬝ᵥ (w + u) = v ⬝ᵥ w + v ⬝ᵥ u := dotProduct_add _ _ _
example (v w u : Fin 3 → ℝ) : (v + w) ⬝ᵥ u = v ⬝ᵥ u + w ⬝ᵥ u := add_dotProduct _ _ _
example (v : Fin 3 → ℝ) : v ⬝ᵥ (fun _ => (1 : ℝ)) = ∑ i, v i := dotProduct_one _
example (v : Fin 3 → ℝ) : (fun _ => (1 : ℝ)) ⬝ᵥ v = ∑ i, v i := one_dotProduct _
example (v w : Fin 3 → ℝ) (c : ℝ) : (c • v) ⬝ᵥ w = c * (v ⬝ᵥ w) := by
  rw [smul_dotProduct]; exact smul_eq_mul c _
example (v w : Fin 3 → ℝ) (c : ℝ) : v ⬝ᵥ (c • w) = c * (v ⬝ᵥ w) := by
  rw [dotProduct_smul]; exact smul_eq_mul c _
example (v : Fin 3 → ℝ) : v ⬝ᵥ v = ∑ i, v i ^ 2 := by
  simp [dotProduct, sq]

-- 6. trace lemmas
example (A B : Matrix (Fin 3) (Fin 3) ℝ) : (A + B).trace = A.trace + B.trace := by
  rw [Matrix.trace_add]
example (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) : (c • A).trace = c * A.trace := by
  rw [Matrix.trace_smul c A]; exact smul_eq_mul c A.trace
example : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by
  rw [Matrix.trace_one]; norm_num

-- 7. sum lemmas
example (f g : Fin 3 → ℝ) : ∑ i, (f i - g i) = ∑ i, f i - ∑ i, g i := by
  exact Finset.sum_sub_distrib
example (f g : Fin 3 → ℝ) : ∑ i, (f i + g i) = ∑ i, f i + ∑ i, g i := by
  exact Finset.sum_add_distrib

-- 8. le_csSup
example (s : Set ℝ) (h1 : BddAbove s) (h2 : (3 : ℝ) ∈ s) : (3 : ℝ) ≤ sSup s :=
  le_csSup h1 h2

-- 9. Pi.single PSD probes (the feasibleValues_bddAbove machinery)
example (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : X.PosSemidef) (i : Fin 3) : 0 ≤ X i i := by
  have := Matrix.PosSemidef.dotProduct_mulVec_nonneg hX (Pi.single i (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this

example (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : X.PosSemidef) (i j : Fin 3) (hij : i ≠ j) :
    0 ≤ X i i + 2 * X i j + X j j := by
  have h1 := Matrix.PosSemidef.dotProduct_mulVec_nonneg hX (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have hsplit : (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ⬝ᵥ (X *ᵥ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)))
      = X i i + 2 * X i j + X j j := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply, hij]
    ring
  rw [hsplit] at h1
  exact h1

-- 10. the sum-splitting machinery (as in the old file) — with (0 : ℝ) annotation
example (X : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ i, ∑ j, X i j = ∑ i, X i i + ∑ i, ∑ j, (if i = j then (0 : ℝ) else X i j) := by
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

-- 11. decide on Fin 50
example : ∑ i : Fin 50, (1 : ℕ) = 50 := by decide
example : (1 : Matrix (Fin 50) (Fin 50) ℝ) (0 : Fin 50) (1 : Fin 50) = 0 := by
  simp [Matrix.one_apply]

-- 12. hsX-style PSD goal shape: v ⬝ᵥ ((1/50) • (I + (1/3) • A) *ᵥ v) ≥ 0
example (v : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ x : Fin 3 → ℝ, x ⬝ᵥ (A *ᵥ x) ≥ -3 * (x ⬝ᵥ x)) :
    0 ≤ v ⬝ᵥ (((1 : ℝ)/50) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 : ℝ)/3 • A) *ᵥ v) := by
  have h1 : v ⬝ᵥ (((1 : ℝ)/50) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 : ℝ)/3 • A) *ᵥ v)
      = (1/50) * ((v ⬝ᵥ v) + (1/3) * (v ⬝ᵥ (A *ᵥ v))) := by
    simp [dotProduct_smul, smul_dotProduct, dotProduct_add, dotProduct_smul]
    ring
  rw [h1]
  have h2 := hA v
  nlinarith

-- 13. complement Adj shape
example (G : SimpleGraph Nat) (u v : Nat) (h : Gᶜ.Adj u v) : u ≠ v ∧ ¬ G.Adj u v := h
