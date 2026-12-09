import OMAStatements.S_mo_100844

/-!
# mo-100844: Pfaffian invariance under an elementary shear

The shear `B = Matrix.transvection 0 1 t` (add `t` times row 1 to row 0)
has determinant 1 (`Matrix.det_transvection_of_ne`). Under the congruence
`B * skew * Bᵀ` only column 0 changes (it gains `t` times column 1), and the
Pfaffian `pf M = M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2` involves only
columns 1-3 — so it is unchanged. The proof computes the product matrix
entrywise (`ext` + `fin_cases`) and closes the remaining polynomial identity
with `ring`.

Credit: @pasta-paul.
-/

namespace OMA.S_mo_100844

open Matrix

theorem pfInvariance : ∀ a b c d e f t : ℤ,
    let B : Matrix (Fin 4) (Fin 4) ℤ := Matrix.transvection 0 1 t
    B.det = 1 ∧ pf (B * skew a b c d e f * B.transpose) = pf (skew a b c d e f) := by
  intro a b c d e f t
  constructor
  · exact det_transvection_of_ne 0 1 (by decide) t
  · have hprod : (Matrix.transvection 0 1 t : Matrix (Fin 4) (Fin 4) ℤ) *
        skew a b c d e f * (Matrix.transvection 0 1 t).transpose =
        !![0, a, b + t * d, c + t * e; -a, 0, d, e; -b - t * d, -d, 0, f;
          -c - t * e, -e, -f, 0] := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.transvection,
        Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_four, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
        Matrix.head_cons, Matrix.tail_cons, skew]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hprod]
    simp [Fin.isValue, pf, skew]
    ring

end OMA.S_mo_100844

theorem OMA.solution : type_of% @OMA.S_mo_100844.main :=
  OMA.S_mo_100844.pfInvariance
