import OMAStatements.S_mo_103196

/-!
# mo-103196: binary polynomials whose Hamming weights drop after `x + 1`

Over `F_2`, for `N ≥ 6` the pair `f = x^N + x^3 + x^2 + x + 1`,
`g = x^N + x^4 + x^3 + x^2 + x + 1` violates the weight-growth property the
question asks about: with `p = x + 1` (nonzero), multiplication by `p`
cancels the overlapping low-order terms, so

* `f * p = x^(N+1) + x^N + x^4 + 1` — weight 4 (vs `weight f = 5`),
* `g * p = x^(N+1) + x^N + x^5 + 1` — weight 4 (vs `weight g = 6`),

and `4 + 4 < 5 + 6`. The identities are pure `ring` over `F_2`; the support
cardinalities are case analyses on the exponent.

Credit: @pasta-paul.
-/

namespace OMA.S_mo_103196

open Polynomial

/-- coefficient of `X^k` -/
theorem coeff_X_pow' (k n : ℕ) : (X ^ k : (ZMod 2)[X]).coeff n = if k = n then 1 else 0 := by
  have h : (X ^ k : (ZMod 2)[X]) = monomial k 1 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, one_mul]
  rw [h, Polynomial.coeff_monomial]

/-- support of `X^a + X^b + X^c + 1` for four distinct nonzero exponents -/
theorem support_three_pow_one (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (X ^ a + X ^ b + X ^ c + (1 : (ZMod 2)[X])).support = {a, b, c, 0} := by
  ext n
  simp only [Polynomial.mem_support_iff, Polynomial.coeff_add, coeff_X_pow',
    Polynomial.coeff_one]
  split_ifs with h1 h2 h3 h4 <;> omega

/-- support of `X^a + X^b + X^c + X^d + 1` for five distinct nonzero exponents -/
theorem support_four_pow_one (a b c d : ℕ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) :
    (X ^ a + X ^ b + X ^ c + X ^ d + (1 : (ZMod 2)[X])).support = {a, b, c, d, 0} := by
  ext n
  simp only [Polynomial.mem_support_iff, Polynomial.coeff_add, coeff_X_pow',
    Polynomial.coeff_one]
  split_ifs with h1 h2 h3 h4 h5 <;> omega

/-- support of `X^a + X^b + X^c + X^d + X^e + 1` for six distinct nonzero exponents -/
theorem support_five_pow_one (a b c d e : ℕ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    (X ^ a + X ^ b + X ^ c + X ^ d + X ^ e + (1 : (ZMod 2)[X])).support =
      {a, b, c, d, e, 0} := by
  ext n
  simp only [Polynomial.mem_support_iff, Polynomial.coeff_add, coeff_X_pow',
    Polynomial.coeff_one]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> omega

/-- the product identity for `f N` -/
theorem f_mul_p (N : ℕ) : f N * (X + 1 : (ZMod 2)[X]) = X ^ (N + 1) + X ^ N + X ^ 4 + 1 := by
  simp only [f]
  ring

/-- the product identity for `g N` -/
theorem g_mul_p (N : ℕ) : g N * (X + 1 : (ZMod 2)[X]) = X ^ (N + 1) + X ^ N + X ^ 5 + 1 := by
  simp only [g]
  ring

theorem solution' : ∀ N : ℕ, 6 ≤ N →
    (X + 1 : (ZMod 2)[X]) ≠ 0 ∧
    weight (f N * (X + 1)) + weight (g N * (X + 1)) < weight (f N) + weight (g N) := by
  intro N hN
  constructor
  · have h1 : (X + 1 : (ZMod 2)[X]).coeff 1 ≠ 0 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
      decide
    intro h
    exact h1 (by rw [h, Polynomial.coeff_zero])
  · -- the four weight computations
    have hf' : weight (f N * (X + 1)) = 4 := by
      rw [f_mul_p, weight, support_three_pow_one (N + 1) N 4 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]
      have e1 : (N + 1 : ℕ) ∉ ({N, 4, 0} : Finset ℕ) := by simp; omega
      have e2 : (N : ℕ) ∉ ({4, 0} : Finset ℕ) := by simp; omega
      have e3 : (4 : ℕ) ∉ ({0} : Finset ℕ) := by decide
      rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2,
        Finset.card_insert_of_notMem e3]
      simp
    have hg' : weight (g N * (X + 1)) = 4 := by
      rw [g_mul_p, weight, support_three_pow_one (N + 1) N 5 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]
      have e1 : (N + 1 : ℕ) ∉ ({N, 5, 0} : Finset ℕ) := by simp; omega
      have e2 : (N : ℕ) ∉ ({5, 0} : Finset ℕ) := by simp; omega
      have e3 : (5 : ℕ) ∉ ({0} : Finset ℕ) := by decide
      rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2,
        Finset.card_insert_of_notMem e3]
      simp
    have hfs : weight (f N) = 5 := by
      rw [weight, support_four_pow_one N 3 2 1 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]
      have e1 : (N : ℕ) ∉ ({3, 2, 1, 0} : Finset ℕ) := by simp; omega
      have e2 : (3 : ℕ) ∉ ({2, 1, 0} : Finset ℕ) := by decide
      have e3 : (2 : ℕ) ∉ ({1, 0} : Finset ℕ) := by decide
      have e4 : (1 : ℕ) ∉ ({0} : Finset ℕ) := by decide
      rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2,
        Finset.card_insert_of_notMem e3, Finset.card_insert_of_notMem e4]
      simp
    have hgs : weight (g N) = 6 := by
      rw [weight, support_five_pow_one N 4 3 2 1 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)]
      have e1 : (N : ℕ) ∉ ({4, 3, 2, 1, 0} : Finset ℕ) := by simp; omega
      have e2 : (4 : ℕ) ∉ ({3, 2, 1, 0} : Finset ℕ) := by decide
      have e3 : (3 : ℕ) ∉ ({2, 1, 0} : Finset ℕ) := by decide
      have e4 : (2 : ℕ) ∉ ({1, 0} : Finset ℕ) := by decide
      have e5 : (1 : ℕ) ∉ ({0} : Finset ℕ) := by decide
      rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2,
        Finset.card_insert_of_notMem e3, Finset.card_insert_of_notMem e4,
        Finset.card_insert_of_notMem e5]
      simp
    omega

end OMA.S_mo_103196

theorem OMA.solution : type_of% @OMA.S_mo_103196.main :=
  OMA.S_mo_103196.solution'
