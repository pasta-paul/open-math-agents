import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Nat Finset

/-- If the prime `q` divides `n` then `φ n ≤ n / q * (q - 1)`. -/
theorem totient_le_sub_div {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hdvd : q ∣ n) :
    φ n ≤ n / q * (q - 1) := by
  have ha1 : 1 ≤ n.factorization q := by
    have h0 : 0 < n.factorization q := hq.factorization_pos_of_dvd hn hdvd
    omega
  have hdvd1 : q ^ n.factorization q ∣ n := (hq.pow_dvd_iff_le_factorization hn).mpr (le_refl _)
  have hnm : q ^ n.factorization q * (n / q ^ n.factorization q) = n :=
    Nat.mul_div_cancel' hdvd1
  have hnotdvd : ¬ q ∣ n / q ^ n.factorization q := by
    intro hcon
    have h1 : q ^ (n.factorization q + 1) ∣ n := by
      have h2 : q ^ (n.factorization q + 1) ∣ q ^ n.factorization q * (n / q ^ n.factorization q) := by
        rw [Nat.pow_succ]
        exact Nat.mul_dvd_mul_left (q ^ n.factorization q) hcon
      rwa [hnm] at h2
    have h3 : n.factorization q + 1 ≤ n.factorization q :=
      (hq.pow_dvd_iff_le_factorization hn).mp h1
    omega
  have hposm : 0 < n / q ^ n.factorization q :=
    Nat.div_pos (le_of_dvd (Nat.pos_of_ne_zero hn) hdvd1)
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_pow _ _ hq.pos))
  have hcop : (q ^ n.factorization q).Coprime (n / q ^ n.factorization q) :=
    (Nat.coprime_pow_left_iff (show 0 < n.factorization q by omega) q _).mpr
      (hq.coprime_iff_not_dvd.mpr hnotdvd)
  have h1 : φ n = φ (q ^ n.factorization q) * φ (n / q ^ n.factorization q) := by
    have h0 : n = q ^ n.factorization q * (n / q ^ n.factorization q) := hnm.symm
    conv_lhs => rw [h0]
    exact Nat.totient_mul hcop
  have h2 : φ (q ^ n.factorization q) = q ^ (n.factorization q - 1) * (q - 1) := by
    rw [Nat.totient_prime_pow hq (show 0 < n.factorization q by omega)]
  have h3 : φ (n / q ^ n.factorization q) ≤ n / q ^ n.factorization q := Nat.totient_le _
  have h4 : n / q = q ^ (n.factorization q - 1) * (n / q ^ n.factorization q) := by
    have h7 : q ^ n.factorization q = q * q ^ (n.factorization q - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ha1]
      rw [Nat.pow_succ']
    have h8 : n = q * (q ^ (n.factorization q - 1) * (n / q ^ n.factorization q)) := by
      conv_lhs => rw [hnm.symm]
      rw [h7, Nat.mul_assoc]
    conv_lhs => rw [h8]
    rw [Nat.mul_div_cancel_left _ hq.pos]
  calc φ n = q ^ (n.factorization q - 1) * (q - 1) * φ (n / q ^ n.factorization q) := by
        rw [h1, h2]; ring
    _ ≤ q ^ (n.factorization q - 1) * (q - 1) * (n / q ^ n.factorization q) := by
        exact Nat.mul_le_mul_left _ h3
    _ = n / q * (q - 1) := by rw [h4]; ring
