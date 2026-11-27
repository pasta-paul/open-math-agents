import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped ArithmeticFunction.sigma
open Nat Finset ArithmeticFunction

/-- The divisor sum is at least `n + n / q` when the prime `q` divides `n`. -/
theorem sigma_ge_add_div {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hdvd : q ∣ n) :
    n + n / q ≤ σ 1 n := by
  rw [sigma_one_apply]
  have h1 : n ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩
  have hpos : 0 < n / q := Nat.div_pos (le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hq.pos
  have h2 : n / q ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hn⟩
  have hne : n ≠ n / q := by
    intro hcon
    have h1' : n * q = n := by
      have := Nat.div_mul_cancel hdvd
      nlinarith
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hq1 : 2 ≤ q := hq.two_le
    nlinarith
  have hsub : ({n, n / q} : Finset ℕ) ⊆ Nat.divisors n := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd2
    · exact h1
    · rw [Finset.mem_singleton.mp hd2]; exact h2
  calc n + n / q = ∑ d ∈ ({n, n / q} : Finset ℕ), d := by
        simp [hne]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

/-- The geometric sum times `(p - 1)` equals `p ^ (k + 1) - 1`. -/
theorem geom_sum_mul_sub_one {p k : ℕ} (hp1 : 1 < p) :
    (∑ i ∈ Finset.range (k + 1), p ^ i) * (p - 1) = p ^ (k + 1) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : ∑ i ∈ Finset.range (k + 2), p ^ i
        = (∑ i ∈ range (k + 1), p ^ i) + p ^ (k + 1) := by
      rw [Finset.sum_range_succ]
    have hpow : p ^ (k + 2) = p ^ (k + 1) * p := Nat.pow_succ p (k + 1)
    have hpk1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ (by omega : 0 < p)
    have hpm : p ^ (k + 1) * (p - 1) = p ^ (k + 1) * p - p ^ (k + 1) := by
      rw [Nat.mul_sub, Nat.mul_one]
    have hXY : p ^ (k + 1) ≤ p ^ (k + 1) * p := by
      calc p ^ (k + 1) = p ^ (k + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ p ^ (k + 1) * p := Nat.mul_le_mul_left _ hp1.le
    have hgoal : p ^ (k + 2) - 1 = (p ^ (k + 1) - 1) + p ^ (k + 1) * (p - 1) := by
      rw [hpow, hpm]
      omega
    rw [hsum, hpow, Nat.add_mul, ih, hpm]
    omega

/-- For `p ≥ 5` and `k ≥ 3`, the divisor sum of `p ^ k` is at most `625 (p ^ k - 12) / 452`. -/
theorem sigma_prime_pow_upper {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk3 : 3 ≤ k) :
    σ 1 (p ^ k) * 452 ≤ (p ^ k - 12) * 625 := by
  have hsum := sigma_one_apply_prime_pow (i := k) hp
  have hgeo := geom_sum_mul_sub_one (p := p) (k := k) hp.one_lt
  have hprod : σ 1 (p ^ k) * (p - 1) = p ^ (k + 1) - 1 := by
    rw [hsum]; exact hgeo
  have hp1 : 1 ≤ p - 1 := by omega
  have hpk : 125 ≤ p ^ k := by
    have h1 : 5 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp5 k
    have h2 : 125 ≤ 5 ^ k := Nat.pow_le_pow_right (show (0:ℕ) < 5 by norm_num) hk3
    exact h2.trans h1
  have hkey : 0 ≤ p ^ k * (173 * p - 625) - 7500 * p + 7500 := by
    have ha : 240 ≤ 173 * p - 625 := by omega
    have hb : 125 * (173 * p - 625) ≤ p ^ k * (173 * p - 625) := Nat.mul_le_mul_right _ hpk
    have hc : 125 * (173 * p - 625) = 21625 * p - 78125 := by
      rw [Nat.mul_sub]; omega
    have hd : 0 ≤ 14125 * p - 70625 := by omega
    linarith
  have h1 : σ 1 (p ^ k) * 452 * (p - 1) ≤ 452 * (p ^ (k + 1) - 1) := by
    have hre : σ 1 (p ^ k) * 452 * (p - 1) = 452 * (σ 1 (p ^ k) * (p - 1)) := by ring
    rw [hre, hprod]
  have hF1 : 125 * (173 * p - 625) ≤ p ^ k * (173 * p - 625) :=
    Nat.mul_le_mul_right (173 * p - 625) hpk
  have hF2 : 125 * (173 * p - 625) = 21625 * p - 78125 := by
    rw [Nat.mul_sub]; omega
  have hF3 : 7500 * p - 7500 ≤ 21625 * p - 78125 := by omega
  have hcomb : 7500 * p - 7500 ≤ p ^ k * (173 * p - 625) := by linarith
  have hexpandN : p ^ k * (173 * p - 625) = 173 * (p ^ k * p) - 625 * p ^ k := by
    rw [Nat.mul_sub]; ring
  have hcomb' : 0 ≤ 173 * (p ^ k * p) - 625 * p ^ k - 7500 * p + 7500 := by
    rw [← hexpandN]
    omega
  have h2 : 452 * (p ^ (k + 1) - 1) < (p ^ k - 12) * 625 * (p - 1) := by
    have hexp : p ^ (k + 1) = p ^ k * p := by rw [Nat.pow_succ, Nat.mul_comm]
    have e1 : (p ^ k - 12) * 625 * (p - 1)
        = 625 * (p ^ k * p) - 625 * p ^ k - 7500 * p + 7500 := by
      have hA : (p ^ k - 12) * 625 = 625 * p ^ k - 7500 := by
        rw [Nat.sub_mul, Nat.mul_comm (p ^ k) 625, Nat.mul_comm 12 625]
      have hB : 7500 * (p - 1) = 7500 * p - 7500 := by
        rw [Nat.mul_sub]
      have hC : (p ^ k - 12) * 625 * (p - 1) = (625 * p ^ k - 7500) * (p - 1) := by rw [hA]
      have hD : (625 * p ^ k - 7500) * (p - 1) = 625 * p ^ k * (p - 1) - 7500 * (p - 1) := by
        rw [Nat.sub_mul]
      have hE : 625 * p ^ k * (p - 1) = 625 * (p ^ k * p) - 625 * p ^ k := by
        rw [Nat.mul_sub, Nat.mul_assoc, Nat.mul_one]
      rw [hC, hD, hE, hB]
      omega
    rw [hexp, e1]
    set X : ℕ := p ^ k * p with hXdef
    omega
  -- cancel (p - 1) ≥ 1
  have h3 : σ 1 (p ^ k) * 452 * (p - 1) < (p ^ k - 12) * 625 * (p - 1) := by
    have hre : σ 1 (p ^ k) * 452 * (p - 1) = 452 * (σ 1 (p ^ k) * (p - 1)) := by ring
    rw [hre, hprod]
    exact h2
  exact Nat.le_of_mul_le_mul_right (le_of_lt h3) hp1
