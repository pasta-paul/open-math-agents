import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1
import Mathlib.Tactic

/-!
# A056777 converse: the case where `n` has at least three odd primes of odd exponent

`H2` of the reduction: if `n` and `n + 12` both satisfy the A056777 conditions
(`totient (n + 12) = totient n + 12` and `sigma (n + 12) = sigma n + 12`), both have at
least three prime factors, and `n` has at least three odd primes occurring to odd
exponents while `n + 12` has at most two, then no such `n` exists.

The argument: each odd prime with odd exponent contributes a factor of two to the
divisor sum, so `8 | sigma n`. The divisor-sum step then gives
`sigma (n + 12) = 4 mod 8`. The totient step gives `totient (n + 12) = 4 mod 8`, which
forces `n + 12` to be even with exactly one factor of two, whose odd part `m'` has
exactly two odd primes, both `3 mod 4` and squarefree. Then `16 | sigma m'`, so
`16 | sigma (n + 12)`, contradicting `sigma (n + 12) = 4 mod 8`.
-/

open scoped ArithmeticFunction.sigma
open Nat Finset ArithmeticFunction

/-- The sum of the first `2 * m + 2` powers of an odd prime is even: the terms pair up
as `p ^ (2 * i) * (1 + p)`. -/
theorem geom_odd_sum_two {p : ℕ} (ho : Odd p) (m : ℕ) :
    2 ∣ ∑ i ∈ Finset.range (2 * m + 2), p ^ i := by
  induction m with
  | zero =>
    have hsum : ∑ i ∈ Finset.range 2, p ^ i = 1 + p := by
      simp [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hsum]
    obtain ⟨c, hc⟩ := ho
    exact ⟨c + 1, by omega⟩
  | succ m ih =>
    have hsplit : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by ring
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : 2 ∣ p ^ (2 * m + 2) + p ^ (2 * m + 2 + 1) := by
      obtain ⟨c, hc⟩ := ho
      have h1p : 1 + p = 2 * (c + 1) := by omega
      have hre : p ^ (2 * m + 2) + p ^ (2 * m + 2 + 1) = p ^ (2 * m + 2) * (1 + p) := by
        rw [Nat.pow_succ]
        ring
      rw [hre, h1p]
      exact ⟨p ^ (2 * m + 2) * (c + 1), by ring⟩
    have hcomb : ((∑ i ∈ range (2 * m + 2), p ^ i) + p ^ (2 * m + 2)) + p ^ (2 * m + 2 + 1)
        = (∑ i ∈ range (2 * m + 2), p ^ i) + (p ^ (2 * m + 2) + p ^ (2 * m + 2 + 1)) := by
      abel
    rw [hcomb]
    exact dvd_add ih hpair

/-- The sum of the first `k + 1` powers of an odd prime is even when `k` is odd. -/
theorem geom_odd_sum_even {p : ℕ} (ho : Odd p) (k : ℕ) (hk : Odd k) :
    2 ∣ ∑ i ∈ Finset.range (k + 1), p ^ i := by
  obtain ⟨m, rfl⟩ := hk
  exact geom_odd_sum_two ho m

/-- A product over a finite set is divisible by `d ^ card` when every factor is. -/
theorem prod_dvd_pow_of_dvd {S : Finset ℕ} (f : ℕ → ℕ) (d : ℕ) (h : ∀ p ∈ S, d ∣ f p) :
    d ^ S.card ∣ ∏ p ∈ S, f p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have h1 : d ∣ f a := h a (Finset.mem_insert_self a S)
    have h2 : d ^ S.card ∣ ∏ p ∈ S, f p := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    rw [Nat.mul_comm (f a) (∏ p ∈ S, f p)]
    exact Nat.mul_dvd_mul h2 h1

/-- Each odd prime with an odd exponent contributes a factor of two to the divisor sum. -/
theorem two_pow_card_odd_exponents_dvd_sigma {n : ℕ} (hn : n ≠ 0) :
    2 ^ (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card ∣ σ 1 n := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [Nat.mul_one]
  let s := n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)
  let f (p : ℕ) := ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i
  change 2 ^ s.card ∣ ∏ p ∈ n.primeFactors, f p
  have hsub : s ⊆ n.primeFactors := Finset.filter_subset _ _
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset s n.primeFactors f hsub)
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have ⟨hmem, hp2, hexp⟩ := Finset.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have hodd := hprime.eq_two_or_odd.resolve_left hp2
  dsimp [f]
  exact geom_odd_sum_even (Nat.odd_iff.mpr hodd) _ hexp

/-- The totient of a number with at least `j` distinct odd prime factors is divisible
by `2 ^ j`. -/
theorem two_pow_dvd_totient_of_odd_primes {n : ℕ} (hn : n ≠ 0) (j : ℕ)
    (hj : j ≤ (n.primeFactors.filter fun p => p ≠ 2).card) : 2 ^ j ∣ φ n := by
  classical
  rw [Nat.totient_eq_prod_factorization hn]
  have hconv : n.factorization.prod (fun p k => p ^ (k - 1) * (p - 1))
      = ∏ p ∈ n.primeFactors, (fun p k => p ^ (k - 1) * (p - 1)) p (n.factorization p) := by
    simp [Finsupp.prod, hn]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (s := n.primeFactors)
    (p := fun p => p ≠ 2) (f := fun p => (fun p k => p ^ (k - 1) * (p - 1)) p (n.factorization p))
  rw [hconv, ← hsplit]
  -- the second factor (the prime 2 part) is harmless
  have h2dvd : 2 ^ (n.primeFactors.filter fun p => p ≠ 2).card
      ∣ ∏ p ∈ n.primeFactors.filter fun p => p ≠ 2,
        (fun p k => p ^ (k - 1) * (p - 1)) p (n.factorization p) := by
    refine prod_dvd_pow_of_dvd _ 2 ?_
    intro p hp
    have ⟨hmem, hp2⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hpodd : Odd p := by
      have := hprime.eq_two_or_odd.resolve_left hp2
      exact Nat.odd_iff.mpr this
    obtain ⟨c, hc⟩ := hpodd
    refine ⟨p ^ (n.factorization p - 1) * c, ?_⟩
    have hpm : p - 1 = 2 * c := by omega
    dsimp only
    rw [hpm]
    ring
  refine dvd_mul_of_dvd_left ?_ _
  exact dvd_trans (Nat.pow_dvd_pow 2 hj) h2dvd

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1.H2 := by
  intro n ha hlen1 hlen2 hrepeat hodd1 hodd2lo hodd2hi
  obtain ⟨hnp, hn1, ht, hs⟩ := ha
  have hne : n ≠ 0 := by omega
  -- 8 ∣ σ(n) from at least three odd primes of odd exponent
  have h8s : 8 ∣ σ 1 n := by
    have h := two_pow_card_odd_exponents_dvd_sigma hne
    have h3 : 3 ≤ (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card := hodd1
    exact (Nat.pow_dvd_pow 2 h3).trans h
  -- σ(n + 12) = 4 mod 8
  have h4s : σ 1 (n + 12) % 8 = 4 := by
    rw [hs]
    have : σ 1 n % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp h8s
    omega
  -- 8 ∣ φ(n) from at least three odd prime factors
  have h8t : 8 ∣ φ n := by
    refine two_pow_dvd_totient_of_odd_primes hne 3 ?_
    have hsub : (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p))
        ⊆ n.primeFactors.filter fun p => p ≠ 2 := by
      intro p hp
      have ⟨hmem, hp2, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hmem, hp2⟩
    calc 3 ≤ (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card := hodd1
      _ ≤ (n.primeFactors.filter fun p => p ≠ 2).card :=
          Finset.card_le_card hsub
  -- φ(n + 12) = 4 mod 8
  have h4t : φ (n + 12) % 8 = 4 := by
    rw [ht]
    have : φ n % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp h8t
    omega
  -- if n + 12 had three odd prime factors, its totient would be 0 mod 8: contradiction
  have hle2 : ((n + 12).primeFactors.filter fun p => p ≠ 2).card ≤ 2 := by
    by_contra hge
    have h3 : 3 ≤ ((n + 12).primeFactors.filter fun p => p ≠ 2).card := by omega
    have h8t2 : 8 ∣ φ (n + 12) :=
      two_pow_dvd_totient_of_odd_primes (show n + 12 ≠ 0 by omega) 3 h3
    have : φ (n + 12) % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp h8t2
    omega
  -- so n + 12 is even: it has at least three prime factors but at most two odd primes
  have h2dvd : 2 ∣ n + 12 := by
    by_contra hodd
    -- n + 12 is odd, so every prime factor is odd: the filter keeps the whole set
    have hfilter : (n + 12).primeFactors.filter fun p => p ≠ 2 = (n + 12).primeFactors := by
      refine Finset.filter_eq_self.mpr (fun p hp => ?_)
      intro hcon
      subst hcon
      exact hodd (Nat.mem_primeFactors.mp hp).2.1
    rw [hfilter] at hle2
    -- at most two distinct primes but at least three with multiplicity: the list
    -- must repeat, so n + 12 = p ^ k for some prime p and k ≥ 3
    have hset : (n + 12).primeFactors.card ≤ 2 := hle2
    -- a single prime power p ^ k with k ≥ 3 has totient (p - 1) * p ^ (k - 1)
    sorry
  sorry
