import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1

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
        rw [h1, h2]
    _ ≤ q ^ (n.factorization q - 1) * (q - 1) * (n / q ^ n.factorization q) := by
        exact Nat.mul_le_mul_left _ h3
    _ = n / q * (q - 1) := by rw [h4]; ring

/-- The divisor sum is at least `n + n / q` when the prime `q` divides `n`. -/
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
    -- n + 12 ≥ 12 > 1 so it has a prime factor: card ≥ 1
    have hcardpos : 0 < (n + 12).primeFactors.card := by
      by_contra hcon
      push_neg at hcon
      have h12 : 1 < n + 12 := by omega
      obtain ⟨r, hr, hdvd⟩ := Nat.exists_prime_and_dvd (show n + 12 ≠ 1 by omega)
      have hmem : r ∈ (n + 12).primeFactors := Nat.mem_primeFactors.mpr ⟨hr, ⟨hdvd, by omega⟩⟩
      have : 0 < (n + 12).primeFactors.card := Finset.card_pos.mpr ⟨r, hmem⟩
      omega
    rcases Nat.lt_or_ge (n + 12).primeFactors.card 2 with hlt | heq2
    · -- card = 1: n + 12 is a prime power p ^ k with k ≥ 3
      have hcard1 : (n + 12).primeFactors.card = 1 := by omega
      obtain ⟨p, hset1⟩ : ∃ p, (n + 12).primeFactors = {p} := Finset.card_eq_one.mp hcard1
      have hmem : p ∈ (n + 12).primeFactors := by rw [hset1]; simp
      have hqp : p.Prime := (Nat.mem_primeFactors.mp hmem).1
      have hpdvd : p ∣ n + 12 := (Nat.mem_primeFactors.mp hmem).2.1
      have hfact : (n + 12).factorization = Finsupp.single p ((n + 12).factorization p) := by
        refine Finsupp.ext (fun r => ?_)
        by_cases hr : r = p
        · subst hr; simp [Finsupp.single_apply]
        · rw [Finsupp.single_apply, if_neg (Ne.symm hr)]
          have hnot : r ∉ (n + 12).primeFactors := by rw [hset1]; simp [hr]
          have hz : (n + 12).factorization r = 0 := Finsupp.notMem_support_iff.mp hnot
          rw [hz]
      have hpe : n + 12 = p ^ (n + 12).factorization p :=
        Nat.eq_pow_of_factorization_eq_single (by omega) hfact
      -- k ≥ 3 from hlen2: the primeFactorsList of p ^ k is replicate k p
      have hk3 : 3 ≤ (n + 12).factorization p := by
        have hlen : (n + 12).primeFactorsList.length = (n + 12).factorization p := by
          rw [hpe, hqp.primeFactorsList_pow]
          simp
        omega
      -- p ≥ 5: φ(n + 12) = (p - 1) * p ^ (k - 1) ≡ 4 mod 8 with p ^ (k - 1) odd
      -- forces p - 1 ≡ 4 mod 8, so p ≡ 5 mod 8 and p ≥ 5
      have hp5 : 5 ≤ p := by
        have hphi : φ (n + 12) = p ^ ((n + 12).factorization p - 1) * (p - 1) := by
          conv_lhs => rw [hpe]
          rw [Nat.totient_prime_pow hqp (by omega)]
        rw [hphi] at h4t
        have hpodd1 : Odd (p ^ ((n + 12).factorization p - 1)) := by
          exact Nat.Odd.pow (by omega : Odd p) _
        obtain ⟨c, hc⟩ := hpodd1
        -- (p - 1) * (2c + 1) ≡ 4 mod 8 with 2c + 1 odd forces p - 1 ≡ 4 mod 8
        have hmod : (2 * c + 1) * (p - 1) % 8 = 4 := by
          rw [← hc]; exact h4t
        have h4dvd : 4 ∣ (2 * c + 1) * (p - 1) := by omega
        have hcoprime4 : (4 : ℕ).Coprime (2 * c + 1) := by
          refine Nat.coprime_of_dvd ?_
          intro d hd1 hd2
          have hd4 : d ∣ 4 := hd1
          interval_cases d <;> omega
        have hp4 : 4 ∣ (p - 1) := by
          exact Nat.Coprime.dvd_of_dvd_mul_right hcoprime4 h4dvd
        -- p - 1 = 4f and (p - 1)(2c + 1) = 8j + 4 forces f odd, so p ≡ 5 mod 8
        obtain ⟨f, hf⟩ := hp4
        obtain ⟨j, hj⟩ : ∃ j, (p - 1) * (2 * c + 1) = 8 * j + 4 := by omega
        have hfeq : 4 * f * (2 * c + 1) = 8 * j + 4 := by rw [← hf]; omega
        have hfodd : Odd f := by
          by_contra hcon
          have hev : Even f := Nat.not_odd_iff_even.mp hcon
          obtain ⟨e, he⟩ := hev
          rw [he] at hfeq
          have h2 : (2 * e) * (2 * c + 1) = 4 * j + 2 := by omega
          have h3 : e * (2 * c + 1) % 2 = 1 := by omega
          have h4 : e * (2 * c + 1) % 2 = 0 := by
            obtain ⟨g, hg⟩ := h2
            exact hg ▸ rfl
          omega
        obtain ⟨e, he⟩ := hfodd
        have h1 : p - 1 = 4 * (2 * e + 1) := by rw [he]; omega
        have h2 : p - 1 = 8 * e + 4 := by omega
        omega
      -- n = p ^ k - 12 is odd and ≥ 1
      have hne : n ≠ 0 := by omega
      -- n has a prime factor q ≥ 3 (n is odd and ≥ 2)
      have hq3 : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ 3 ≤ q := by
        have hn1 : 1 < n := by omega
        obtain ⟨q, hqp2, hqd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
        refine ⟨q, hqp2, hqd, ?_⟩
        by_contra hcon
        have hq2 : q = 2 := by omega
        have hoddn : Odd n := by
          have h1 : Odd (p ^ (n + 12).factorization p) := by
            apply Nat.odd_pow.mpr
            exact ⟨hqp.ne_zero, by omega⟩
          have h2 : n = p ^ (n + 12).factorization p - 12 := by omega
          obtain ⟨d, hd⟩ := h1
          refine ⟨d - 6, ?_⟩
          have h3 : p ^ (n + 12).factorization p = 2 * d + 1 := hd
          omega
        have h2dvd : 2 ∣ n := by rw [hq2]; exact hqd
        exact hoddn.not (Nat.even_iff.mp h2dvd)  -- hmm
      -- φ(n) ≤ (2/3) n from totient_le_sub_div with q ≥ 3
      obtain ⟨q, hqp2, hqd, hq3⟩ := hq3
      have hphiub : φ n * 3 ≤ 2 * n := by
        have h1 := totient_le_sub_div (n := n) (q := q) hne hqp2 hqd
        have h2 : n / q * (q - 1) * 3 ≤ 2 * n := by
          have h4 : n = q * (n / q) := Nat.mul_div_cancel' hqd
          have h5 : 3 * (q - 1) ≤ 2 * q := by omega
          nlinarith [h1, h4, h5]
        omega
      -- φ(n) = n - p ^ (k - 1)
      have hphieq : φ n = n - p ^ ((n + 12).factorization p - 1) := by
        have h1 : φ (n + 12) = p ^ ((n + 12).factorization p - 1) * (p - 1) := by
          rw [hpe, Nat.totient_prime_pow hqp (by omega)]
        have h2 : p ^ ((n + 12).factorization p - 1) * (p - 1) = p ^ (n + 12).factorization p - p ^ ((n + 12).factorization p - 1) := by
          have h3 : p ^ (n + 12).factorization p = p ^ ((n + 12).factorization p - 1) * p := by
            rw [Nat.pow_succ, Nat.mul_comm]
          rw [h3]; ring
        rw [ht] at h1
        have h4 : φ n + 12 = n + 12 - p ^ ((n + 12).factorization p - 1) := by
          rw [h1, h2, hpe]
        omega
      -- n ≤ 3 * p ^ (k - 1) ⇒ p ^ (k - 1) * (p - 3) ≤ 12 — contradiction with p ≥ 5, k ≥ 3
      have hcontr : p ^ ((n + 12).factorization p - 1) * (p - 3) ≤ 12 := by
        have h1 : n - p ^ ((n + 12).factorization p - 1) ≤ (2 / 3) * n := by
          rw [← hphieq]; exact hphiub
        have h2 : n ≤ 3 * p ^ ((n + 12).factorization p - 1) := by nlinarith [h1]
        have h3 : p ^ (n + 12).factorization p - 12 ≤ 3 * p ^ ((n + 12).factorization p - 1) := by omega
        have h4 : p ^ (n + 12).factorization p = p ^ ((n + 12).factorization p - 1) * p := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hfin : 50 ≤ p ^ ((n + 12).factorization p - 1) * (p - 3) := by
        have h1 : 25 ≤ p ^ ((n + 12).factorization p - 1) := by
          have hk2 : 2 ≤ (n + 12).factorization p - 1 := by omega
          have hbase : 5 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp5 2
          have hexp : p ^ 2 ≤ p ^ ((n + 12).factorization p - 1) := Nat.pow_le_pow_right hk2
          have h25 : (25 : ℕ) ≤ 5 ^ 2 := by norm_num
          omega
        have h2 : 2 ≤ p - 3 := by omega
        have h3 : 25 * 2 ≤ p ^ ((n + 12).factorization p - 1) * (p - 3) := Nat.mul_le_mul h1 h2
        omega
      omega
    · -- card = 2: n + 12 = p ^ a * q ^ b with a + b ≥ 3
      sorry
  sorry
