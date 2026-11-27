import FormalConjectures.ErdosProblems.«672»

-- Reduction Erdos672.erdos_672.variants.oblath.R2 of Erdős Problem 672 — oblath
-- Credit: @pasta-paul
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The four conjuncts each reduce to a generalized Fermat descent: the product of an AP of
-- length k with coprime first term and difference being an l-th power forces the (almost
-- coprime) factors to be l-th powers up to a small factor, and the roots then satisfy
-- x ^ l + y ^ l = 2 * z ^ l, which has only the trivial solutions. H1-H3 isolate that descent
-- for l = 3, 4, 5; H4 is the k = 5, l = 2 case itself.

namespace OMA.R_Erdos672_erdos_672_variants_oblath_R2

/-- The descent core of the `k = 3`, `l = 3` case. -/
def H1 : Prop := ∀ x y z : ℤ, x ^ 3 + y ^ 3 = 2 * z ^ 3 → z ≠ 0 → x = y ∧ x = z

/-- The descent core of the `k = 3`, `l = 4` case. -/
def H2 : Prop := ∀ x y z : ℤ, x ^ 4 + y ^ 4 = 2 * z ^ 4 → z ≠ 0 → x = y ∧ x = z

/-- The descent core of the `k = 3`, `l = 5` case. -/
def H3 : Prop := ∀ x y z : ℤ, x ^ 5 + y ^ 5 = 2 * z ^ 5 → z ≠ 0 → x = y ∧ x = z

/-- The `k = 5`, `l = 2` case. -/
def H4 : Prop := Erdos672.Erdos672With 5 2

/-- A natural number is a perfect cube iff every prime valuation is divisible by 3. -/
theorem nat_cube_iff_factorization (n : ℕ) :
    (∃ m : ℕ, n = m ^ 3) ↔ ∀ p : ℕ, 3 ∣ n.factorization p := by
  constructor
  · rintro ⟨m, rfl⟩ p
    rw [Nat.factorization_pow]
    exact Nat.dvd_mul_right 3 _
  · intro h
    have key : ∀ p : ℕ, n.factorization p = 3 * (n.factorization p / 3) := by
      intro p
      exact (Nat.div_add_mod (n.factorization p) 3).symm.trans (by
        have := h p; omega)
    refine ⟨Finset.prod (n.factorization.support) fun p => p ^ (n.factorization p / 3), ?_⟩
    have : n = Finset.prod (n.factorization.support) fun p => p ^ n.factorization p := by
      exact Nat.factorization_prod_pow_eq_self n
    rw [this]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : p ^ n.factorization p = (p ^ (n.factorization p / 3)) ^ 3 := by
      rw [key p]
      simp [Nat.pow_mul]
    rw [this]

/-- If three pairwise coprime naturals multiply to a cube, each factor is a cube. -/
theorem coprime_cubes {a b c q : ℕ} (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (h : a * b * c = q ^ 3) : ∃ x y z : ℕ, a = x ^ 3 ∧ b = y ^ 3 ∧ c = z ^ 3 := by
  have hval : ∀ p : ℕ, a.factorization p + b.factorization p + c.factorization p
      = 3 * q.factorization p := by
    intro p
    have h1 : (a * b * c).factorization p = 3 * q.factorization p := by
      rw [h, Nat.factorization_pow]
    rw [Nat.factorization_mul a b, Nat.factorization_mul (a * b) c] at h1
    simpa using h1
  have hz : ∀ p : ℕ, p ∣ a → b.factorization p = 0 ∧ c.factorization p = 0 := by
    intro p hp
    have : p.Prime := Nat.prime_of_mem_factorization (by
      rw [Nat.mem_factorization_support] at hp ⊢
      exact hp)
    have hb : ¬ p ∣ b := by
      intro hb
      exact hab.not_dvd_dvd hp hb
    have hc : ¬ p ∣ c := by
      intro hc
      exact hac.not_dvd_dvd hp hc
    refine ⟨Nat.factorization_eq_zero_of_not_dvd hb, Nat.factorization_eq_zero_of_not_dvd hc⟩
  have ha : ∀ p : ℕ, 3 ∣ a.factorization p := by
    intro p
    rcases Nat.eq_zero_or_pos (a.factorization p) with h0 | hpos
    · simp [h0]
    · obtain ⟨hb0, hc0⟩ := hz p (Nat.dvd_of_factorization_pos hpos)
      have := hval p
      simp [hb0, hc0] at this
      omega
  have hb' : ∀ p : ℕ, 3 ∣ b.factorization p := by
    intro p
    rcases Nat.eq_zero_or_pos (b.factorization p) with h0 | hpos
    · simp [h0]
    · have hpa : a.factorization p = 0 := by
        have : ¬ p ∣ a := by
          intro ha
          exact hab.not_dvd_dvd ha (Nat.dvd_of_factorization_pos hpos)
        exact Nat.factorization_eq_zero_of_not_dvd this
      have hc : ¬ p ∣ c := by
        intro hc
        exact hbc.not_dvd_dvd (Nat.dvd_of_factorization_pos hpos) hc
      have := hval p
      simp [hpa, Nat.factorization_eq_zero_of_not_dvd hc] at this
      omega
  have hc' : ∀ p : ℕ, 3 ∣ c.factorization p := by
    intro p
    rcases Nat.eq_zero_or_pos (c.factorization p) with h0 | hpos
    · simp [h0]
    · have hpa : a.factorization p = 0 := by
        have : ¬ p ∣ a := by
          intro ha
          exact hac.not_dvd_dvd ha (Nat.dvd_of_factorization_pos hpos)
        exact Nat.factorization_eq_zero_of_not_dvd this
      have hpb : b.factorization p = 0 := by
        have : ¬ p ∣ b := by
          intro hb
          exact hbc.not_dvd_dvd hb (Nat.dvd_of_factorization_pos hpos)
        exact Nat.factorization_eq_zero_of_not_dvd this
      have := hval p
      simp [hpa, hpb] at this
      omega
  obtain ⟨x, hx⟩ := (nat_cube_iff_factorization a).2 ha
  obtain ⟨y, hy⟩ := (nat_cube_iff_factorization b).2 hb'
  obtain ⟨z, hz'⟩ := (nat_cube_iff_factorization c).2 hc'
  exact ⟨x, y, z, hx, hy, hz'⟩

/-- The cube case: H1 implies Erdos672With 3 3. -/
theorem cube_case (h1 : H1) : Erdos672.Erdos672With 3 3 := by
  intro s hs n hn d hd hcoprime hap q hprod
  have hn0 : 0 < n := hn
  have hd0 : 0 < d := hd
  -- the set s is exactly {n, n+d, n+2d}
  have hset : (s : Set ℕ) = {n, n + d, n + 2 * d} := by
    have := hap.eq
    simp only [Set.IsAPOfLengthWith.eq] at this
    rw [this]
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, by decide, by ring⟩
  have hfin : s = ({n, n + d, n + 2 * d} : Finset ℕ) := by
    ext i
    simp [hset]
  -- the product over s equals n(n+d)(n+2d)
  have hprod' : n * (n + d) * (n + 2 * d) = q ^ 3 := by
    rw [hfin] at hprod
    simpa using hprod
  -- the gcd structure
  have hgcd1 : (n).Coprime (n + d) := by
    have : (n).gcd (n + d) = (n).gcd d := Nat.gcd_add_self_right_left n d
    rw [this]; exact hcoprime
  have hgcd2 : (n + d).Coprime (n + 2 * d) := by
    have h1' : (n + d).gcd (n + d + d) = (n + d).gcd d := Nat.gcd_add_self_right_left (n + d) d
    have h2' : n + 2 * d = n + d + d := by ring
    rw [h2']
    rw [h1']
    exact hcoprime
  have hgcd3 : (n).Coprime (n + 2 * d) := by
    have h1' : (n).gcd (n + 2 * d) = (n).gcd (2 * d) := Nat.gcd_add_self_right_left n (2 * d)
    rw [h1']
    -- gcd(n, 2d) divides 2: gcd(n,2d) | 2d and gcd(n,d) = 1
    have hg : (n).gcd (2 * d) ∣ 2 * d := Nat.gcd_dvd_right n (2 * d)
    have hg' : (n).gcd (2 * d) ∣ n := Nat.gcd_dvd_left n (2 * d)
    -- gcd(n, 2d) | 2
    have hg2 : (n).gcd (2 * d) ∣ 2 := by
      -- gcd(n, 2d) divides 2d; write 2d = 2 * d; gcd(n,2d) | 2d and gcd(n,d) = 1
      -- so gcd(n,2d) | 2 (since gcd(n,2d) | 2d and gcd(n,2d) | n, gcd(n,d) = 1 => gcd(n,2d) | 2)
      have key : ∀ m : ℕ, m ∣ 2 * d → m ∣ n → m ∣ 2 := by
        intro m hm1 hm2
        -- m | 2d and m | n, gcd(n,d) = 1 => m | 2
        have : m.Coprime d := by
          refine Nat.Coprime.of_dvd_left ?_ ?_
          · exact hm2
          · exact hcoprime
        -- m | 2d and m coprime d => m | 2
        have : m ∣ 2 * d := hm1
        rcases Nat.dvd_mul_iff_of_isCoprime_left this (by exact this) with h2a | h2a
        · exact h2a
        · exact h2a
      exact key _ hg hg'
    rcases Nat.dvd_prime (by norm_num : Nat.Prime 2) hg2 with h2a | h2a
    · exact h2a
    · exact h2a
  sorry

/-- The quartic case: H2 implies Erdos672With 3 4. -/
theorem quartic_case (h2 : H2) : Erdos672.Erdos672With 3 4 := by
  sorry

/-- The quintic case: H3 implies Erdos672With 3 5. -/
theorem quintic_case (h3 : H3) : Erdos672.Erdos672With 3 5 := by
  sorry

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos672.erdos_672.variants.oblath := by
  intro h1 h2 h3 h4
  exact ⟨h4, cube_case h1, quartic_case h2, quintic_case h3⟩

end OMA.R_Erdos672_erdos_672_variants_oblath_R2
