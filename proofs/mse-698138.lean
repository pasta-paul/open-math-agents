import OMAStatements.S_mse_698138

/-!
# mse-698138: factor criterion for a twin prime pair

For positive `k`, the pair `6k-1, 6k+1` is a twin prime pair exactly when `k` avoids
the four forms `6ab +- a +- b` with `a, b > 0`. Each excluded form expands to a
nontrivial factorization of one member of the pair: `k = 6ab+a+b` gives
`6k+1 = (6a+1)(6b+1)`, `k = 6ab-a-b` gives `6k+1 = (6a-1)(6b-1)`, `k = 6ab+a-b` gives
`6k-1 = (6a-1)(6b+1)`, and `k = 6ab-a+b` gives `6k-1 = (6a+1)(6b-1)` — so an excluded
`k` forces a member of the pair composite. Conversely, a factorization `6k-1 = a*b`
with both factors non-units: reducing to `|a| * |b|` (both positive, both non-units),
both are coprime to 6, hence congruent to 1 or 5 modulo 6; the residue of the product
must match `6k-1 = 5 (mod 6)`, which leaves only the pairs (1,5) and (5,1), and
expanding `(6u+1)(6v-1)` or `(6u-1)(6v+1)` gives the excluded forms `k = 6uv - u + v`
and `k = 6uv + u - v`. The same for `6k+1 = 1 (mod 6)` leaves (1,1) and (5,5), giving
`k = 6uv + u + v` and `k = 6uv - u - v`. The mod-6 residue arithmetic is closed by
`omega`; primality on the integers goes through `Irreducible` via
`irreducible_iff_prime`.

Credit: @pasta-paul.
-/

namespace OMA.S_mse_698138

/-- A positive integer greater than 1 is not a unit. -/
theorem notUnit_of_one_lt (x : ℤ) (hx : 1 < x) : ¬IsUnit x := by
  intro hu
  rcases (Int.isUnit_iff).mp hu with h | h <;> omega

/-- Backward step for `6*k - 1`: a factorization into two positive non-units forces
an excluded form. -/
theorem back1 (k a b : ℤ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hprod : 6*k - 1 = a * b) (hna : ¬IsUnit a) (hnb : ¬IsUnit b) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧
      (k = 6*x*y+x+y ∨ k = 6*x*y-x-y ∨ k = 6*x*y+x-y ∨ k = 6*x*y-x+y) := by
  have hane : a ≠ 1 := fun h => hna (by rw [h]; exact isUnit_one)
  have hbne : b ≠ 1 := fun h => hnb (by rw [h]; exact isUnit_one)
  have ha1 : 1 < a := by omega
  have hb1 : 1 < b := by omega
  have hbnd : 0 ≤ a % 6 ∧ a % 6 < 6 :=
    ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a (by norm_num)⟩
  have ha2 : a % 2 ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h
    have hd : 2 ∣ a * b := ⟨c * b, by rw [hc]; ring⟩
    rw [← hprod] at hd
    have h0 : (6*k - 1) % 2 = 0 := Int.emod_eq_zero_of_dvd hd
    have h1 : (6*k - 1) % 2 = 1 := by omega
    omega
  have ha3 : a % 3 ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h
    have hd : 3 ∣ a * b := ⟨c * b, by rw [hc]; ring⟩
    rw [← hprod] at hd
    have h0 : (6*k - 1) % 3 = 0 := Int.emod_eq_zero_of_dvd hd
    have h1 : (6*k - 1) % 3 = 2 := by omega
    omega
  have hcases : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5 := by
    omega
  have hresa : a % 6 = 1 ∨ a % 6 = 5 := by
    rcases hcases with h | h | h | h | h | h
    · exact absurd (show a % 2 = 0 by omega) ha2
    · exact Or.inl h
    · exact absurd (show a % 2 = 0 by omega) ha2
    · exact absurd (show a % 3 = 0 by omega) ha3
    · exact absurd (show a % 2 = 0 by omega) ha2
    · exact Or.inr h
  have hbnd2 : 0 ≤ b % 6 ∧ b % 6 < 6 :=
    ⟨Int.emod_nonneg b (by omega), Int.emod_lt_of_pos b (by norm_num)⟩
  have hb2 : b % 2 ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h
    have hd : 2 ∣ a * b := ⟨a * c, by rw [hc]; ring⟩
    rw [← hprod] at hd
    have h0 : (6*k - 1) % 2 = 0 := Int.emod_eq_zero_of_dvd hd
    have h1 : (6*k - 1) % 2 = 1 := by omega
    omega
  have hb3 : b % 3 ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h
    have hd : 3 ∣ a * b := ⟨a * c, by rw [hc]; ring⟩
    rw [← hprod] at hd
    have h0 : (6*k - 1) % 3 = 0 := Int.emod_eq_zero_of_dvd hd
    have h1 : (6*k - 1) % 3 = 2 := by omega
    omega
  have hcases2 : b % 6 = 0 ∨ b % 6 = 1 ∨ b % 6 = 2 ∨ b % 6 = 3 ∨ b % 6 = 4 ∨ b % 6 = 5 := by
    omega
  have hresb : b % 6 = 1 ∨ b % 6 = 5 := by
    rcases hcases2 with h | h | h | h | h | h
    · exact absurd (show b % 2 = 0 by omega) hb2
    · exact Or.inl h
    · exact absurd (show b % 2 = 0 by omega) hb2
    · exact absurd (show b % 3 = 0 by omega) hb3
    · exact absurd (show b % 2 = 0 by omega) hb2
    · exact Or.inr h
  rcases hresa with hra | hra <;> rcases hresb with hrb | hrb
  · -- a ≡ 1, b ≡ 1 (mod 6): (a*b) % 6 = 1 but (6*k-1) % 6 = 5 — contradiction
    have h5 : (6*k - 1) % 6 = 5 := by omega
    rw [hprod] at h5
    rw [Int.mul_emod] at h5
    rw [hra, hrb] at h5
    norm_num at h5
  · -- a ≡ 1, b ≡ 5: a = 6u + 1 with u = a/6, b = 6v - 1 with v = (b+1)/6
    -- 6k - 1 = (6u+1)(6v-1) = 36uv - 6u + 6v - 1  →  k = 6uv - u + v  (form 4)
    have hda : 6 * (a/6) + a % 6 = a := Int.mul_ediv_add_emod a 6
    have hdb : 6 * (b/6) + b % 6 = b := Int.mul_ediv_add_emod b 6
    have hu0 : 0 < a/6 := by omega
    have hv0 : 0 < (b+1)/6 := by omega
    set u := a/6 with hu
    set v := (b+1)/6 with hv
    have hax : a = 6*u + 1 := by omega
    have hby : b = 6*v - 1 := by omega
    rw [hax, hby] at hprod
    have hexp : (6*u + 1) * (6*v - 1) = 36*(u*v) - 6*u + 6*v - 1 := by ring
    have h1 : 6*k = 36*(u*v) - 6*u + 6*v := by omega
    refine ⟨u, v, hu0, hv0, Or.inr (Or.inr (Or.inr ?_))⟩
    have h2 : k*6 = (6*(u*v) - u + v)*6 := by omega
    have h3 : k = 6*(u*v) - u + v := Int.eq_of_mul_eq_mul_right (by norm_num) h2
    rw [h3]; ring
  · -- a ≡ 5, b ≡ 1: a = 6u - 1 with u = (a+1)/6, b = 6v + 1 with v = b/6
    -- 6k - 1 = (6u-1)(6v+1) = 36uv + 6u - 6v - 1  →  k = 6uv + u - v  (form 3)
    have hda : 6 * (a/6) + a % 6 = a := Int.mul_ediv_add_emod a 6
    have hdb : 6 * (b/6) + b % 6 = b := Int.mul_ediv_add_emod b 6
    have hu0 : 0 < (a+1)/6 := by omega
    have hv0 : 0 < b/6 := by omega
    set u := (a+1)/6 with hu
    set v := b/6 with hv
    have hax : a = 6*u - 1 := by omega
    have hby : b = 6*v + 1 := by omega
    rw [hax, hby] at hprod
    have hexp : (6*u - 1) * (6*v + 1) = 36*(u*v) + 6*u - 6*v - 1 := by ring
    have h1 : 6*k = 36*(u*v) + 6*u - 6*v := by omega
    refine ⟨u, v, hu0, hv0, Or.inr (Or.inr (Or.inl ?_))⟩
    have h2 : k*6 = (6*(u*v) + u - v)*6 := by omega
    have h3 : k = 6*(u*v) + u - v := Int.eq_of_mul_eq_mul_right (by norm_num) h2
    rw [h3]; ring
  · -- a ≡ 5, b ≡ 5 (mod 6): (a*b) % 6 = 1 but (6*k-1) % 6 = 5 — contradiction
    have h5 : (6*k - 1) % 6 = 5 := by omega
    rw [hprod] at h5
    rw [Int.mul_emod] at h5
    rw [hra, hrb] at h5
    norm_num at h5

/-- Backward step for `6*k + 1`: a factorization into two positive non-units forces
an excluded form. -/
theorem back2 (k a b : ℤ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hprod : 6*k + 1 = a * b) (hna : ¬IsUnit a) (hnb : ¬IsUnit b) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧
      (k = 6*x*y+x+y ∨ k = 6*x*y-x-y ∨ k = 6*x*y+x-y ∨ k = 6*x*y-x+y) := by
  have hane : a ≠ 1 := fun h => hna (by rw [h]; exact isUnit_one)
  have hbne : b ≠ 1 := fun h => hnb (by rw [h]; exact isUnit_one)
  have ha1 : 1 < a := by omega
  have hb1 : 1 < b := by omega
  have hbnd : 0 ≤ a % 6 ∧ a % 6 < 6 :=
    ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a (by norm_num)⟩
  have ha2 : a % 2 ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h
    have hd : 2 ∣ a * b := ⟨c * b, by rw [hc]; ring⟩
    rw [← hprod] at hd
    have h0 : (6*k + 1) % 2 = 0 := Int.emod_eq_zero_of_dvd hd
    have h1 : (6*k + 1) % 2 = 1 := by omega
    omega
  have ha3 : a % 3 ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h
    have hd : 3 ∣ a * b := ⟨c * b, by rw [hc]; ring⟩
    rw [← hprod] at hd
    have h0 : (6*k + 1) % 3 = 0 := Int.emod_eq_zero_of_dvd hd
    have h1 : (6*k + 1) % 3 = 1 := by omega
    omega
  have hcases : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5 := by
    omega
  have hresa : a % 6 = 1 ∨ a % 6 = 5 := by
    rcases hcases with h | h | h | h | h | h
    · exact absurd (show a % 2 = 0 by omega) ha2
    · exact Or.inl h
    · exact absurd (show a % 2 = 0 by omega) ha2
    · exact absurd (show a % 3 = 0 by omega) ha3
    · exact absurd (show a % 2 = 0 by omega) ha2
    · exact Or.inr h
  have hbnd2 : 0 ≤ b % 6 ∧ b % 6 < 6 :=
    ⟨Int.emod_nonneg b (by omega), Int.emod_lt_of_pos b (by norm_num)⟩
  have hb2 : b % 2 ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h
    have hd : 2 ∣ a * b := ⟨a * c, by rw [hc]; ring⟩
    rw [← hprod] at hd
    have h0 : (6*k + 1) % 2 = 0 := Int.emod_eq_zero_of_dvd hd
    have h1 : (6*k + 1) % 2 = 1 := by omega
    omega
  have hb3 : b % 3 ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h
    have hd : 3 ∣ a * b := ⟨a * c, by rw [hc]; ring⟩
    rw [← hprod] at hd
    have h0 : (6*k + 1) % 3 = 0 := Int.emod_eq_zero_of_dvd hd
    have h1 : (6*k + 1) % 3 = 1 := by omega
    omega
  have hcases2 : b % 6 = 0 ∨ b % 6 = 1 ∨ b % 6 = 2 ∨ b % 6 = 3 ∨ b % 6 = 4 ∨ b % 6 = 5 := by
    omega
  have hresb : b % 6 = 1 ∨ b % 6 = 5 := by
    rcases hcases2 with h | h | h | h | h | h
    · exact absurd (show b % 2 = 0 by omega) hb2
    · exact Or.inl h
    · exact absurd (show b % 2 = 0 by omega) hb2
    · exact absurd (show b % 3 = 0 by omega) hb3
    · exact absurd (show b % 2 = 0 by omega) hb2
    · exact Or.inr h
  rcases hresa with hra | hra <;> rcases hresb with hrb | hrb
  · -- a ≡ 1, b ≡ 1: a = 6u + 1 with u = a/6, b = 6v + 1 with v = b/6
    -- 6k + 1 = (6u+1)(6v+1) = 36uv + 6u + 6v + 1  →  k = 6uv + u + v  (form 1)
    have hda : 6 * (a/6) + a % 6 = a := Int.mul_ediv_add_emod a 6
    have hdb : 6 * (b/6) + b % 6 = b := Int.mul_ediv_add_emod b 6
    have hu0 : 0 < a/6 := by omega
    have hv0 : 0 < b/6 := by omega
    set u := a/6 with hu
    set v := b/6 with hv
    have hax : a = 6*u + 1 := by omega
    have hby : b = 6*v + 1 := by omega
    rw [hax, hby] at hprod
    have hexp : (6*u + 1) * (6*v + 1) = 36*(u*v) + 6*u + 6*v + 1 := by ring
    have h1 : 6*k = 36*(u*v) + 6*u + 6*v := by omega
    refine ⟨u, v, hu0, hv0, Or.inl ?_⟩
    have h2 : k*6 = (6*(u*v) + u + v)*6 := by omega
    have h3 : k = 6*(u*v) + u + v := Int.eq_of_mul_eq_mul_right (by norm_num) h2
    rw [h3]; ring
  · -- a ≡ 1, b ≡ 5 (mod 6): (a*b) % 6 = 5 but (6*k+1) % 6 = 1 — contradiction
    have h1 : (6*k + 1) % 6 = 1 := by omega
    rw [hprod] at h1
    rw [Int.mul_emod] at h1
    rw [hra, hrb] at h1
    norm_num at h1
  · -- a ≡ 5, b ≡ 1 (mod 6): (a*b) % 6 = 5 but (6*k+1) % 6 = 1 — contradiction
    have h1 : (6*k + 1) % 6 = 1 := by omega
    rw [hprod] at h1
    rw [Int.mul_emod] at h1
    rw [hra, hrb] at h1
    norm_num at h1
  · -- a ≡ 5, b ≡ 5: a = 6u - 1 with u = (a+1)/6, b = 6v - 1 with v = (b+1)/6
    -- 6k + 1 = (6u-1)(6v-1) = 36uv - 6u - 6v + 1  →  k = 6uv - u - v  (form 2)
    have hda : 6 * (a/6) + a % 6 = a := Int.mul_ediv_add_emod a 6
    have hdb : 6 * (b/6) + b % 6 = b := Int.mul_ediv_add_emod b 6
    have hu0 : 0 < (a+1)/6 := by omega
    have hv0 : 0 < (b+1)/6 := by omega
    set u := (a+1)/6 with hu
    set v := (b+1)/6 with hv
    have hax : a = 6*u - 1 := by omega
    have hby : b = 6*v - 1 := by omega
    rw [hax, hby] at hprod
    have hexp : (6*u - 1) * (6*v - 1) = 36*(u*v) - 6*u - 6*v + 1 := by ring
    have h1 : 6*k = 36*(u*v) - 6*u - 6*v := by omega
    refine ⟨u, v, hu0, hv0, Or.inr (Or.inl ?_)⟩
    have h2 : k*6 = (6*(u*v) - u - v)*6 := by omega
    have h3 : k = 6*(u*v) - u - v := Int.eq_of_mul_eq_mul_right (by norm_num) h2
    rw [h3]; ring

end OMA.S_mse_698138

open OMA.S_mse_698138 in
theorem OMA.solution : type_of% @OMA.S_mse_698138.main := by
  intro k hk
  constructor
  · -- Forward: both prime means k avoids every excluded form
    intro hprimes hex
    obtain ⟨a, b, ha, hb, hform⟩ := hex
    rcases hform with hf | hf | hf | hf
    · -- k = 6*a*b + a + b gives 6k+1 = (6a+1)(6b+1), both factors > 1
      have hfac : 6*k + 1 = (6*a + 1) * (6*b + 1) := by
        rw [hf]; ring
      have h1 : ¬IsUnit (6*a + 1) := notUnit_of_one_lt _ (by omega)
      have h2 : ¬IsUnit (6*b + 1) := notUnit_of_one_lt _ (by omega)
      exact absurd hprimes.2 (fun hp =>
        ((Prime.irreducible hp).isUnit_or_isUnit hfac).elim h1 h2)
    · -- k = 6*a*b - a - b gives 6k+1 = (6a-1)(6b-1)
      have hfac : 6*k + 1 = (6*a - 1) * (6*b - 1) := by
        rw [hf]; ring
      have h1 : ¬IsUnit (6*a - 1) := notUnit_of_one_lt _ (by omega)
      have h2 : ¬IsUnit (6*b - 1) := notUnit_of_one_lt _ (by omega)
      exact absurd hprimes.2 (fun hp =>
        ((Prime.irreducible hp).isUnit_or_isUnit hfac).elim h1 h2)
    · -- k = 6*a*b + a - b gives 6k-1 = (6a-1)(6b+1)
      have hfac : 6*k - 1 = (6*a - 1) * (6*b + 1) := by
        rw [hf]; ring
      have h1 : ¬IsUnit (6*a - 1) := notUnit_of_one_lt _ (by omega)
      have h2 : ¬IsUnit (6*b + 1) := notUnit_of_one_lt _ (by omega)
      exact absurd hprimes.1 (fun hp =>
        ((Prime.irreducible hp).isUnit_or_isUnit hfac).elim h1 h2)
    · -- k = 6*a*b - a + b gives 6k-1 = (6a+1)(6b-1)
      have hfac : 6*k - 1 = (6*a + 1) * (6*b - 1) := by
        rw [hf]; ring
      have h1 : ¬IsUnit (6*a + 1) := notUnit_of_one_lt _ (by omega)
      have h2 : ¬IsUnit (6*b - 1) := notUnit_of_one_lt _ (by omega)
      exact absurd hprimes.1 (fun hp =>
        ((Prime.irreducible hp).isUnit_or_isUnit hfac).elim h1 h2)
  · -- Backward: k avoiding the four forms forces both members prime
    intro hex
    constructor
    · -- 6*k - 1 is prime
      have hirr : Irreducible (6*k - 1) := by
        refine ⟨fun hu => ?_, fun a b hab => ?_⟩
        · -- ¬IsUnit (6k-1): 6k-1 = ±1 would force k ≤ 0
          rcases (Int.isUnit_iff).mp hu with h | h <;> omega
        · -- 6k-1 = a*b → IsUnit a ∨ IsUnit b
          by_contra hcon
          push_neg at hcon
          have hpos : 0 < 6*k - 1 := by omega
          -- reduce to the positive case via absolute values
          have habs : |a| * |b| = 6*k - 1 := by
            rw [← abs_mul, hab]
            exact abs_of_nonneg (show 0 ≤ a * b by omega)
          have habsa : 0 < |a| := by
            by_contra h
            push_neg at h
            have ha0 : a = 0 := by
              rcases abs_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
            have hab0 : a * b = 0 := by rw [ha0]; ring
            omega
          have habsb : 0 < |b| := by
            by_contra h
            push_neg at h
            have hb0 : b = 0 := by
              rcases abs_cases b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
            have hab0 : a * b = 0 := by rw [hb0]; ring
            omega
          have hna' : ¬IsUnit |a| := by
            intro hu
            rcases (Int.isUnit_iff).mp hu with h | h
            · rcases abs_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hcon.1 ((Int.isUnit_iff).mpr (by omega))
              · exact hcon.1 ((Int.isUnit_iff).mpr (by omega))
            · omega
          have hnb' : ¬IsUnit |b| := by
            intro hu
            rcases (Int.isUnit_iff).mp hu with h | h
            · rcases abs_cases b with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hcon.2 ((Int.isUnit_iff).mpr (by omega))
              · exact hcon.2 ((Int.isUnit_iff).mpr (by omega))
            · omega
          obtain ⟨x, y, hx, hy, hform⟩ := back1 k |a| |b| hk habsa habsb habs.symm hna' hnb'
          exact hex ⟨x, y, hx, hy, hform⟩
      exact irreducible_iff_prime.mp hirr
    · -- 6*k + 1 is prime
      have hirr : Irreducible (6*k + 1) := by
        refine ⟨fun hu => ?_, fun a b hab => ?_⟩
        · rcases (Int.isUnit_iff).mp hu with h | h <;> omega
        · by_contra hcon
          push_neg at hcon
          have hpos : 0 < 6*k + 1 := by omega
          have habs : |a| * |b| = 6*k + 1 := by
            rw [← abs_mul, hab]
            exact abs_of_nonneg (show 0 ≤ a * b by omega)
          have habsa : 0 < |a| := by
            by_contra h
            push_neg at h
            have ha0 : a = 0 := by
              rcases abs_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
            have hab0 : a * b = 0 := by rw [ha0]; ring
            omega
          have habsb : 0 < |b| := by
            by_contra h
            push_neg at h
            have hb0 : b = 0 := by
              rcases abs_cases b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
            have hab0 : a * b = 0 := by rw [hb0]; ring
            omega
          have hna' : ¬IsUnit |a| := by
            intro hu
            rcases (Int.isUnit_iff).mp hu with h | h
            · rcases abs_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hcon.1 ((Int.isUnit_iff).mpr (by omega))
              · exact hcon.1 ((Int.isUnit_iff).mpr (by omega))
            · omega
          have hnb' : ¬IsUnit |b| := by
            intro hu
            rcases (Int.isUnit_iff).mp hu with h | h
            · rcases abs_cases b with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hcon.2 ((Int.isUnit_iff).mpr (by omega))
              · exact hcon.2 ((Int.isUnit_iff).mpr (by omega))
            · omega
          obtain ⟨x, y, hx, hy, hform⟩ := back2 k |a| |b| hk habsa habsb habs.symm hna' hnb'
          exact hex ⟨x, y, hx, hy, hform⟩
      exact irreducible_iff_prime.mp hirr
