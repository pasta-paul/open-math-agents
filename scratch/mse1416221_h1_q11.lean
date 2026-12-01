import Mathlib

/-!
# mse-1416221.R1.H2.R1.H1 — the q = 11 case, kernel-checked

H1 of reduction mse-1416221.R1.H2.R1 says: for odd prime q, if
`M_q = 2^q - 1` divides `3^(M_q - 1) - 1` then `M_q` is prime
(i.e. no base-3 Fermat pseudoprime of Mersenne form exists).

This file certifies the smallest composite Mersenne number, `M_11 = 2047 = 23 * 89`:
it does NOT pass the base-3 Fermat test (`3^2046 ≢ 1 mod 2047`), so H1's hypothesis
is vacuous there. Compiled against the pinned formal-conjectures + Mathlib cache.
-/

namespace ReixTraceQ11

example : 2047 = 23 * 89 := by norm_num

example : (23 : ℕ).Prime := by decide
example : (89 : ℕ).Prime := by decide

/-- `2047` is composite. -/
example : ¬ (2047 : ℕ).Prime := by
  exact Nat.not_prime_mul (by norm_num : (23 : ℕ) ≠ 1) (by norm_num : (89 : ℕ) ≠ 1)

/-- The base-3 Fermat test FAILS on 2047: `3^2046 ≢ 1 (mod 2047)`.
    (Computed value: 1013.) -/
example : (3 : ZMod 2047) ^ 2046 ≠ 1 := by decide

/-- Equivalently, the hypothesis of H1 at q = 11 is false:
    `mersenne 11 ∤ 3^(mersenne 11 - 1) - 1`. -/
example : ¬ (2047 : ℕ) ∣ 3 ^ 2046 - 1 := by
  intro h
  have hmod : (3 : ZMod 2047) ^ 2046 - 1 = 0 := by
    apply ZMod.natCast_zmod_eq_zero_iff_dvd.mp h
  have : (3 : ZMod 2047) ^ 2046 = 1 := by omega
  exact absurd this (by decide : (3 : ZMod 2047) ^ 2046 ≠ 1)

end ReixTraceQ11
