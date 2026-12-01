import math, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 86  # prove fixed points up to N; tail is the open hypothesis
M = N + 3  # terms k for k <= N needs a(1..k+3) = a(1..N+3)
a = [0]*(M+1)
a[1], a[2], a[3] = 1, 2, 3
used = {1,2,3}
for n in range(4, M+1):
    p2, p1 = a[n-2], a[n-1]
    cand = 1
    while cand in used or not (math.gcd(cand,p2) > 1 and math.gcd(cand,p1) == 1):
        cand += 1
    a[n] = cand
    used.add(cand)

def lean_list(l): return "[" + ", ".join(str(x) for x in l) + "]"

out = []
out.append("""import OMAStatements.S_oeis_a251411

-- Reduction oeis-a251411.R1 of A251411: Numbers k such that A098550(k) = k.
-- Credit: @pasta-paul
-- The finite part H1 (which k <= %d are fixed points) is proved here by direct
-- computation of the first %d terms of the Yellowstone permutation A098550;
-- the open tail H2 (no k > %d is a fixed point) is stated as a hypothesis
-- (the entry's own strong conjecture).

/-!
# A251411: the finite part

`H1` says: for `k <= %d`, `1 <= k /\\ a k = k` holds exactly for `1, 2, 3, 4, 12, 50, 86`.

The proof computes the first %d terms of A098550. Each `next` value is proved by an
explicit witness: the candidate is in the candidate set and every smaller `p` is not
(both `decide` over the bounded range). Rewriting them in order gives `terms k` for
`k <= %d` as concrete lists, so `a k` for `k <= %d` is a concrete value, and `H1`
reduces to a finite check, discharged by `exact h1 k hk`.

`H2` (no `k > %d` is a fixed point) is the open tail and is stated as a hypothesis.
-/""" % (N, N, N, N, N, N, N, N))

out.append("namespace OMA.R_oeis_a251411_R1")
out.append("")
out.append("open OMA.S_oeis_a251411")
out.append("")
out.append("/-- `next l = c` when `c` is in the candidate set and every `p < c` is not. -/")
out.append("theorem next_eq (l : List ℕ) (c : ℕ)")
out.append("    (hc : 0 < c ∧ c ∉ l ∧ Nat.gcd c (l.getD 0 0) = 1 ∧ 1 < Nat.gcd c (l.getD 1 0))")
out.append("    (hlo : ∀ p : ℕ, p < c → ¬ (0 < p ∧ p ∉ l ∧ Nat.gcd p (l.getD 0 0) = 1 ∧ 1 < Nat.gcd p (l.getD 1 0))) :")
out.append("    next l = c := by")
out.append("  have hmem : c ∈ {k : ℕ | 0 < k ∧ k ∉ l ∧ Nat.gcd k (l.getD 0 0) = 1 ∧ 1 < Nat.gcd k (l.getD 1 0)} := hc")
out.append("  have hle : sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ Nat.gcd k (l.getD 0 0) = 1 ∧ 1 < Nat.gcd k (l.getD 1 0)} ≤ c := Nat.sInf_le hmem")
out.append("  have hge : c ≤ sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ Nat.gcd k (l.getD 0 0) = 1 ∧ 1 < Nat.gcd k (l.getD 1 0)} := by")
out.append("    refine le_csInf ⟨c, hmem⟩ ?_")
out.append("    intro y hy")
out.append("    simp only [Set.mem_setOf_eq] at hy")
out.append("    by_contra hcon")
out.append("    exact hlo y (by omega) hy")
out.append("  exact le_antisymm hle hge")
out.append("")

# next_j : next [a(j+2), a(j+1), ..., a(1)] = a(j+3), for j = 0..N
for j in range(1, N+1):
    l = [a[i] for i in range(j+2, 0, -1)]
    c = a[j+3]
    out.append("set_option maxRecDepth 8000 in")
    out.append("lemma next_%d : next %s = %d := by" % (j, lean_list(l), c))
    out.append("  refine next_eq %s %d ⟨by decide, ?_⟩ ?_" % (lean_list(l), c))
    out.append("  · decide")
    out.append("  · decide")
    out.append("")

# terms_k : terms k = explicit list (newest first), k = 0..N
for k in range(0, N+1):
    if k == 0:
        out.append("lemma terms_0 : terms 0 = [3, 2, 1] := rfl")
        continue
    cur = [a[i] for i in range(k+3, 0, -1)]
    out.append("lemma terms_%d : terms %d = %s := by" % (k, k, lean_list(cur)))
    out.append("  show next (terms %d) :: terms %d = %s" % (k-1, k-1, lean_list(cur)))
    out.append("  rw [terms_%d, next_%d]" % (k-1, k))
    out.append("")

# a_k : a k = value for k = 1..N
for k in range(1, N+1):
    out.append("lemma a_%d : a %d = %d := by" % (k, k, a[k]))
    out.append("  show (terms %d).reverse.getD %d 0 = %d" % (k, k-1, a[k]))
    out.append("  rw [terms_%d]" % k)
    out.append("  decide")
    out.append("")

fixed = [k for k in range(1, N+1) if a[k] == k]
assert fixed == [1,2,3,4,12,50,86][:len(fixed)], fixed
out.append("/-- `H1`: up to %d, the fixed points are exactly the 7 listed numbers. -/" % N)
out.append("def H1 : Prop :=")
out.append("  ∀ k : ℕ, k ≤ %d →" % N)
out.append("    ((1 ≤ k ∧ a k = k) ↔ k ∈ ({1, 2, 3, 4, 12, 50, 86} : Set ℕ))")
out.append("")
out.append("/-- `H2`: no number above %d is a fixed point (the open tail). -/" % N)
out.append("def H2 : Prop := ∀ k : ℕ, %d < k → ¬ (1 ≤ k ∧ a k = k)" % N)
out.append("")
out.append("/-- Assembly: `H1` and `H2` give the full statement. -/")
out.append("theorem main : H1 → H2 → type_of% @OMA.S_oeis_a251411.main := by")
out.append("  intro h1 h2")
out.append("  ext k")
out.append("  simp only [Set.mem_setOf_eq]")
out.append("  by_cases hk : k ≤ %d" % N)
out.append("  · exact h1 k hk")
out.append("  · constructor")
out.append("    · intro hP")
out.append("      exact absurd hP (h2 k (by omega))")
out.append("    · intro hS")
out.append("      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS")
out.append("      omega")
out.append("")
out.append("end OMA.R_oeis_a251411_R1")
open("reductions/oeis-a251411.R1.lean","w").write("\n".join(out)+"\n")
print("wrote reductions/oeis-a251411.R1.lean (N=%d): %d lines" % (N, len(out)))
