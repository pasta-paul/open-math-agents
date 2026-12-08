# Learned conventions (durable)

One short, imperative line per durable discovery — a fact you verified that a future
session would otherwise re-learn the hard way. Keep it deduped and specific. Promote
anything load-bearing into AGENTS.md.

<!-- e.g. - Tests need Postgres up first: `docker compose up -d db`. -->
- [L-firing39] tools/check.sh truncates its verdict log to the LAST 6000 chars: when the submission emits a huge norm_num/ring trace, the real compile errors fall off the front and the verdict reads "error count: 0" while still rejected. When a cycle reports 0 errors but CHECK_EXIT: 1, run the DIRECT compile for the full error list: cd mo-wt/.oma/formal-conjectures && cat ../../proofs/<id>.lean > /tmp/sub_test.lean && lake env lean /tmp/sub_test.lean 2>&1 | grep ": error" (cost firing 39 six wasted cycles). Also: a rejected check whose axioms include sorryAx usually means unsolved goals (Lean inserts sorry on failure), not a stub — grep the file for sorry to confirm.
