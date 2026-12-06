# Firing 33 state (2026-12-06T07:45Z)

## Probes (this run, fresh)
- SEARCH_EXIT: 0 — `{"total_count":5}`: 193100/190990 open (merged_at:null); 172330 closed
  (merged 2026-12-05T02:29:37Z); 171126 closed (2026-12-05T01:43:04Z); 171124 closed
  (2026-12-05T01:43:05Z). **Merged count 3.**
- PENDING_EXIT: 0 — asOf 2026-12-06T06:19:27.191Z; 3 submissions all state:"accepted".
- REJECT_EXIT: 0 — `{"handle":"pasta-paul","asOf":"2026-12-06T06:19:27.191Z","total":0,...}`.
- LSREMOTE_EXIT: 0 — branch history confirmed: 176972a57 (firing 31) → 22f0d4016 (firing 33
  restructure) → 1abffbda3 (firing 33 hs_row_count fix), all on
  `oma/statements-mo-240116-pasta-paul`.
- infra env_probe: host memTotalBytes 67326291968 (67 GB) but **container cgroup memory.max =
  2147483648 (2 GB)** — the hard ceiling Lean hits.

## The blocker: compile OOM (RC=137), root cause found and PARTIALLY fixed
Bisect data this run (all via .compile.sh → lean on the FC checkout):
- rows0 (ALL 50 row theorems stubbed, OLD def): RC=1 — no OOM, only stub-type errors.
- 10 real rows (OLD def): RC=137. → the rows region IS an OOM source.
- rows0 with NEW row-major def: RC=1 (but def had `Missing cases` — decides short-circuited).
- Full file with row-major def: RC=137 — OOM moved downstream of the rows.

Fixes APPLIED and BANKED (pushed):
1. `hsAdjB` restructured: 2500-arm pair-match → row-major (50 arms, each
   `v.val ∈ ({7 nbrs} : Finset Nat)`, ~44x cheaper per lookup). Commit 22f0d4016.
2. 50 `hs_common_count_rowN` proofs: bare `decide` → `intro v; fin_cases v <;> decide`
   (in the restructure commit).
3. `hs_row_count`: `fin_cases u <;> decide` → `fin_cases u <;> simp [hsAdjB] <;> decide`.
   Commit 1abffbda3.
Compile attempts 33/33d/33e still RC=137 after each fix (compile33e.log: `RC=137`,
`SCRIPT_RC=0`; full_compile.log empty — killed before output).

## Next firing (34) — bisect the REMAINING heavy decides
The OOM is now downstream of the rows. Suspects in order:
1. `hs_quad_bound` (line ~504): `nlinarith` over 50x50 — replace with a hand-derived
   argument or `positivity`/`nlinarith` with explicit lemmas.
2. `hs_triangle_free` (CliqueFree 3): 19600 triple checks — split into per-edge decides.
3. `hsX_trace` / `hsX_objective`: 50-term sums — split into per-i.
Method: stub each suspect in turn (rows0-style) to find the OOMing theorem, then split it.
Worktree /tmp/mo-wt @ 1abffbda3 is READY (do not rebuild). Probe files:
mo-240116_rows0.lean / _bisect / _rows_only / _rows4 are scratch, ignore.
Then: `tools/oma.sh check` (must return "accepted"), commit + push, PR create cap 3.

## Bar status
Merged count 3 (PRs 172330 / 171124 / 171126, all "merged and credited"). 0 rejections.
2 open PRs (193100, 190990) — do not file a second PR on the same file.
