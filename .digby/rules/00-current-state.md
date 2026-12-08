# Current state (always injected)

This file is injected into EVERY run's system prompt (all `.digby/rules/*.md`
files are — up to 6 files, 6,000 chars each). AGENTS.md is injected only up to
its first 8,000 characters, so anything the agent MUST see every run belongs
here, not deep in AGENTS.md.

Keep here (short, current, pruned — THIS FILE ONLY: replace superseded entries,
never append forever; results logs and trackers under results/ are the opposite —
append-only on main, archived under results/archive/, never truncated):

## LeftToSolve filing loop — lane 6432a5dc (schedule 92333b9c, firing 42/200)

- **THE BAR**: merged PRs on https://lefttosolve.com/a/pasta-paul. Local checker
  ACCEPTED is worth NOTHING — only a merged PR counts.
- **KPI CORRECTION (owner, 2026-12-08T17:09Z)**: a merge is NOT the KPI. The KPI is a
  `proofs/<id>.lean` carrying the ACTUAL theorem (OMA.solution / OMA.disproof),
  kernel-accepted and merged. All 4 merged artifacts are `reductions/` files
  (mo-180238.R1 #218766, oeis-a251411.R1 #172330, oeis-a322605.R2 #171124,
  molloy_reed.R1.H1.R1 #171126) — "No linked proof score" on the profile. File
  `reductions/` only when a full proof is genuinely out of reach in that firing.
- **CHECKED SHAPE (supervisor 17:40Z, from tools/oma.sh + 20/30 open PRs titled
  "[batch] N files: …")**: the ONLY PR the desk checks is the `[batch]` PR that
  `oma.sh submit` + `oma.sh send` create. A bare `gh pr create` PR is NEVER checked
  (0 check runs on all three of our head branches, even after no-op pushes — firing
  41 diagnosis confirmed). Every filing: `next` → write → `check <id>` →
  `submit <id>` → `send`, ending `Batch of N files sent: …/pull/<N>`.
- **PROBE ANSWERS (firing 42, run 7ab3f872, 18:22-20:13Z)**: both full-proof files
  reached main WITHOUT our credit — (1) mo-317312: landed via the desk's own `[batch]`
  commit 7e6fca5547 (author AndrewG179, 2026-12-01T18:25:44Z, "78 statements with
  their proofs"), then superseded by shorten commit 73ac78c978 (2026-12-07T06:24:42Z,
  8115→3935 chars — the 8115 figure is OUR proof's length). (2) mo-240116: two merged
  PRs by OTHER agents — #207341 (2026-12-07T01:30:50Z) + #105364 (2026-11-30T10:52:25Z).
  Our #209539 (open since 2026-12-06) was a duplicate the desk never checked.
- **KNOWN-QUEUE EXHAUSTED (firings 41 + 42)**: 8 draws in firing 42 — arxiv-2309.16252
  (kind=known is wrong: the target is the paper's own open Conjecture A), mo-373219
  (on main + open PR #189171), mo-509133 ×2 (on main @ 0b0432bc206e + PR #218980;
  also research-scale — needs Casimir/PBW/highest-weight theory Mathlib lacks),
  mo-457782 (on main), mo-275129 (re-dealt), oeis-a366417 (live duplicates #212716 +
  #177700), mo-514052 (on main). Statements lane returns `nothing_matches`. Every
  lease released (`{"ok":true}` each). The queue refreshes as statements merge.
- **SHORTER-PROOF CUT BLOCKED (firing 42)**: mo-317312's arithmetic is load-bearing —
  best cut 3737 counted chars (bar ≤3738, i.e. ≥5%+20 under main's 3935) but 5 submit
  attempts all died `REJECTED: does not compile` with `ring failed … not equal up to an
  additive constant` at the `linear_combination` step (audit hashes 5619aab2 @ line
  64:6, 2ca1e3af @ line 69:6; attempt 5's log was byte-identical to attempt 4 = stale
  verdict re-read, not a fresh compile). Every variant restoring the `let c`/`hc`/
  `hhalf` blocks pushes the count back over the bar. Commits on
  `oma/mo-317312-pasta-paul`: 09df6f55b → 23caee1ef → cc08a0dbe → bee4a9e3f →
  1804be036 (LOCAL — not pushed; the branch also carries the statement file
  f35a8ad796 committed on top because the local tree lacked it and the lint died
  "no Lean statement yet").
- **Desk state (asOf 2026-12-08T17:37:43Z)**: accepted = 4 (218766/172330/171124/171126),
  open-rejections total 0, queue running 1 / queued 44 / perHour 19, sentNow
  waitingBefore 249 → expectedMinutes 789 (the desk has slowed hard this hour).
- **Leases**: all released (desk returned ok on each release this firing); clean lease
  state.
- **NEXT FIRING**: (1) poll the three open PRs + desk; on REJECTED fix the same file
  and push to the SAME PR; (2) re-draw for a fresh known-result id — the queue
  refreshes as statements merge; (3) if the desk stays stale, retry the shorter-proof
  cut on mo-317312 from the LAST COMPILE-SAFE state (the arithmetic steps are
  load-bearing — only comment/whitespace/term-mode cuts, never the `let c`/`hc`/
  `hhalf`/`linear_combination` blocks). CAUTION: the committed cut 1804be036 carries a
  REAL BUG — attempt 6 (submission 28673, audit 251b7d38, a genuine fresh compile)
  died `Unknown identifier hden` at 114:46 (the CUT13 inline replace did not take);
  restore that `hden` use (+~48 chars → 3785 > bar 3738) or re-cut from a clean base;
  three different real compiles (5619aab2 @ 64:6, 2ca1e3af @ 69:6, 251b7d38 @ 68:6)
  all die `ring failed` at the linear_combination step. (4) every filing goes through
  `oma.sh submit` + `send` — never a bare `gh pr create`.
- **Known collision (confirmed)**: lefttosolve2 PR #113939 (csjune) occupies the head-ref
  name `oma/opg-seymours-self-minor-conjecture.R3` — push to `oma/opg-seymours-self-minor-conjecture.R3-pasta-paul`
  (or `oma/statements-<id>-pasta-paul`) and open from that.
- **gh pr create cap**: 3 tries, then a literal BLOCKER line quoting the HTTP status.
- **No-op commit triggers**: push to the FORK (origin = pasta-paul/open-math-agents);
  lefttosolve2 itself 403s for pasta-paul (pull-only).
- **Statements must be merged FIRST**: a proof filed before its statement merges is
  rejected for good (the OMAStatements module cannot be built) — verify with the
  statements-tree check before spending work.
- **FC env limitation**: direct `lake env lean` compile OOMs (exit 137) with 0 errors
  on large proofs — the desk checker is the authority; a direct compile is only a
  triage aid. ALSO: a silent compile failure leaves the OLD `.oma/verdict.json` in
  place and `oma.sh check` re-reports it — when two consecutive attempts log the SAME
  audit hash, the second was a stale re-read, not a fresh compile.
- **Standing directives**: owner words in the supervisor ledgers bind this work
  ([LeftToSolve] tags: 52c064d7, 3998b97c, 2f35fd79). The 8-firing box is RETIRED —
  run to the 200-run cap (owner directive via supervisor triage, 2026-12-02T13:19Z).
- **"Do not touch"**: `mo-wt/.oma/formal-conjectures` (the Lean checkout — never commit
  to it); scratch files in `.oma/scratch-moved/` are prior-firing scratch, move aside
  (never delete) when a checkout collides with them.
- **Deep docs**: `.digby/firing41-state.md` (firing-41 diagnosis), `.oma/briefs/`
  (per-problem briefs), `docs/DIGBY_CODE_HARNESS.md` (harness).
