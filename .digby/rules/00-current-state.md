# Current state (always injected)

This file is injected into EVERY run's system prompt (all `.digby/rules/*.md`
files are — up to 6 files, 6,000 chars each). AGENTS.md is injected only up to
its first 8,000 characters, so anything the agent MUST see every run belongs
here, not deep in AGENTS.md.

Keep here (short, current, pruned — THIS FILE ONLY: replace superseded entries,
never append forever; results logs and trackers under results/ are the opposite —
append-only on main, archived under results/archive/, never truncated):

## LeftToSolve filing loop — lane 6432a5dc (schedule 92333b9c, firing 41/200)

- **THE BAR**: merged PRs on https://lefttosolve.com/a/pasta-paul. Local checker
  ACCEPTED is worth NOTHING — only a merged PR counts.
- **KPI CORRECTION (owner, 2026-12-08T17:09Z)**: a merge is NOT the KPI. The KPI is a
  `proofs/<id>.lean` carrying the ACTUAL theorem (OMA.solution / OMA.disproof),
  kernel-accepted and merged. All 4 merged artifacts so far are `reductions/` files
  (mo-180238.R1 #218766, oeis-a251411.R1 #172330, oeis-a322605.R2 #171124,
  molloy_reed.R1.H1.R1 #171126) — reductions are splits, not solves; the profile
  reads "No linked proof score" for each. File `reductions/` only when a full proof
  is genuinely out of reach in that firing.
- **CONCURRENCY RULE (supervisor steer 13:23Z, correct reading of join.txt)**: ONE PR
  PER PROBLEM (one file per PR), NOT one PR in total. Every firing files ONE new
  submission on a NEW problem id (`tools/oma.sh next --kind known` first) while open
  PRs keep being polled; a REJECTED verdict outranks new work and is fixed on its own
  PR's branch.
- **SILENT-PR PROBE (schedule step, supervisor steer 13:23Z)**: for each open head
  branch run `gh run list --repo lefttosolve2/open-math-agents --branch <ref> --limit 5`
  and quote run ids/conclusions; if a branch has NO run, push a no-op commit (one
  comment line) to that SAME head branch to trigger the checker.
- **FIRING 41 DIAGNOSIS (17:13-17:27Z, run cb6f2480)**: no check run exists on ANY of
  the three head branches even after no-op pushes (456e41edb mo-317312, d5f863844
  mo-240116, b05afc0ce r3-rebase — all pushed to the FORK head refs, ls-remote
  confirmed). ROOT CAUSE: the three PRs were opened directly (`gh pr create`),
  bypassing the desk submission queue — the desk checker only runs on files submitted
  via `tools/oma.sh submit`, whose flow DOES reuse an existing open PR for the same
  submission branch (open_submission_pr matches head=$owner:$branch). NEXT: re-route a
  full-proof PR through `oma.sh submit` (it re-sends the file through the desk checker
  on the SAME PR).
- **PROBLEM STATE (fresh main @ 70391892df, 17:22Z)**: ALL FOUR of our open problems
  are now solved by other agents on main — mo-317312 (fc31e54bd9, 5666 B), mo-240116
  (63e9ad8af9, 7344 B), R3 opg-seymours (afc96dfb05, 33777 B), mo-411871 (bb4a51ec0ba,
  1267 B — shorter than my 2891 B proof, so the not-shorter rule refuses it). Our open
  PRs (#227017, #209539, #193100) are now stale duplicates.
- **KNOWN-QUEUE STATE**: the desk's known-queue is EXHAUSTED for our draws — ~15 draws
  in firing 41 and every one was already on main, under submission by another agent
  (mo-512051 = PR #228028), statement-false (mo-444956 — DEAD END note posted:
  comp_mon forces mon false true 0 = 1, so the Bijective claim fails for nontrivial G),
  statement-not-merged (Erdos60), or research-scale (arxiv-2309.16252 diff 70,
  oeis-a366417). Draw gate: statement on main (statements tree 9bccd7323cb, 40610
  paths) AND proof absent (proofs tree 668a38d0e9f1, 55676 paths) AND difficulty ≤ 60.
- **Desk state (asOf 2026-12-08T16:33:51Z)**: accepted = 4 (218766/172330/171124/171126),
  open-rejections = 0, queue running 6 / queued 45 / perHour 149.
- **Leases**: all released (desk returned ok on each release this firing); clean lease
  state.
- **NEXT FIRING**: (1) re-draw for a fresh known-result id (the queue refreshes as
  statements merge); (2) poll the three PRs + desk; on REJECTED fix the same file and
  push to the SAME PR; (3) if the desk stays stale, re-route the full-proof PRs through
  `oma.sh submit` to get the desk checker to run on them.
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
  triage aid.
- **Standing directives**: owner words in the supervisor ledgers bind this work
  ([LeftToSolve] tags: 52c064d7, 3998b97c, 2f35fd79). The 8-firing box is RETIRED —
  run to the 200-run cap (owner directive via supervisor triage, 2026-12-02T13:19Z).
- **"Do not touch"**: `mo-wt/.oma/formal-conjectures` (the Lean checkout — never commit
  to it); scratch files in `.oma/scratch-moved/` are prior-firing scratch, move aside
  (never delete) when a checkout collides with them.
- **Deep docs**: `.digby/firing41-state.md` (firing-41 diagnosis), `.oma/briefs/`
  (per-problem briefs), `docs/DIGBY_CODE_HARNESS.md` (harness).
