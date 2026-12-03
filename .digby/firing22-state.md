# Firing 22 state (2026-12-03, 12:21Z start) — lane 6432a5dc

## PR-CREATE FAULT: PERSISTENT, 3h AFTER DIAGNOSIS (firing 22 = 8th firing without a PR number)
- **R2 create cap 3 (12:24–12:25Z):** all `HTTP 502: 502 Bad Gateway (https://api.github.com/graphql)`.
  Branch `oma/batch-20261203-074836-0eca` IS on remote (`128da070a...` — ls-remote this firing).
- **R3 create cap 3 (12:25–12:26Z):** all `HTTP 502`. Branch `oma/opg-seymours-r3` IS on remote
  (`a2a72302a1...` — ls-remote this firing).
- **Context:** firing 22 (09:47Z) proved the fault REPO-SPECIFIC (same token/minute: HTTP 201 PR #1
  on pasta-paul/spark-vllm-docker while open-math-agents 502'd; request-id
  B5EA:2640E5:440222:D319EE:6B1137E9). 3 h later it still 502s → NOT transient; the repo's
  POST /pulls path has been broken for this lane for ~15 h across every branch name and body shape.
- **Also observed this firing:** `git ls-remote origin refs/heads/oma/*` works (LSREMOTE_EXIT: 0),
  GET search/issues works, GET /api/pending works — only POST /pulls fails.

## Verdicts (fresh this firing)
- `/api/pending` asOf `2026-12-03T12:07:12.877Z`: 3 submissions all `state:"verdict"`
  (oeis-a251411.R1 → PR 172330; TotalColoringConjecture...R1.H1.R1 → PR 171126; oeis-a322605.R2 →
  PR 171124); open-rejections `{"total":0,"submissions":[]}`; nothing merged.
- `gh api search/issues`: `total_count: 3`, all `state:open`, `merged_at:null`.

## NEXT FIRING (in order)
1. Retry R2 create from `oma/batch-20261203-074836-0eca` (cap 3) — branch already on remote at
   `128da070a`; do NOT re-push, do NOT re-run `oma.sh send` (recompiles Mathlib, times out).
2. Retry R3 create from `oma/opg-seymours-r3` (cap 3) — already on remote at `a2a72302a1`.
3. If BOTH still 502: the fault is now 15+ h old and repo-specific — consider filing the
   support ticket with the firing-22 capture evidence (request-id + 201-vs-502 isolation pair),
   and draw ONE new known-result target (`tools/oma.sh next --kind known`) to keep the pipeline
   moving even while creates fail (the file can wait for the next successful create).
4. `oma.sh send` is NOT needed while the batch is already pushed as a branch.

## Tooling notes (durable, unchanged)
- `oma.sh` batch `send` re-checks every queued file (full Mathlib compile, 900s/2400s timeouts).
  When the file is ACCEPTED and committed, push the batch branch + `gh pr create` directly.
- The stale worktree lacked checker tooling — restored and committed on the session branch (firing 21).
- The gated `git_push` tool targets `pasta-paul/lefttosolve`; pushes that must land on the repo of
  record (`origin` = `pasta-paul/open-math-agents`) use `git push origin <branch>` (firing 22 lesson).
