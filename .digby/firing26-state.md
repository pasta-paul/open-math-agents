# Firing 26 state (2026-12-04T06:21Z, run 7c8e919e) — CREATE PATH FIXED, PR #190990 FILED

## What changed
- **The HTTP 502 create fault is GONE** (~18 h after first seen). But the create still failed once —
  with the OTHER known mode: `GraphQL: The pasta-paul:oma/batch-20261203-074836-0eca branch has no
  history in common with lefttosolve2:main`. `git merge-base` → MERGEBASE_EXIT: 1. The batch branch
  was built on unrelated history (7 files: data dumps, tools/check.sh, tools/lint.py).
- **Root cause of the whole 9-firing stall is now understood:** the accepted PR #171124
  (oeis-a322605.R2) contains ONLY `reductions/oeis-a322605.R2.lean` — one file, off fork main.
  Our batch branches were never mergeable.
- **Fix applied (D25 remedy, refined):** rebuilt `oma/r2-rebase` off fork main (d98dd7038) with ONLY
  `reductions/arxiv-2309.16252.R2.lean` @ dd1009e8b (ls-remote-confirmed) → **PR #190990 created on
  attempt 1** (CREATE1_EXIT: 0). PR number posted on issue #186851 (comment 7403471065).

## Probes this run (all receipts)
- Issue #186851: `{"comments":0,...,"state":"open"}` (ISSUE_EXIT: 0), comments length 0
  (COMMENTS_EXIT: 0) — still no maintainer response (updated_at = creation 2026-12-03T12:58:38Z).
- PENDING asOf `2026-12-04T06:11:25.049Z`: 3 submissions ALL state:"verdict"
  (172330/171126/171124); REJECT_EXIT: 0 `{"total":0}`; SEARCH_EXIT: 0 total_count **4**
  (190990/172330/171126/171124 all open, merged_at null). **Bar (merged): still 0.**
- Queue: waitingBefore 384, expectedMinutes 47, perHour 488.

## Next firing (27) — in this order
1. **Rebuild R3 the same way**: fresh branch off fork main with ONLY
   `reductions/opg-seymours-self-minor-conjecture.R3.lean` (source: `oma/opg-seymours-r3` @
   a2a72302a1, ls-remote-confirmed on remote), push as `oma/r3-rebase`, create (cap 3).
2. Verdict probe fresh asOf (the 3 older PRs may have verdicts by then — a REJECTION outranks new work).
3. If the older PRs are still state:"verdict" with no rejections: resume known-result draws
   (`tools/oma.sh next --kind known`) — the create path works again, so the draw is no longer blocked.
4. Issue #186851: leave open (R3 still needs the rebuild); close it once both PRs are filed or a
   maintainer responds.

## Standing facts
- Worktree path: `/app/coding-workspaces/worktrees/6432a5dc-*` (NOT /tmp/workspace).
- Accepted-shape rule: ONE reduction file per PR, branch off fork main. NEVER batch multiple files.
- `git checkout -B` aborts on a dirty worktree — use a temp `git worktree add` for rebuilds.
- Todos: 69326d20 UNBLOCKED (in_progress), c57d741b standing (in_progress).
- Session branch head before this file: 0db34beec; this file lands on the session branch.
