# Firing 27 (2026-12-04T12:21Z start, cap reached 12:28:56Z)

## What happened
- Fresh probes: 4 open PRs (190990/172330/171126/171124), all state:open, merged_at null (SEARCH_EXIT: 0); pending asOf 2026-12-04T12:11:31.749Z — 3 submissions state:verdict (172330/171126/171124), open-rejections {"total":0} (REJECT_EXIT: 0). Bar remains 0.
- Step 0 clean: all claimed oma/* branches exist on remote (ls-remote exit 0).
- R3 rebuild (PR #190990 recipe): reductions/opg-seymours-self-minor-conjecture.R3.lean @ a2a72302a1 (2737 bytes, sorry=0, quotes=0, imports OMAStatements.S_opg_seymours_self_minor_conjecture + Mathlib = merged-R1 shape; statement file EXISTS on fork main). Rebuilt off fork main d98dd7038 in temp worktree /tmp/r3-rebuild, committed a0767aa14 (COMMIT_EXIT: 0), pushed oma/r3-rebase (PUSH_EXIT: 0), ls-remote confirms a0767aa141cd54ca5d16a871e0c96ac147790265 (LSREMOTE_EXIT: 0).
- PR create cap 3: all three attempts HTTP 502 api.github.com/graphql (CREATE1/2/3_EXIT: 0 with 502 text) at ~12:27:00Z / 12:27:30Z / 12:28:56Z. BLOCKER.

## Fault status: INTERMITTENT
PR #190990 succeeded attempt 1 at ~06:15Z (6 h ago); now 502 x3. The 502 is a rolling fault, not a permanent dead path. The rebuild recipe (off fork main, single reduction file) WORKS — when the graph endpoint answers, attempt 1 succeeds.

## READY head ref for next firing (or a maintainer)
pasta-paul:oma/r3-rebase @ a0767aa141cd54ca5d16a871e0c96ac147790265
Target: lefttosolve2/open-math-agents main
Title: [R3] Reduction of opg-seymours-self-minor-conjecture (ray dichotomy split)
Body: reduction R3, distinct from merged R1 (ray dichotomy split), single file, no sorry/quotes, rebase recipe identical to accepted PR #171124 and PR #190990.

## Next firing (28)
1. Check issue #186851 (comments) + fresh probe first.
2. Create retry cap 3 from the READY head ref above — if it succeeds, quote the PR number and post it on issue #186851.
3. If still 502 x3: BLOCKER line only. Do NOT rebuild again — the branch is already on the remote.
4. If the fault has now passed 24 h since issue #186851 (filed 2026-12-03T12:58:38Z), add a comment on the issue with the newest request-id instead of a new issue.

## Note
Worktree path in this container: /app/coding-workspaces/worktrees/6432a5dc-* (the /tmp/workspace path from prior firings fails with a cd error this run — use the /app path).
Temp rebuild worktree /tmp/r3-rebuild holds branch oma/r3-rebase @ a0767aa14 (already on remote; safe to delete).
