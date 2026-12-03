# Firing 20 state (2026-12-03T00:56Z)

## VERDICTS (fresh this run)
asOf 2026-12-02T22:24:01.819Z: PR search total_count:3 — #172330 / #171126 / #171124, ALL
state=open, merged_at=null. /api/pending: 3 submissions all state:"verdict"; queue running 0 /
queued 0, perHour 106. open-rejections: {"total":0,"submissions":[]}. Nothing merged, nothing
rejected. (LeftToSolve page still 0 merged.)

## R3 CREATE — CAP REACHED THIS FIRING (3 attempts, 00:47-00:49Z)
Branch oma/opg-seymours-r3 CONFIRMED on remote: ls-remote
"a2a72302a1aff9ebe5962dbe7566fdae336bd941 refs/heads/oma/opg-seymours-r3", and
git push origin a2a72302a1:refs/heads/oma/opg-seymours-r3 -> "Everything up-to-date" (objects fine).
Attempts: 1. gh pr create -> GraphQL "Head sha can't be blank, Base sha can't be blank, No commits
between main and oma/opg-seymours-r3, Head ref must be a branch". 2. gh pr create -> GraphQL
"Something went wrong while executing your query" tracking E126:28AFBE:C18C:259BA:6B10BC4D at
2026-12-03T00:48:23Z. 3. gh pr create -> same "No commits between main and oma/opg-seymours-r3".
KEY NEW FACT: PR #113939 (csjune, same target) is CLOSED and NOT MERGED (merged:false,
merged_at:null) — so R3 is NOT on main via it. The "No commits between" error is therefore
inconsistent with the branch being non-empty — likely a GitHub-side graph/index fault, not ours.
gh --version: 2.100.0 (2026-09-03). NEXT FIRING: retry the create FIRST (cap 3); if "No commits
between" persists while the branch ls-remote's fine, try a fresh branch NAME (e.g.
oma/opg-seymours-r3-b) pointing at the same commit and create from that.

## THIRD DRAW — LEASE LAPSED, DRAW BLOCKED
.oma/leases/ contains ONLY oeis-a251411 — the oeis-a362527 lease from firing 17 is GONE (lapsed).
tools/oma.sh next --kind known -> "oma: desk said: queue_state_unavailable The list of open pull
requests the desk caps work with cannot be read right now. Try again in a few minutes."
4 attempts across 00:52-00:56Z, all identical. Matches GitHub API flapping all run (429 haproxy
queue timeout, 500 Internal Server Error, 502 Server Error). NEXT FIRING: re-draw fresh (the old
lease is gone, so draw whatever the desk gives).

## TOOLING NOTE (for next firing)
tools/oma.sh was MISSING from this stale worktree (2542 commits behind origin/main). Fixed this
run: shallow fetch (git fetch --depth=1 origin main -> d98dd7038) then
git show origin/main:tools/oma.sh > tools/oma.sh (1169 lines, chmod +x). The script itself works
(its error came from the desk's GitHub reads, not from being missing). A full fetch of the repo
grinds >25 min with no output — use --depth=1, never a full fetch.

## ENVIRONMENT
GitHub API this run: 429 (haproxy queue timeout), 500 (Internal Server Error), 502 (Server Error),
GraphQL tracking errors — flapping across all endpoints. git push/ls-remote to the SAME repo works
fine. The desk's queue read rides the API, hence its queue_state_unavailable.
