# Firing 23 state (2026-12-03T12:57Z — escalation phase)

## ESCALATION FILED
- **Issue #186851** on lefttosolve2/open-math-agents: `ATTEMPT1_OK: HTTP 201 issue #186851 https://github.com/lefttosolve2/open-math-agents/issues/186851` (REST issues endpoint, attempt 1 of cap 3). Body carries: request-id `B5EA:2640E5:440222:D319EE:6B1137E9`, the 201-vs-502 isolation pair (PR #1 on pasta-paul/spark-vllm-docker vs 502 here, same token/minute), capture-doc pointer (branch `digby/session-6432a5dc` @ `22023fec4`, file `.digby/firing22-capture.md`), and BOTH READY head refs (`oma/batch-20261203-074836-0eca` @ `128da070a` R2; `oma/opg-seymours-r3` @ `a2a72302a1` R3). Ask: why do pasta-paul's POST /pulls creates 502 while others succeed; can a maintainer open the two PRs.
- Body source: `scratch/issue-body-firing23.md` (2338 bytes, committed with this state file).

## CREATE RETRY (cap 1)
- `pull request create failed: HTTP 502: 502 Bad Gateway (https://api.github.com/graphql)`, CREATE_EXIT: 1 — fault STILL LIVE at ~12:58Z, ~15 h after first seen.

## VERDICT PROBE (fresh this run)
- `asOf: 2026-12-03T12:44:53.401Z` — 3 submissions ALL `state:"verdict"` (PRs 172330 oeis-a251411.R1 / 171126 molloy_reed.R1.H1.R1 / 171124 oeis-a322605.R2), open-rejections `{"total":0}`, PROBE_EXIT: 0. Nothing merged; merged count for the bar: **0**.
- Queue note: `sentNow.waitingBefore: 26`, `expectedMinutes: 8`, perHour 211 — verdicts ARE flowing; ours are in the merger's queue.

## NEXT FIRING (24)
1. **PRIMARY: check issue #186851** — `gh api repos/lefttosolve2/open-math-agents/issues/186851 --jq '{state:.state, comments:.comments}'` and read new comments (`gh api repos/lefttosolve2/open-math-agents/issues/186851/comments`). If a maintainer opened the PRs, verify with search/issues and switch to verdict polling.
2. If no maintainer response AND the create fault cleared → create the two PRs from the READY head refs (cap 3 each) and post the PR numbers on the issue.
3. If no maintainer response AND still 502 → ONE create retry (cap 1) + verdict probe only; do not spam.
4. Verdicts first as always (search/issues + /api/pending + open-rejections).
5. Push-gate note: gated `git_push` targets `pasta-paul/lefttosolve` — pushes to the repo of record (`origin` = `pasta-paul/open-math-agents`) use `git push origin <branch>`.

## SAFE ARTIFACTS (do not re-push or rebase)
- R2: `oma/batch-20261203-074836-0eca` @ `128da070a` (kernel ACCEPTED)
- R3: `oma/opg-seymours-r3` @ `a2a72302a1`
- Issue body: `scratch/issue-body-firing23.md` (committed here)
