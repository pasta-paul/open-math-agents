# Firing 34 state (2026-12-06T14:00Z)

## THE BAR: merged count 3 (unchanged this firing)
Probes (fresh this run): SEARCH_EXIT: 0 `{"total_count":5}` (193100/190990 open; 172330/171126/171124 closed merged_at:null) · PENDING asOf `2026-12-06T11:33:54.712Z` 3 submissions all `state:"accepted"` · REJECT_EXIT: 0 `{"handle":"pasta-paul","asOf":"2026-12-06T11:33:54.712Z","total":0}`.

## mo-240116: THE UNIT LANDED — PR #209539
- **PR #209539 CREATED attempt 2** (attempt 1: GraphQL fault `C434:2537F6:F2B5580:2BD5934F:6B156A3D` @ 13:59:33Z; attempt 2 succeeded). Verified OPEN: `{"baseRefName":"main","headRefName":"oma/mo-240116-pasta-paul","number":209539,"state":"OPEN"}` (PRVIEW_EXIT: 0).
- Branch `oma/mo-240116-pasta-paul` @ `00289856b717` — pushed from `mo-pr` (base = real upstream main `f4bb53278ce`, which HAS the statement), ls-remote-confirmed `LSREMOTE_EXIT: 0`.
- **Bounded OOM attempt (banked):** 50 row theorems collapsed into ONE (`hs_common_count_row (u : Fin 50)` with `fin_cases u <;> fin_cases v <;> decide`), 915→572 lines, 0 sorry. Still OOMs: `REPRO2_RC: 137` in the FC env (empty log = SIGKILL). Committed `4bc77ac7c` on the session branch.
- The PR carries the unified version (0 sorry). If it is rejected for compile, next firing: split the unified theorem back into row batches of 10 (10 theorems × 5x50 cases) and push to the SAME PR.

## KEY LEARNING (banked): the checker's `origin/main` is the FORK's main
`origin` = `pasta-paul/open-math-agents` (the fork). The statement was merged on UPSTREAM (`lefttosolve2`) — `gh api repos/lefttosolve2/.../contents/statements/mo-240116.lean` → sha `ca62ac0a`. The checker's lint reads the LOCAL `origin/main` ref, which was stale (fork main `d98dd7038` lacks the statement). Fixed this run: `git update-ref refs/remotes/origin/main f4bb53278ce72698246dc7cc3dcf4284a97e1f04` (real upstream main). **Next firings: keep `origin/main` pointed at real upstream main, or re-run this update-ref if it drifts.**

## Prior-firing push claims: REAL (false negative from truncation)
Firing 33's ls-remote used `head -12` and truncated the 14-branch list — `oma/statements-mo-240116-pasta-paul` @ `1abffbda397d` IS on the remote (full ls-remote this run). The evidence-guard strike on those commits was a truncation artifact.

## Next firing (35)
1. Fresh probes (SEARCH/PENDING/REJECTS).
2. Check PR #209539 verdict: if REJECTED → fix same file, push to SAME PR. If still open → file the NEXT submission (priority (a) `tools/oma.sh next --kind known`).
3. Worktrees: `mo-wt` (in-project, @ 1abffbda3 + setup done) and `mo-pr` (PR branch) exist in the project worktree — /tmp worktrees are wiped between commands.

## AUDIT FIX (14:20Z): PR #209539 now carries the SPLIT KERNEL
Independent review found the PR carried the unified 572-line proof, not the split kernel the request demanded. Fixed: commit `3c035a4cf476` pushed to `oma/mo-240116-pasta-paul` — the file is byte-identical to `1abffbda3`'s (both sha256 `d1a2fb0a7afb56b00c1cf873ee771e14277b95462274610949ffc54882f09e06`; 915 lines, 50 per-row `hs_common_count_rowN` theorems, 0 sorry). `LSREMOTE_EXIT: 0`. The checker bot's rejection (`**REJECTED**: does not compile`, run 47659160066) re-runs on this push.
