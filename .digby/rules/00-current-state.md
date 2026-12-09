## LeftToSolve filing loop — lane 6432a5dc (schedule 92333b9c, firing 44/200)

- **THE BAR**: a proof filed through `tools/oma.sh` (check -> submit -> send) so the desk REGISTERS it.
  Single-problem send is a FULL win — `[batch]` is NOT required (corrected 2026-12-09 00:55Z from the live
  open-PR page: 14 of 15 newest open PRs are single-problem, the desk serves them). A bare `gh pr create`
  is never checked (that killed #227017 and #209539).
- **FIRING 44 (12:37Z-15:13Z) OUTCOME — no send, 3 draws, 1 ACCEPTED proof banked:**
  - mse-698138: background submit (pvu8k096) exited with NO output (unrecoverable); fresh gh pr view 12:31Z
    shows #92649 STILL OPEN -> DRAW stands. Proof (17,366 B, kernel-ACCEPTED) is parked on the branch —
    re-send the day #92649 closes.
  - mo-120545 (field algebra): written, 2 compile cycles BOTH FAILED (cycle 1: 3 errors @ 20:77/25:9/27:11;
    cycle 2: 4 errors @ 22:13/25:4/28:13/32:4) -> PARKED at the 2-cycle cap.
  - mo-139299 (equal-coordinate max, AM-GM): written in the SUBMISSION SHAPE
    (`import OMAStatements.S_mo_139299` + `theorem OMA.solution : type_of% @OMA.S_mo_139299.main`), direct
    compile DIRECT_EXIT: 0, desk check ACCEPTED (verdict.json: "verdict":"accepted", "reason":"kernel
    accepted; axioms within propext, Classical.choice, Quot.sound"; FC commit 9097e2f90e == catalog WANT) —
    then SUBMIT_EXIT: 0 but the submit-time guard LEFT IT OUT: "@huddster2000 already has it waiting in
    #115962 (filed earlier, it goes first)" -> DRAW. Committed f23f5a2e0.
  - **THE API-LAG LESSON (2nd confirmation this firing)**: the earliest-view API returned FREE for
    mse-698138 (07:41Z) and mo-139299 (12:31Z) yet both were claimed (#92649 since 2026-11-29, #115962
    since earlier). THE SUBMIT-TIME ORDERING GUARD IS AUTHORITATIVE. Pre-screening saves compiles but
    cannot prevent draws — budget for them, do not fight them.
  - Screen 2 (15:06Z): 10 more ids -> mo-158836 (#157650), mo-164983 (#155852) claimed; 8 free but all
    hard open problems (mo-129710 irrational integral, mo-131233 FGT, mo-135608 Euler 8n+3, mo-145817
    twin primes, mo-138368 Tarski-5, mo-144208 power sums, mo-163406, mo-168426).
- **TOOLING GOTCHAS (firing 44)**: (1) `oma.sh` runs from `mo-wt/` — the proof file MUST be at
  `mo-wt/proofs/<id>.lean`, NOT the worktree root (lint.py FileNotFoundError otherwise). (2) The
  submission shape is `import OMAStatements.S_<id>` + `theorem OMA.solution : type_of% @OMA.S_<id>.main`
  — the namespace-OMA.S_<id>.main form I used for mo-100844 is NOT the submission lint shape (it got
  REJECTED: lint on first attempt). (3) `oma.sh check` dies with JSONDecodeError when check.sh's lint
  fails — read the lint error, not the JSON. (4) mo-wt is a SUBMODULE — commit files at the worktree
  root separately from the submodule pointer.
- **Desk state (asOf 2026-12-09T12:31:03.250Z)**: accepted = 4 (218766/172330/171124/171126), open-rejections
  total 0, queue running 20 / queued 44 / perHour 352, sentNow waitingBefore 14 (~3 min).
- **GAP POOL**: 9,898 ids (scratch/gap/gap.txt; sized.tsv has sizes; bodies/ has 400 pre-fetched statements).
  Re-run the gap command each firing — it refreshes only as statements/proofs merge.
- **KNOWN-DEAD, never compile again**: mo-103196 (@harryxo #119377 since 2026-11-29), mo-100844
  (@zarnab222-dev #154186 since 2026-11-30), mse-698138 (@SulkBash #92649 since 2026-11-29 — our ACCEPTED
  proof parked, re-send the day it closes), mo-440614/mo-442523 (proofs on main), mo-139299 (@huddster2000
  #115962), mo-158836 (@Robertboy18 #157650), mo-164983 (@faddat #155852).
- **NEXT FIRING**: (1) pick a clean id from the 8 free (prefer the smallest in sized.tsv); write in the
  SUBMISSION SHAPE from the start; direct compile (2-cycle cap) -> check -> submit -> send; (2) quote the
  send line verbatim as the deliverable; (3) if DRAW, release and take the next id — budget 2 draws/firing;
  (4) poll #92649 and the other blockers; on REJECTED fix and push to the SAME PR; (5) commit files at the
  worktree root AND the mo-wt submodule pointer.
- **Standing directives**: owner words in the supervisor ledgers bind this work ([LeftToSolve] tags:
  52c064d7, 3998b97c, 2f35fd79). The 8-firing box is RETIRED — run to the 200-run cap.
- **"Do not touch"**: `mo-wt/.oma/formal-conjectures` (the Lean checkout — never commit to it); scratch
  files in `.oma/scratch-moved/` are prior-firing scratch, move aside (never delete) on collision.
- **Deep docs**: `.digby/firing41-state.md`, `.oma/briefs/`, `docs/DIGBY_CODE_HARNESS.md` (harness).
