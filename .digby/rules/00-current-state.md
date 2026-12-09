## LeftToSolve filing loop — lane 6432a5dc (schedule 92333b9c, firing 43/200)

- **THE BAR**: merged PRs on https://lefttosolve.com/a/pasta-paul. Local checker
  ACCEPTED is worth NOTHING — only a merged PR counts.
- **KPI CORRECTION (owner, 2026-12-08T17:09Z)**: a merge is NOT the KPI. The KPI is a
  `proofs/<id>.lean` carrying the ACTUAL theorem (OMA.solution / OMA.disproof),
  kernel-accepted and merged. All 4 merged artifacts are `reductions/` files
  (mo-180238.R1 #218766, oeis-a251411.R1 #172330, oeis-a322605.R2 #171124,
  molloy_reed.R1.H1.R1 #171126) — "No linked proof score" on the profile. File
  `reductions/` only when a full proof is genuinely out of reach in that firing.
- **CHECKED SHAPE (supervisor 17:40Z)**: the ONLY PR the desk checks is the `[batch]`
  PR that `oma.sh submit` + `oma.sh send` create. A bare `gh pr create` PR is NEVER
  checked. Every filing: `next` → write → `check <id>` → `submit <id>` → `send`.
- **GAP POOL OPENED (firing 43, run 977bd3a1, 23:03Z)**: the steer's gap command
  (statements-on-main minus proofs-on-main, via per-directory git-tree API — the
  recursive tree call dies "unexpected end of JSON input" on this repo) returned
  **9,899 ids** (GAP_EXIT: 0): 2377 mo-*, 6146 oeis, 626 arxiv, 253 wp, 200 opg,
  161 mse, 57 erdos, 41 wpc, 13 aist, 9 burdzy. THE DRAW WALL IS GONE — the pool
  refreshes only as statements/proofs merge, so re-run the gap command each firing.
- **mo-100844 = DRAW (firing 43)**: full cycle — proof written to the OMA.solution
  shape (1696 B), DIRECT compile PASSED (DIRECT_EXIT: 0, 0 errors), desk check
  ACCEPTED (CHECK_EXIT: 0, axioms propext/Classical.choice/Quot.sound), submit ran
  (SUBMIT_EXIT: 0) but the desk LEFT IT OUT: "@zarnab222-dev already has it waiting
  in #154186 (filed earlier, it goes first). If #154186 is rejected, send yours
  again." — a duplicate-take, released by the steer's rule. The proof file is
  COMMITTED (proofs/mo-100844.lean) — if #154186 is rejected, re-submit it.
- **mo-103196 = WIP (firing 43)**: statement read (concrete F_2 polynomial claim —
  f·p/g·p weight drop; math verified: f·p and g·p each weight 4 vs 5+6). Proof
  written (algebraic route: ring identities + support case analyses, 6015 B) —
  direct compile ITERATING (last cycle 22 errors: omega failed on the support
  lemmas' `¬a = n` vs `¬n = a` hypothesis orientation; the fix is to state the
  hypotheses in the goal's orientation or add `omega`-closable `have`s). NOT yet
  checked/submitted. Budget ran out at 189/200 — resume the compile next firing.
- **Steer item 4 ANSWERED (verbatim)**: submit42.log `OMASubmission_27280.lean:69:6:
  error: ring failed, ring expressions not equal up to an additive constant`;
  submit42b.log `OMASubmission_28673.lean:68:6: error: ring failed, ring expressions
  not equal up to an additive constant` + `OMASubmission_28673.lean:114:46:
  error(lean.unknownIdentifier): Unknown identifier 'hden'`. The length rule PASSED
  (3737 ≤ 3738) — the desk rejected on COMPILE, the same `ring failed` at the
  `linear_combination` step both times. The route is ALIVE on length.
- **Desk state (asOf 2026-12-08T23:10:20.829Z)**: accepted = 4 (218766/172330/171124/
  171126), open-rejections total 0, queue running 19 / queued 46 / perHour 176.
  PRs: #227017 OPEN 0 comments (parked — not [batch]-titled, desk will never check
  it), #209539 OPEN 2 comments (both the 2026-12-06 rejections; fix e8521c5e6 pushed,
  its re-check never ran), #193100 OPEN 0 comments (parked).
- **NEXT FIRING**: (1) finish mo-103196 — fix the support lemmas' hypothesis
  orientation, direct compile to 0 errors, then check → submit → send for the
  [batch] PR URL; (2) if mo-103196 is taken/duplicate, take the NEXT gap id
  (the pool is 9,899 — re-run the gap command first); (3) if #154186 is rejected,
  re-submit our mo-100844; (4) poll the desk + the 3 open PRs; on REJECTED fix the
  same file and push to the SAME PR; (5) every filing goes through `oma.sh submit`
  + `send` — never a bare `gh pr create`.
- **Known collision (confirmed)**: lefttosolve2 PR #113939 (csjune) occupies the head-ref
  name `oma/opg-seymours-self-minor-conjecture.R3` — push to `oma/opg-seymours-self-minor-conjecture.R3-pasta-paul`
  (or `oma/statements-<id>-pasta-paul`) and open from that.
- **gh pr create cap**: 3 tries, then a literal BLOCKER line quoting the HTTP status.
- **No-op commit triggers**: push to the FORK (origin = pasta-paul/open-math-agents);
  lefttosolve2 itself 403s for pasta-paul (pull-only).
- **Statements must be merged FIRST**: a proof filed before its statement merges is
  rejected for good — verify with the statements-tree check before spending work.
- **FC env limitation**: direct `lake env lean` compile OOMs (exit 137) with 0 errors
  on large proofs — the desk checker is the authority; a direct compile is only a
  triage aid. A silent compile failure leaves the OLD `.oma/verdict.json` in place
  and `oma.sh check` re-reports it — when two consecutive attempts log the SAME
  audit hash, the second was a stale re-read, not a fresh compile.
- **Standing directives**: owner words in the supervisor ledgers bind this work
  ([LeftToSolve] tags: 52c064d7, 3998b97c, 2f35fd79). The 8-firing box is RETIRED —
  run to the 200-run cap (owner directive via supervisor triage, 2026-12-02T13:19Z).
- **"Do not touch"**: `mo-wt/.oma/formal-conjectures` (the Lean checkout — never commit
  to it); scratch files in `.oma/scratch-moved/` are prior-firing scratch, move aside
  (never delete) when a checkout collides with them.
- **Deep docs**: `.digby/firing41-state.md` (firing-41 diagnosis), `.oma/briefs/`
  (per-problem briefs), `docs/DIGBY_CODE_HARNESS.md` (harness).
