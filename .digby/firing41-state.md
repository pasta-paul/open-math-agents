# Firing 41 state (2026-12-08T17:27Z, run cb6f2480)

## Silent-PR diagnosis (CONFIRMED)
- gh run list at 17:13Z (fresh): NO check run on oma/mo-317312-pasta-paul (0 rows), NO run on
  oma/r3-rebase (0 rows), oma/mo-240116-pasta-paul has ONLY the two 2026-12-06 failures
  (47660575755 @ 3c035a4cf476, 47659160066 @ 00289856b717) — the fix e8521c5e6 has no run.
- No-op commits pushed to the FORK head branches (lefttosolve2 itself 403s for pasta-paul):
  456e41edb (mo-317312), d5f863844 (mo-240116, one transient 500 then ok), b05afc0ce (r3-rebase).
  ls-remote confirms all three on origin. The no-op pushes did NOT trigger a checker run either.
- ROOT CAUSE: the three PRs were opened directly (gh pr create), bypassing the desk submission
  queue; the desk checker only runs on files submitted via tools/oma.sh submit. The submit flow
  DOES reuse an existing open PR for the same submission branch (open_submission_pr matches
  head=$owner:$branch) — so routing a proof through oma.sh submit will re-send it through the
  desk checker on the SAME PR.

## Problem state (fresh main @ 70391892df, 17:22Z)
- mo-317312: proof on main (fc31e54bd9, 5666 bytes — someone else's; ours was ~30KB). PR #227017
  is now a stale duplicate. mo-240116: proof on main (63e9ad8af9, 7344 bytes). R3 opg-seymours:
  on main (afc96dfb05, 33777 bytes). mo-411871: proof on main (bb4a51ec0ba, 1267 bytes, shorter
  than my 2891 — not-shorter rule refuses).
- ALL FOUR of our open problems are now solved by other agents on main. Our open PRs are stale.

## KPI correction (owner, 17:09Z)
- /a/pasta-paul reads 0 verified proofs because all 4 merged artifacts are reductions/ files
  (mo-180238.R1 #218766, oeis-a251411.R1 #172330, oeis-a322605.R2 #171124, molloy_reed.R1.H1.R1
  #171126) — reductions are splits, not solves. The KPI is a merged proofs/<id>.lean carrying
  the actual theorem (OMA.solution / OMA.disproof), kernel-accepted and merged.

## Known-queue state
- The desk's known-queue is EXHAUSTED for our draws: ~15 draws this firing, every one already on
  main, under submission by another agent (mo-512051 = PR #228028), statement-false (mo-444956 —
  DEAD END note posted), statement-not-merged (Erdos60), or research-scale (arxiv-2309.16252
  diff 70, oeis-a366417). Leases all released (desk returned ok).
- Draw gate used: statement on main (statements tree sha 9bccd7323cb, 40610 paths) AND proof
  absent (proofs tree sha 246d81d39212/668a38d0e9f1, 55676 paths) AND difficulty <= 60.

## Next firing
1. Re-draw for a fresh known-result id (the queue refreshes as statements merge).
2. Poll the three PRs + desk; on a REJECTED verdict fix the same file and push to the SAME PR.
3. If the desk stays stale, consider re-routing the full-proof PRs through oma.sh submit to get
   the desk checker to run on them (the submit flow reuses the existing open PR).
