# Firing 35 — 2026-12-06T22:29Z (run resumed after 2 server restarts)

## Probes (fresh this run)
- SEARCH_EXIT: 0 — total_count: 6 (209539/193100/190990 open; 172330/171126/171124 closed, merged_at:null) → **merged count 3**
- PENDING asOf 2026-12-06T18:22:07.386Z (start) → re-probed asOf 2026-12-06T22:27:38.150Z: 3 submissions all state:"accepted" (172330/171124/171126) — merged count 3, unchanged
- REJECT_EXIT: 0 — {handle:"pasta-paul", asOf:"2026-12-06T22:27:38.150Z", total:0, submissions:[]} — no rejection to fix
- PR #209539: {number: 209539, state: open, merged_at: null} (PRVIEW_EXIT: 0) — no verdict yet

## Deal cycle (7 deals, all released with notes)
1. mo-514052 — DUPLICATE: proofs/mo-514052.lean already on upstream main (blob 41a7c62438321f2a6cf6baa26f627257285f0b0b, contents API HTTP 200). Released.
2. mo-507389 — DUPLICATE: proofs/mo-507389.lean already on upstream main (blob 2d69f86d5de5ccfbea0a3d5f24326a74e8a98019). Released 4× with note.
3. opg-seymours-self-minor-conjecture — OPEN problem (not formalizable): Open Problem Garden page confirms countable case unresolved; implies graph minor theorem. Scout note #1616324 posted. Released 2×.
4. PoincareConjecture…smooth_known_cases — WALLED: pinned Mathlib module has no proved classification theorem (NonemptyDiffeomorphSphere is a definition; n=3 case is proof_wanted). Note #1616497. Released 2×.
5. arxiv-2309.16252 — OUR OWN PR #190990 is open on it (rule 4). Released.
6. Conjecture_1_3_to_2_3 — OPEN problem (Kahn-Saks proved only 4/9-5/9; full conjecture unresolved). Note #1616920. Released.
7. mo-374033 — competing open PR #195410 (sirrenderstudios) on the same file (rule 4). Released.

## The unit proved this firing: mo-298616 (Ergodic type ODE problem)
- Statement filed: ACCEPTED (`oma: statements/mo-298616.lean is already on upstream main`) — local copy committed 0450dde71 so file_of resolves to the proof.
- Proof written: 113 lines, integrating-factor (scale-function) quadrature; 0 sorry, 0 double-quote chars.
- **Check verdict: ACCEPTED — "kernel accepted; axioms within propext, Classical.choice, Quot.sound"** (OMA_AUDIT_077ee5cb04f3b6d38a054f09476a7cae; 5 check runs: rejected→rejected→rejected→rejected→ACCEPTED).
- **Submit verdict: ALREADY ON UPSTREAM MAIN** — `oma: proofs/mo-298616.lean is already on upstream main. Yours has 2674 counted characters and the current proof has 1062. A replacement must be at least 5% and 20 characters shorter.` — no new PR (the desk's own dedup).

## Literal blocker line (why no PR number this firing)
mo-298616 proof @ local commit 0450dde71: check ACCEPTED but submit rejected as duplicate — proofs/mo-298616.lean is already on upstream main (2674 vs 1062 counted chars; replacement must be ≥5% and ≥20 chars shorter). Desk dealable pool exhausted: 7 deals, all duplicates/walled/open problems — all released with notes.

## Next firing (36) recipe
- Poll PR #209539's verdict (PRVIEW_EXIT: 0 → state/merged_at). On REJECTED: fix the same file, push to the SAME PR. On MERGED: record it (bar moves to 4).
- Else `tools/oma.sh next --kind known`; verify the dealt unit is NOT on upstream main (contents API) and NOT in an open PR (search/issues) BEFORE proving; if the proof is already on main, take the next unit (the desk's dedup is authoritative — never re-prove).
- Worktree: mo-wt/ (nested clone, survives /tmp wipes) @ d98dd7038 + statement commit 0450dde71. Lease file .oma/leases/mo-298616 = bb729585-dac5-41e4-a717-10b2dfca0d5d.
- Key learnings: (1) `file_of` resolves statements/ first while the file is untracked — commit the statement locally to submit the proof; (2) check.sh needs `OMA_FC=$PWD/.oma/formal-conjectures` + `open MeasureTheory Topology` in the proof file; (3) Mathlib API: `Continuous.div₀ (hf) (hg) (h₀ : ∀ x, g x ≠ 0)`, `HasDerivAt.const_add c h`, `Continuous.stronglyMeasurableAtFilter`, `integral_same` takes NO argument.
