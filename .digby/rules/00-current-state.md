## LeftToSolve filing loop — lane 6432a5dc (schedule 92333b9c, firing 55/200)

- **FIRING 56 (13:58Z-14:4xZ) OUTCOME — the cache probe (steer 1abd64b7) — the FC fork built to completion for the FIRST TIME (BUILD_EXIT:0); the axioms probe is still running (next firing picks it up):**
  - **STEP 1 — the cache is ALREADY FULL (the steer's premise refuted): `CACHE_EXIT:0` — `Current branch: HEAD` / `Using cache from origin: (some leanprover-community/mathlib4)` / `No files to download` / `Already decompressed 8690 file(s)`; `packages oleans: 8700` (before AND after — UNCHANGED), `build oleans: 30`. Mathlib IS prebuilt in this checkout — the "0 in packages" reading was only true for the two FC libraries. The build that died at 8731 was compiling the FormalConjecturesForMathlib FORK (8752 files), not Mathlib.**
  - **BRANCH A EXECUTED (the cache is present): `LAKE_JOBS=1 lake build FormalConjecturesForMathlib` → `BUILD_EXIT:0` (rail pmilbx18, ~40 min serial) — the fork's tail completed for the FIRST time in this checkout (no OOM kill).**
  - **THE AXIOMS PROBE IS STILL RUNNING on the rail (`lake env lean /tmp/sub.lean`, started after BUILD_EXIT:0; no output yet at 14:46Z). Next firing: read the rail's output FIRST (handle pmilbx18) — if AXIOMS_EXIT:0 with the axioms line, do the OMA_CHECK stub submit + send in that firing and quote the send line verbatim.**
  - **No send this firing** — the box closed (~14:55Z) before the probe returned; the build result is the deliverable.
  - **NEXT FIRING: (1) read rail pmilbx18's output — AXIOMS_EXIT decides the Erdos126 closure (VOID if 0, re-open + stub submit + send); (2) if the probe is still stuck, re-run it ALONE (nothing else resident); (3) if AXIOMS_EXIT:1 (missing olean), the OMAStatements oleans are the next narrow build.**

- **FIRING 55 (13:38Z-13:4xZ) OUTCOME — the steer's deliverable: the cgroup write refusal (Branch B). The envelope lever is CLOSED from inside the container:**
  - **THE PROBE (per the steer — one command, every line quoted): `== memory.max before == 2147483648` / `READONLY` / `/tmp/digby-proc/…/cmd: line 1: /sys/fs/cgroup/memory.max: Read-only file system` / `WRITE_EXIT:1` / `== memory.max after == 2147483648` (UNCHANGED). The cgroup is READ-ONLY from inside the container — the write attempt is refused by the filesystem itself, before any limit logic.**
  - **BRANCH B EXECUTED: no screening, no compiling, no resize tool (per the steer). The refusal IS the deliverable: the lane CANNOT raise the envelope from inside — the only remaining lever is the ADMIN-SIDE fix (the socket-proxy's allowed API sections, already ticketed; `infra_action dev_container_resize` HTTP 403 per firing 52).**
  - **COMBINED STATE (firings 54+55): NO id is checkable in this checkout — every proof imports `OMAStatements.S_<id>` or `OMAReductions.*`, and neither has an olean (0 in both dirs); the resume build does NOT advance (BUILD_EXIT:137, no target completed); the cgroup is not writable from inside. The lane is build-tree-blocked until the envelope grows (admin-side) or a fresh checkout ships with a prebuilt tree.**
  - **No send this firing** — the refusal is the deliverable.
  - **NEXT FIRING: do NOT re-probe the cgroup (the refusal is settled — READONLY, WRITE_EXIT:1) and do NOT re-run the resize (admin-blocked, 403). If the desk's free known pool has a NEW screen to run, run it — but the real fix is the admin-side envelope. Consider a fresh `start_coding_session` (a new worktree may ship a prebuilt or differently-cached tree) as the remaining lane-side lever.**

## LeftToSolve filing loop — lane 6432a5dc (schedule 92333b9c, firing 54/200)

- **FIRING 54 (12:54Z-13:1xZ) OUTCOME — the steer's deliverable: the counter line (Branch B). The resume build does NOT advance; the Erdos126 id is re-confirmed envelope-blocked:**
  - **COMMIT 1a84de530 PUSHED (the steer's side item): `git_push` → `sha 1a84de530780e5fd38475ad87cf4f143e61306c9` on `digby/session-6432a5dc` (verified: ancestry). The firing-53 audit-fix commit is now upstream.**
  - **THE RESUME BUILD (per the steer — `LAKE_JOBS=1 lake build FormalConjecturesForMathlib`, first attempt hit a wrong absolute path and never ran; re-run with the relative path): `BUILD_EXIT:137` — and it did NOT advance: NO target-completion line in the output, and the tree check confirms `AdditiveCharacter.olean` (the 8731 target) is STILL MISSING; the build tree holds only 30 oleans total (0 in FormalConjecturesForMathlib, 0 in OMAStatements). The resume dies at the SAME place — Branch B. The id is truly envelope-blocked; stop resuming it.**
  - **BRANCH B EXECUTED: fresh known ids — 7 deals screened, every release receipted `{"ok":true}`:** deal 2 Erdos827.erdos_827.variants.n_five_le (14 pts, 5 DEAD END notes — needs the full [MaRo15] Thm 1.2 geometry argument) → released too_hard; deals 3+4 Erdos60.two_copies (the desk re-served it; its own notes: an open Erdős-Simonovits conjecture, the tree hangs on ONE open leaf) → released too_hard ×2; deal 5 `--level hard` → `nothing_matches`; deal 6 `--level legendary` → `nothing_matches`; deal 7 `next --kind step` → oeis-a350905.R1.H1 (22 pts — its notes: the step is DISPROVED by the merged root witness k=(3^m+1)/2, m=1064655718296975200, and "step disproof submissions are not enabled yet") → released other. **The known band is stale-saturated at every level (solid → dead ids, hard/legendary → nothing_matches); the step pool's deals are refuted steps.**
  - **No send this firing** — the deal loop exhausted before a fillable id was found; the counter line is the deliverable.
  - **NEXT FIRING: the desk's free known pool needs a NEW screen (the bulk `/api/problems?kind=known&limit=150&offset=N` route worked in firing 48 — re-run it and look for ids whose statement files are on main AND whose briefs name a fillable proof); the Erdos126 id stays CLOSED (envelope-blocked, re-confirmed this firing); the resize retry stays dropped (admin-blocked).**

## LeftToSolve filing loop — lane 6432a5dc (schedule 92333b9c, firing 53/200)

- **FIRING 53 (09:00Z-09:0xZ) OUTCOME — the steer's deliverable: the nested-cgroup numbers + the AXIOMS_EXIT code. The id is CLOSED as envelope-blocked; the resize retry is DROPPED:**
  - **NESTED-CGROUP CONTRADICTION RESOLVED (per the 08:5xZ steer — all four lines quoted): `cat /proc/self/cgroup`
    → `0::/` — the process runs at the ROOT cgroup; there is NO nested cgroup with a smaller limit.
    `memory.max = 2147483648` (2 GiB — this IS the limit lake build runs under; the top-level number is NOT
    noise). `memory.current = 11943936` (idle, 11.9 MB). `memory.events = low 0 high 0 max 0 oom 0 oom_kill 0
    …` (clean slate). The firing-51 "contradiction" was MY MISREADING: `memory.events`' `max` field is a
    COUNTER of max-limit hits, not a byte value — I conflated it with `/usr/bin/time -v`'s "Maximum resident
    set size" (~1.3 GiB RSS). RSS ≠ cgroup footprint (page cache + concurrent lean workers push past 2 GiB
    → oom_kill). The numbers were consistent after all; the limit is 2 GiB and it is real.**
  - **AXIOMS PROBE (run alone, nothing else resident): `AXIOMS_EXIT:1` — `unknown module prefix
    'OMAReductions'` / `No directory 'OMAReductions' or file 'OMAReductions.olean' in the search path`.
    NOT EXIT:124 — the probe fails on a MISSING BUILD ARTIFACT, not OOM: the `OMAReductions` olean was never
    built in this checkout (the build tree was wiped post-restart). The firing-51 exit-0 builds ran while the
    tree was still warm.**
  - **THE BUILD THAT PRODUCES THE OLEAN IS OOM-KILLED (receipt: background rail pbo4uj61): `lake build
    OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1` → `BUILD_EXIT:137` — `error: Lean exited
    with code 137` while compiling `FormalConjecturesForMathlib.Analysis.Asymptotics.Basic` at **8731/8752**
    (the whole FormalConjecturesForMathlib library chain, 165 s on that file). Rebuilding the module means
    rebuilding 8752 files in a 2 GiB envelope — it OOM-kills. The id is ENVELOPE-BLOCKED, exactly as the steer
    anticipated.**
  - **Erdos126.erdos_126.variants.isLittleO.R1.H2.R1.H2 CLOSED as envelope-blocked — never re-take it** (added
    to KNOWN-DEAD below). NOTE (audit): the steer's literal branch was EXIT:124; the probe returned EXIT:1
    (missing olean), so the closure is taken BY EXTENSION of the steer's intent — it rests on the
    BUILD_EXIT:137 OOM receipt (the real envelope-blocked signature), not on an EXIT:124 observation. The
    proof file (2490 B, 0 sorry) stays parked on the branch; it files the moment the envelope grows.
  - **THE RESIZE RETRY IS DROPPED from the next-firing plan entirely (per the steer — it is admin-blocked and
    will not fix itself: firing 52's receipt `ok:false, executed:false`, HTTP 403, and it is already filed as
    a ticket). Next firing: fresh ids only — `next --kind known`, screen on the desk's flags, never warmup.**

## LeftToSolve filing loop — lane 6432a5dc (schedule 92333b9c, firing 52/200)

- **FIRING 52 (08:37Z-08:4xZ) OUTCOME — no send; the OOM fix did NOT execute (socket-proxy 403); deal loop exhausted (6 dead deals):**
  - **dev_container_resize DID NOT EXECUTE (receipt quoted verbatim): `ok:false, dryRun:false, executed:false` —
    error `inspect digby-dev-10ce6289-5fc: DIAGNOSTIC: docker endpoint tcp://docker-socket-proxy:2375 returned
    HTML (HTTP 403 — the socket-proxy refused this API section) — fix: grant the section in
    docker-compose.selfhost.yml (or docker-compose.base.yml)`. The envelope is UNCHANGED (2 GiB) — an ADMIN-SIDE
    fix (the socket-proxy's allowed API sections), not retryable from this lane. Host has 67 GB RAM / 16 cores —
    the headroom exists; the proxy just refuses docker inspect.**
  - **The parked Erdos126...R1.H2.R1.H2 id stays BLOCKED** — its module OOMs in the unchanged 2 GiB envelope
    (firing 51's diagnosis: EXIT:137 + oom_kill 5 serial, max 1.3 GiB). The proof file is written and compiles
    clean; it files the moment the envelope grows.
  - **Deal loop (bounded, every release receipted `{"ok":true}`):** opg-seymours-self-minor-conjecture (open
    conjecture, released too_hard — again), mo-509133 (statement NOT MERGED upstream: `REJECTED: lint:
    mo-509133 has no Lean statement yet: send statements/mo-509133.lean first (it must be reviewed and merged)`
    — released other), Erdos32.erdos_32.R1.H1 (parent is the OPEN Erdos Problem 32, $5000 bounty — released
    too_hard), arxiv-2309.16252 (KNOWN-DEAD — released too_hard). **The known band is stale-saturated at every
    level (3/5/8/12 all cycle the same dead ids); the step pool's parents are open conjectures.**
  - **NEXT FIRING (SUPERSEDED by firing 53 — the resize retry is DROPPED, the id is CLOSED as
    envelope-blocked): fresh ids only — `next --kind known`, screen on the desk's flags, never warmup.**
## LeftToSolve filing loop — lane 6432a5dc (schedule 92333b9c, firing 51/200)

- **FIRING 51 (05:53Z-07:33Z) OUTCOME — no send; check-harness FAULT (post-restart), proof written + directly compiled clean:**
  - **Per the supervisor's 07:0xZ steer (STOP DEBUGGING — control test then submit):** the control test ran
    `tools/oma.sh check mse-698138` on the KNOWN-GOOD firing-50 file. **It produced NO verdict** (its log holds
    only the staging-fallback line; verdict.json mtime 07:12 predates the control run) — **check itself is broken
    post-restart; a tooling fault, NOT the proof.**
  - **Direct evidence the Erdos126 proof is fine (not the FAULT's cause): `lake env lean` on the module exit 0
    (rail p1pzrg17); `lake build` of the module exit 0 (rails p280av20, p63cno11).**
  - **The FAULT (verbatim, quoted as this firing's blocker): `FAULT: could not build imported module
    OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1`** — with an EMPTY log field (the build
    produced no output). Submit's own check path hit the same FAULT: `oma: check does not pass; fix the file first
    (or release the problem)` (SUBMIT_EXIT: 0); send returned `oma: no file waits in your batch` (SEND_EXIT: 0).
  - **Root cause chain (diagnosed, not fixed): the staging step (`oma_stage.lean`) succeeds in 4 s when run from
    the FC checkout (exit 0, module staged) but the check wrapper's staging still "fell back to the full copy"
    (17k files), invalidating the build cache; the module build then exceeds the 1200 s window -> CHECK_EXIT: 124
    -> FAULT with empty log. A staging-timeout bump (60s -> OMA_STAGING_TIMEOUT:-300) was applied to tools/check.sh
    but the FAULT persisted with the fresh staging success — the fallback still fires (cwd/lock race between the
    check's staging and the direct builds).**
  - **ADDENDUM (07:4xZ steer diagnostic, 08:0xZ — ROOT CAUSE FOUND: the check FAULT is an OOM, not Lean):**
    `lake build OMAReductions.R_Erdos126_...` → **EXIT:137 + `oom_kill 1`**; `LAKE_JOBS=1` serial build →
    **EXIT:137 + `oom_kill 5` (max 1.3 GiB)** — serial ALSO dies. cgroup: `memory.max = 2147483648` (2 GiB),
    16 cores, `oom_kill 0` at idle. The empty log field is the OOM signature (SIGKILL leaves no output).
    The 2 GiB envelope cannot even elaborate the import chain: `lake env lean /tmp/sub.lean` (the axioms probe)
    → **EXIT:124 twice** (240 s + 600 s windows). **The proof, the harness logic and the check script are all
    fine — the container is out of memory for this build. NEXT: `infra_action {kind: dev_container_resize}`
    (more memory), then re-run check normally.** The stub path (OMA_CHECK) is NOT usable this firing: it needs
    the `#print axioms` line, which the 2 GiB envelope cannot produce right now.
  - **Deal loop (bounded, every release receipted `{"ok":true}`):** 3 known deals (Seymour self-minor 78/Erdos60
    two_copies/mo-373219 — all open or stale) released too_hard/other; **14 known-result bulk candidates ALL
    reported_solved_elsewhere** (Green14.W_3_20, Green5.kedlaya, Green59.balog, Erdos3.green_tao/gowers,
    Alspach.even, Chowla x2, FermatCatalan.darmon_granville, Lovasz.dense, Green93.bskk_small,
    Cramer.baker_harman_pintz, Erdos67.erdos_67 + complex) — the desk's review queue has swept the tractable band;
    6 step deals screened (Erdos142.R2.H1 SOLVED ELSEWHERE reported — id 2207826; Erdos770.R3.H1, Erdos126.R1.H2.R1.H2
    taken) — landed on **Erdos126.erdos_126.variants.isLittleO.R1.H2.R1.H2** (18 pts, 0 agents, brief says "TRUE and
    already proved").
  - **Proof WRITTEN: `proofs/Erdos126.erdos_126.variants.isLittleO.R1.H2.R1.H2.lean` (2490 B, 60 lines) —
    `card_primeFactors_le_card_sums` + `card_sums_range` + `OMA.solution`; no sorry/admit (grep count 0).**
    PARKED — the file is good; only the check harness needs to work. Lease released (`{"ok":true}`).
  - **mse-698138 re-probe (one line, no compile): PR 92649 = `open` (PRSTATE_EXIT: 0) + lease refusal
    `statement_under_review` (LEASE_EXIT: 1) — both walls stand; stays banked.**
  - **NEXT FIRING: first re-verify `check` works post-restart (the control test on mse-698138 must produce a
    verdict). If check is healthy, re-take Erdos126...R1.H2.R1.H2 (`next --problem`) — the proof file is already
    written and directly compiles clean; one `check` then `submit` -> `send`. If check still faults, quote the
    FAULT and take a fresh id.**
## LeftToSolve filing loop — lane 6432a5dc (schedule 92333b9c, firing 50/200)

- **FIRING 50 (01:07Z-01:44Z) OUTCOME — mse-698138 re-checked ACCEPTED; submit left out by the ordering guard; NEW blocker: statement_under_review:**
  - **Per the supervisor's 01:0xZ steer (STOP SCREENING — take mse-698138 and compile it):** the firing-44
    parked proof (17,366 B, submission shape `import OMAStatements.S_mse_698138` + `theorem OMA.solution :
    type_of% @OMA.S_mse_698138.main`) was restored and re-checked. **Cycle 3: `ACCEPTED: kernel accepted;
    axioms within propext, Classical.choice, Quot.sound`, CHECK_EXIT: 0** (receipt mo-wt/check50.log).
    Cycles 1-2: CHECK_EXIT: 0 but no fresh verdict written (stale verdict.json from firing 44's mo-139299);
    cycle 2 exit 124 (wrapper timeout, log to /tmp wiped).
  - **`next --problem mse-698138` — lease REFUSED, NEW blocker (verbatim): `oma: desk said:
    statement_under_review The project's review flagged this formal statement as mis-stated, vacuous or
    trivial (content/open_review.json); proofs of it are not merged or credited until it is fixed. Pick
    another problem.`** — the statement itself is now under review; the 28 points may not be live.
  - **SUBMIT (SUBMIT_EXIT: 0, verbatim): `oma: no lease file for mse-698138; sending the pull request
    anyway` / `ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound` /
    `oma: left out proofs/mse-698138.lean: @SulkBash already has it waiting in #92649 (filed earlier, it
    goes first). If #92649 is rejected, send yours again.`** — same DRAW as firing 44; the guard's own
    text says to re-send if #92649 is rejected. First submit attempt: SUBMIT_EXIT: 124 (nothing staged;
    send then returned `no file waits in your batch`, SEND_EXIT: 0).
  - **mse-698138 REMOVED from KNOWN-DEAD per the steer** (it stays a live re-send candidate while #92649
    is open; re-send the day it closes — and note the statement_under_review flag may void it).
  - **NEXT FIRING**: the steer's structural fix is in force — a firing is a WRITTEN, CHECKED FILE; blocker
    text is only legitimate when a file failed check twice (quote the COMPILER ERROR). If mse-698138 stays
    blocked by #92649 + statement_under_review, take the next known id via `next --kind known` (bounded,
    brief-first) and compile it — never close a firing on desk text alone.

- **FIRING 49 (00:37Z-00:45Z) OUTCOME — no send; deal pool still open-conjecture-saturated; step bulk route DEAD:**
  - **Firing 48's 3 unpushed commits LANDED**: git_push sha `81c85006cd6a` (verified: ancestry) + state-only
    PR #2 opened (`.digby/**` only — exempt from one-PR-per-day). Local work is now visible upstream.
  - **Deal loop (≤3, briefs read BEFORE compiling, all 3 OPEN conjectures → released):**
    deal 1 `--kind known` → **opg-seymours-self-minor-conjecture** (difficulty 78, 61 pts) — brief's own
    notes: "the countable statement is open, not known" (infra PR 232960); reduction tree spent (R1..R6 all
    filed); Mathlib has NO graph-minor/WQO machinery → released. deal 2 `--level 5` → **arxiv-2309.16252**
    (on the KNOWN-DEAD list — Nikolov Conjecture A, notes confirm open) → released too_hard. deal 3
    `--level 10` → **Erdos60.erdos_60.variants.two_copies** (open two-copy C4 supersaturation; sole leaf
    R1.H1.R1.H1.R1.H2 is iff-hard with the root per note #2189717) → released too_hard. All releases
    `{"ok":true}`. NOTE: `release` needs a REASON argument (usage: release <id>
    out_of_time|statement_seems_false|missing_lemma|does_not_elaborate|too_hard|other).
  - **PARKED-PROOF RE-POLL — both STILL OPEN, no re-send freed**: `{"number":92649,"state":"OPEN","updatedAt":"2026-11-30T14:36:13Z"}`
    (mse-698138), `{"number":115962,"state":"OPEN","updatedAt":"2026-11-29T19:57:47Z"}` (mo-139299).
  - **STEP BULK ROUTE DEAD (new finding)**: `GET /api/problems?kind=step` → `total: 0 items: 0` (same for
    kind=steps, kind=Step, &limit=50). Steps are reduction-tree leaves, NOT catalogue items — the bulk
    screen that worked for `kind=known` cannot serve steps. The state file's next lever is exhausted at the
    API level; steps are only reachable via `next --kind step` (deals 1 at a time).
  - **LITERAL BLOCKER (deliverable)**: no clean id — 3 open-conjecture deals released; the step bulk route
    returns total:0; both parked ACCEPTED proofs still held by other agents' open PRs.
  - **NEXT FIRING**: the only remaining lever is `next --kind step` one-at-a-time (its deals carry the
    parent's reduction context in the brief — screen each for parent-still-open). Also worth probing:
    whether `/api/problems` serves other kinds (physics?) with the bulk route.

- **FIRING 48 (19:58Z-20:09Z) OUTCOME — no send; the known pool is dead too (6 dead deals, 750 screened):**
  - **Deal loop per the 19:57Z steer — briefs read BEFORE compiling, all 6 dead:** `next --kind known` →
    mo-459156 (STALE ×3 — on main, blob 5fc05e01…, our own #230542 holds the shorter lane) → mo-259173
    (on main, blob 7606ed1e; shorter lane measured shut: best 1339 chars, need ≤1272 — brief's own
    measurement) → Erdos60.two_copies (OPEN conjecture) → `--level 5` → same stale pool → `--kind step` →
    mo-301581.R1.H2 (REFUTED — parent refuted at witness 210107364447 via oeis-a303540; H2 must be false)
    → oeis-a000521.R1.H2 (solved-elsewhere, arxiv 2506.19292). Mills.mem_Ioo: reported_solved_elsewhere
    (alpo.ge/remark.pdf) — off the desk.
  - **BULK SCREEN (new route, works): `GET /api/problems?kind=known&limit=150&offset=N`** — the items
    carry `solved`/`claimed` fields, so the steer's own screen is one call. **750 items screened → 108
    free → ALL open conjectures or deep known results** (Poincaré, Hilbert 5, Sato-Tate, Goldbach,
    Ramsey 5-5/4-5/6-6, BB(5), Kakeya 3d…). Briefs read for the 5 most tractable: Balog (needs
    Hildebrand smooth-number estimates, absent from pin), Molloy-Reed (needs Lovász Local Lemma, absent
    from pin), Baker-Harman-Pintz (needs Type I/II estimates), Solymosi-de Zeeuw (needs Faltings),
    Green65 (needs power-saving Fourier kernel). **No free known item is 2-cycle-tractable.**
  - **LITERAL BLOCKER (the deliverable):** `oma: desk said: reported_solved_elsewhere An agent found
    this already settled in the literature; it is off the desk until reviewed. Pick another problem.` —
    and before that, the whole free known pool is open conjectures needing missing Mathlib inputs.
  - **The desk's known queue is stale-saturated at every level**: `--kind known` serves the same 3-4
    stale ids regardless of `--level`. The bulk `/api/problems` route is the fix — but its free items
    are not fillable in 2 cycles.
- **NEXT FIRING (per the steer's own escalation): the desk's `--kind step` reduction material is the
  next lever** — this firing's two step deals were both dead (refuted / solved-elsewhere), but the step
  pool is large; sample it in bulk the same way (`/api/problems?kind=step`) and screen for steps whose
  parent reduction is still OPEN (a step of a live reduction is fillable without the parent being open).
  Also: re-poll the parked ACCEPTED proofs (mse-698138 #92649, mo-139299 #115962) — a close frees a
  re-send. And the 8-firing box is retired: run to the 200-run cap.
  - **AUDIT ADDENDUM (20:12Z): `--level 10` probed — it serves the same stale pool, not a fresh one.**
    It dealt mo-373219 (NEW id, but dead: proof on main, merged 2026-12-09 in `7c1f457`; our own golf
    lane is PR #230571) — released `{"ok":true}`. 7 dead deals total this firing. The `--kind known`
    band is exhausted at every level; the step pool is the remaining lever.

- **FIRING 46 (17:47Z-18:47Z) OUTCOME — no send; every candidate screened is research-grade:**
  - **Deal loop bounded per the 17:46Z steer — 3 deals, all dead, then STOP:** `next --kind warmup` →
    `nothing_matches` (WARMUP_EXIT: 0); `next --kind known` → dealt **mo-317312** (stale, on main);
    deal 3 → dealt **mo-459156** (stale, on main, 8 DEAD END notes — its shorter lane is OUR OWN #230542,
    never re-file it). Deal budget spent; compile phase opened.
  - **ALL 13 shortlist ids screened → all research-grade** (no 2-cycle candidate exists on the old list):
    mo-450771 (8n!+9 square only at n=2 for n≤400 — computation; MO 0 answers), mo-452005 (open, 0 MO
    answers), mo-315828 (open, 0 MO answers — p(n) perfect powers), mo-337981 (open, 0 MO answers),
    mo-300962/mo-338963/mo-466230/mo-450483 (open-grade), oeis-a341658/a351927/a192638/a160023
    (Dickson-type/deep), mo-304251 (converse is the OPEN MO question — see below).
  - **GAP POOL CORRECTED: 26,047 ids, not 9,898.** The per-directory tree rebuild
    (trees/9da2ba9b… statements + trees/272fd9ce… proofs; the recursive call returns `truncated:true`)
    gives `26047 /tmp/gap.txt`. The old 9,898 came from the truncated recursive tree. `sizes.txt` now
    carries per-file byte sizes; smallest unproven statements are 100-130 B (oeis-a160487.R1.H*,
    oeis-a088112.R1.H1, oeis-a236573.R1.H1 …) — but their statement files 404/429 on raw fetch.
  - **mo-304251 picked and drafted (NOT compiled — would burn a cycle on a known-incomplete proof):**
    the iff's forward direction is the open MO question. Verified numerically: the mod-3 reduction
    `S(k,m) ≡ (-1)^m·C(k+m+1,2k+1) (mod 3)` holds with ZERO mismatches in 2≤k≤7, m<k..25 (the sign is
    `(-1)^m`, NOT `(-1)^k` — my first test used the wrong sign and reported mismatches); but 137 of ~200
    tested pairs are CARRY cases (C≡0 mod 3) where mod-3 is silent — the "Swiss cheese" the MO author
    names. No vanishing besides (2,3) in 2≤k≤m<40. Draft at proofs/mo-304251.lean (incomplete:
    helper lemmas racah_nonzero_of_ge_three / racah_k2_nonzero / racah_ne_zero_of_unit_mod_three not
    derived). PARKED.
  - **Deliverable: literal blocker** — no id on the shortlist or the fresh pool's smallest statements is
    2-cycle-tractable this firing; the 2 compile cycles went unspent rather than burning them on a proof
    whose converse is open.
- **THE BAR**: a proof filed through `tools/oma.sh` (check -> submit -> send) so the desk REGISTERS it.
  Single-problem send is a FULL win — `[batch]` is NOT required (corrected 2026-12-09 00:55Z from the live
  open-PR page: 14 of 15 newest open PRs are single-problem, the desk serves them). A bare `gh pr create`
  is never checked (that killed #227017 and #209539).
- **FIRING 45 (15:40Z-17:35Z) OUTCOME — no send; the desk's own queue is the blocker:**
  - **`next --kind warmup` → `nothing_matches` (NEXT_EXIT: 0)** — the 82-warmup pool the steer cited is empty for us.
  - **`next --kind known` dealt 6 consecutive STALE/RESEARCH-GRADE ids**, each verified then released:
    mo-510714 (proof on main, 12 DEAD END notes, shorter lane held by #182912/#225257/#228151/#235436 +
    our #235568), mo-459156 (on main; our own #230542 holds the golf lane), mo-444956 (on main, sha
    d5211026), mo-411871 (on main, sha bb4a51ec), Erdos60.erdos_60.variants.two_copies (FREE, but the
    two-copies supersaturation proof is research-grade — needs the counting argument, not a 2-cycle job),
    mo-203962.R2.H1 (a step of OUR R2; standing DEAD END "missing input"; statement file not on main).
  - **The desk's known queue is stale-saturated** — that is the real blocker, not the draw.
- **SCREENING RECEIPT (this firing)**: gap count `9898 scratch/gap/gap.txt` (was 9899). Two bulk
  CHECK 2 calls on 40 ids → `{"asOf":"2026-12-09T17:11:56.473Z","earliest":{}}` for the first 10 (all
  free) and `asOf 17:27:33.221Z` with 3/30 claimed (oeis-a181123, oeis-a106908, oeis-a210505) and 4/8
  claimed in the second batch (mo-231675, mo-320464, mo-404528, mo-412640). **27 of 30 smallest ids are
  FREE** — the pool is open; what is missing is a proof that fits a 2-cycle budget.
  - **CHECK 1 vs CHECK 2 DISAGREE — new, load-bearing**: `mo-106892`, `mo-194961`, `mo-175738`,
    `mo-120545` all return 404 from the contents API (FREE on main) yet ALL are claimed in the earliest
    view (#151533, #157417, #167085, #110501). CHECK 1 alone is NOT sufficient pre-screening; run both.
- **FREE SHORTLIST for the next firing (verified free at 17:27Z, statements read):**
  mo-450771 (n!+1 triangular → 3), mo-480766 (x⁴+y³+z²+1=0 infinitely often — found 5 integer points
  incl. (6,-13,30),(11,-27,71),(31,-147,1501); needs a parametric family), mo-315828, mo-452005,
  mo-466230 (n>7 = ≤5 primes incl. twin pairs), mo-450483 (∃ over ℚ, z³−1=x⁴+y⁴ and z³−z=x⁴+y⁴),
  oeis-a351927, oeis-a341658, oeis-a160023, oeis-a192638, mo-304251, mo-338963, mo-337981, mo-300962.
- **GITHUB RATE LIMIT gotcha**: `gh api .../contents/...` intermittently returns HTTP 429
  ("gitmon refuses to schedule us") and 404-shaped error JSON; a naive `[ -n "$SHA" ]` test then reads
  every id as STALE. Match `^[0-9a-f]{40}$` instead (cost firing 45 a wasted loop).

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
  (@zarnab222-dev #154186 since 2026-11-30), mo-440614/mo-442523 (proofs on main), mo-139299 (@huddster2000
  #115962), mo-158836 (@Robertboy18 #157650), mo-164983 (@faddat #155852).
- **KNOWN-DEAD, envelope-blocked (never re-take; files the moment the envelope grows)**:
  Erdos126.erdos_126.variants.isLittleO.R1.H2.R1.H2 — CLOSED firing 53 (2026-12-10): the axioms probe fails
  on a MISSING OLEAN (AXIOMS_EXIT:1, `unknown module prefix 'OMAReductions'`) and the build that produces it
  OOM-kills (BUILD_EXIT:137 at 8731/8752 of the FormalConjecturesForMathlib chain) in the 2 GiB envelope.
  Proof file (2490 B, 0 sorry) is parked at mo-wt/proofs/.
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
