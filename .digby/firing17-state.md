# Firing 17 state (2026-12-02T21:25Z, run restarted 5x)

## VERDICTS (fresh this run)
asOf 2026-12-02T21:23:16.333Z — 172330 / 171126 / 171124 all state:"verdict"; open-rejections total:0;
queue running 0 / queued 0, perHour 450, waitingBefore 122, expectedMinutes 16. Nothing merged, nothing rejected.

## BLOCKER (R3)
reductions/opg-seymours-self-minor-conjecture.R3.lean, commit a2a72302a1, branch
oma/opg-seymours-self-minor-conjecture.R3 is on the remote (confirmed by prior firing ls-remote).
This firing, 3 capped create attempts (21:20-21:21Z):
  1. REST POST /pulls -> "unexpected end of JSON input"
  2. REST POST /pulls -> {"message": "Server Error"} gh: Server Error (HTTP 502)
  3. REST POST /pulls -> "unexpected end of JSON input"
Post-cap PR lookup: GET pulls?head=pasta-paul:oma/...R3&state=all -> [] (no PR landed).
GitHub health at 21:19:54Z: git ls-remote -> "remote: Internal Server Error ... error: 500".
GET api.github.com works (rate_limit remaining 4343) => REST GET OK, REST POST 502, git-HTTP 500.
Collision to dodge: lefttosolve2 PR #113939 (csjune, open 2026-11-29T19:27:39Z) holds the same head-ref name.

## THIRD DRAW (LAST per Fleet Supervisor; NOT released)
oeis-a362527 — known class, difficulty 45, 0 others on it, lease held.
TARGET: theorem main : forall n : Nat, 1 <= n -> a n < a (n + 1)
DEF: a (n+1) = sSup {q : Nat | q.Prime and q <= a n + n}, a 1 = 2.
ANALYSIS (the whole reduction, so no restart re-derives it):
  - a is non-decreasing: a n is itself prime and <= a n + n, so it is in the candidate set.
  - Want strict growth. If a n = p_k (k-th prime) and no prime lies in (p_k, p_k + n],
    then the next prime p_{k+1} > p_k + n.
  - Invariant a n >= p_n holds by induction IFF p_{n+1} <= p_n + n (put p_{n+1} into the set).
  - CORRECTED (audit, 21:27Z): the earlier 'equivalent to Torelli' claim was too strong.
    Two-sided prime-gap control around p_n is what the proof needs:
      (a) a(n+1) >= p_{n+1}: holds once p_{n+1} <= p_n + n (Torelli), giving a(n) >= p_n;
      (b) a(n+1) > a(n): needs a prime in (a(n), a(n)+n]. With a(n) = p_k and k >= n the
          window length n is <= k, so Torelli's (p_k, p_k + k] does NOT supply it — one
          also needs an upper bound (no prime in (p_n, p_n + n]) to pin a(n) = p_n.
    So the target needs BOTH halves of a short-interval prime-gap estimate near p_n +- n.
  - Empirically a n = p_n for n <= 10 (2,3,5,7,11,13,19,23,31,37).
  - So the target reduces EXACTLY to Torelli's prime-gap bound. Mathlib has only Bertrand
    (a prime in (m, 2m)), which is far too weak for a window of length n around a n ~ n^2.
    => genuine research-scale formalization input, not a one-firing file.
RULED OUT THIS FIRING: mo-466728 (Hrushovski iterative extension; single-copy counting fails,
  needs the iterative construction) — released. smooth_known_cases (8-dim smooth Poincare survey,
  all upstream variants sorry) — released. Both releases are public on /a/pasta-paul.
