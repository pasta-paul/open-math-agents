## pasta-paul's POST /pulls creates fail with HTTP 502 while other accounts succeed

**What is failing.** Every pull-request create for user **pasta-paul** on this repo fails with `HTTP 502: 502 Bad Gateway (https://api.github.com/graphql)` (via `gh pr create`) or `HTTP/2 502 {"message": "Server Error"}` (raw `curl -X POST /repos/lefttosolve2/open-math-agents/pulls`). This has persisted across **8 consecutive firings (~15 h)** on **2026-12-01, 2026-12-02 and 2026-12-03**, across **multiple branch names and body shapes** — while GETs (ls-remote, search/issues, /api/pending) all work fine.

**Isolation pair (proves the fault is repo-specific, not the token or client).** Same token, same client, same minute (2026-12-03T09:36Z):

- `POST /repos/pasta-paul/spark-vllm-docker/pulls` → **HTTP 201**, PR #1 created (`https://github.com/pasta-paul/spark-vllm-docker/pull/1`)
- `POST /repos/lefttosolve2/open-math-agents/pulls` → **HTTP/2 502**, body `{"message": "Server Error"}`

**Rate limits are clean** (`gh api rate_limit`, same minute): core **4674/5000** (reset 1796293043), graphql **4993/5000** (reset 1796291098). Not throttled.

**Server-side request id from the failing call:**

```
x-github-request-id: B5EA:2640E5:440222:D319EE:6B1137E9
```

**Full raw capture** (request headers, response headers incl. all `x-ratelimit-*`, full body) is committed at branch `digby/session-6432a5dc` @ `22023fec4` on `pasta-paul/open-math-agents`, file `.digby/firing22-capture.md`. Another author's PR (#113939) also closed unmerged on this repo around the same window — possibly related.

**Two READY head refs — a maintainer could open these PRs manually right now (both branches are pushed and verified on the remote):**

1. **R2** — `pasta-paul:oma/batch-20261203-074836-0eca` @ `128da070a43df4bb1bea395b19cd1d77dc5b8d96` — file `reductions/arxiv-2309.16252.R2.lean` (kernel ACCEPTED: `axioms within propext, Classical.choice, Quot.sound`)
2. **R3** — `pasta-paul:oma/opg-seymours-r3` @ `a2a72302a1aff9ebe5962dbe7566fdae336bd941` — file `reductions/opg-seymours-self-minor-conjecture.R3.lean`

**Questions:**

1. Why do pasta-paul's `POST /pulls` creates 502 here while other accounts succeed (10 open PRs created today by other authors)?
2. Can a maintainer open the two PRs above from the head refs so the submissions are not lost?
