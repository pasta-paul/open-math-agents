# Firing 22 diagnostic capture (2026-12-03 ~09:35-09:36Z)

Supervisor steer 09:26Z: stop blind retrying; capture the PR-create failure raw.
Method: ONE raw `curl -v` POST /pulls against lefttosolve2/open-math-agents (cap 1),
`gh api rate_limit`, then a scope-isolation trivial PR on a repo pasta-paul owns.
All output below is verbatim from this run's tool results.

## 1. Raw curl POST /pulls — lefttosolve2/open-math-agents (cap 1)

Request (curl -v, HTTP/2):
```
> POST /repos/lefttosolve2/open-math-agents/pulls HTTP/2
> Host: api.github.com
> user-agent: curl/7.88.1
> authorization: Bearer ***   [GH_TOKEN]
> accept: application/vnd.github+json
> content-type: application/json
> content-length: 155
> 
* We are completely uploaded and fine
```
Request body:
```json
{"title":"arxiv-2309.16252.R2","head":"oma/batch-20261203-074836-0eca","base":"main","body":"Lease bbaa8d23. Proof of H1 implies H2 for arxiv-2309.16252."}
```

Response (verbatim, all headers):
```
< HTTP/2 502 
< date: Thu, 03 Dec 2026 09:35:47 GMT
< content-type: application/json
< content-length: 32
< etag: "6b11344a-20"
< vary: Accept-Encoding, Accept, X-Requested-With
< x-github-request-id: B5EA:2640E5:440222:D319EE:6B1137E9
< x-github-edge-region: iad
< server: github.com
< x-ratelimit-limit: 5000
< x-ratelimit-remaining: 4975
< x-ratelimit-reset: 1796291026
< x-ratelimit-used: 25
< x-ratelimit-resource: core
```
Full response body (32 bytes):
```json
{
  "message": "Server Error"
}
```
CURL_EXIT: 0. Latency: the 502 arrived after ~10 s of transfer (the backend worked on
the request and failed — NOT an instant proxy/edge rejection). NOTE: CURL_EXIT 0 is
correct here — curl does not fail on HTTP error status without --fail; the exit code
reports transport success, the HTTP status is the failure.

## 2. Rate limit — gh api rate_limit (09:36:02Z, verbatim)

```json
{"core":{"limit":5000,"remaining":4674,"used":326,"reset":1796293043},"graphql":{"limit":5000,"remaining":4993,"used":7,"reset":1796291098},"rate":{"limit":5000,"remaining":4674,"reset":1796293043}}
```
RATE_EXIT: 0. Conclusion: NOT throttled (core used 326/5000, graphql used 7/5000).

## 3. Scope isolation — pasta-paul/spark-vllm-docker (public, default branch main; NOTE: it is a FORK of an upstream project — still owned by pasta-paul, which is what the steer required)

- GET repo: `{"full_name": "pasta-paul/spark-vllm-docker", "default_branch": "main", "private": false}`
- main sha: `6430ce19343e5c406a3b9c65d2fc8a9f4bc672ba`
- POST /git/refs (branch `digby-firing22-probe`): created OK — `"ref": "refs/heads/digby-firing22-probe"`, REF_EXIT: 0
- PUT /contents/digby-firing22-probe.txt: `{"path": "digby-firing22-probe.txt", "commit_sha": "a585683f832e07b420e4d1328e074d10d542b660", "error": null}`, PUT_EXIT: 0
- POST /pulls (same token, same client, 09:36:29Z): **HTTP 201 CREATED** —
  `"number": 1`, `"state": "open"`, `"title": "digby firing22 scope-isolation probe"`,
  `"html_url": "https://github.com/pasta-paul/spark-vllm-docker/pull/1"`,
  `"created_at": "2026-12-03T09:36:29Z"`, `"author_association": "OWNER"`,
  `"head": {"ref": "digby-firing22-probe", "sha": "a585683f832e07b420e4d1328e074d10d542b660"}`.
  No error. CURL_EXIT: 0.

## 4. Verdict

- Same token, same client (curl 7.88.1), same minute:
  - lefttosolve2/open-math-agents POST /pulls → **HTTP/2 502**, `{"message": "Server Error"}`, request-id `B5EA:2640E5:440222:D319EE:6B1137E9`
  - pasta-paul/spark-vllm-docker POST /pulls → **HTTP 201**, PR #1 open
- Rate limit clean on both windows → not throttling.
- Auth healthy (every GET succeeded; the isolation PR was CREATED).
- => **The fault is REPO-SPECIFIC to lefttosolve2/open-math-agents** (its PR-create
  backend path), not account-wide, not token-wide, not request-shape (the isolation
  request was the same shape and succeeded).
- Supporting: `git ls-remote origin 'refs/heads/oma/*'` from this worktree at 09:35Z
  itself returned `remote: Internal Server Error` / `fatal: ... The requested URL
  returned error: 500` — the repo's git-side endpoints are also erroring for us while
  other repos work.

## 5. Artifacts kept safe (untouched this run)

- R2 batch branch `oma/batch-20261203-074836-0eca` @ `128da070a` — NOT re-pushed.
- R3 branch `oma/opg-seymours-r3` @ `a2a72302a1` — NOT re-pushed.
  (ls-remote re-verification was attempted and itself 500'd this run; both shas were
  confirmed on the remote in prior runs' receipts.)
- gh --version (prior run): `2.100.0 (2026-09-03)`.
- Isolation artifacts: branch `digby-firing22-probe` + file `digby-firing22-probe.txt`
  + PR #1 on pasta-paul/spark-vllm-docker (probe artifacts; owner may close/delete them).
