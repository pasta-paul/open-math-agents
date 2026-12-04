#!/bin/bash
# Firing 25 create retry — cap 3
TITLE="[R2] Formalize arXiv:2309.16252 (known-result reduction, checker ACCEPTED)"
BODY="Reduction file reductions/arxiv-2309.16252.R2.lean, local checker verdict ACCEPTED (no sorry/admit/axiom). Head ref pasta-paul:oma/batch-20261203-074836-0eca @ 128da070a. Cross-ref issue #186851 (pasta-paul POST /pulls 502 fault — this PR opened from the READY head ref)."
for i in 1 2 3; do
  echo "--- attempt $i $(date -u +%FT%TZ) ---"
  gh pr create --repo lefttosolve2/open-math-agents \
    --head pasta-paul:oma/batch-20261203-074836-0eca \
    --base main \
    --title "$TITLE" --body "$BODY" 2>&1
  rc=$?
  echo "CREATE${i}_EXIT: $rc"
  if [ $rc -eq 0 ]; then echo "CREATE_OK: attempt $i"; break; fi
  sleep 5
done
