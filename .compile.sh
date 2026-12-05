#!/usr/bin/env bash
# Fast compile loop for the proof file: copy it into the FC checkout as a submission and compile.
set -u
FC=/app/coding-workspaces/worktrees/6432a5dc-2230-49d4-8535-48715194b14d/.oma/formal-conjectures
cp /tmp/mo-wt/proofs/mo-240116.lean "$FC/OMASubmission_dev.lean"
cd "$FC"
timeout 1800 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false OMASubmission_dev.lean 2>&1 | grep -E 'error|warning' | head -30
RC=${PIPESTATUS[0]}
echo "RC=$RC"
