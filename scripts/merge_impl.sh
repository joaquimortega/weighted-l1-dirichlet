#!/usr/bin/env bash
# Squash-merge a task branch into main after checks.
# Usage: scripts/merge_impl.sh <task-name> "<commit message>" [branch-prefix]
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"; cd "$root"
t="$1"; msg="$2"; prefix="${3:-impl}"
echo "== files changed:"; git diff --stat main...$prefix/$t | tail -n +1
if git diff --name-only main...$prefix/$t | grep -qE '^(literature|fixed|wt)/'; then echo "REFUSED: branch touches literature/fixed/wt"; exit 1; fi
git merge -q --squash $prefix/$t
git commit -q -m "$msg

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>"
lake build WeightedL1 2>&1 | grep -v "declaration uses .sorry." | grep -iE "warning|error" | head -5 || true
lake build WeightedL1 2>&1 | tail -1
if git rev-parse -q --verify scaffold-reviewed >/dev/null; then python3 scripts/check_statements.py scaffold-reviewed . | tail -1; fi
git worktree remove --force wt/$t && git branch -D $prefix/$t >/dev/null
echo "remaining sorries: $(grep -r --include=*.lean -c sorry WeightedL1 | awk -F: '{s+=$2} END {print s}')"
