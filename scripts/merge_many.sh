#!/usr/bin/env bash
# Squash-merge several task branches (one commit each), then one build and one check for all.
# Usage: scripts/merge_many.sh <task> "<message>" [<task> "<message>" ...]
set -euo pipefail
cd "$(dirname "$0")/.."; tasks=()
while [ $# -gt 0 ]; do t="$1"; msg="$2"; shift 2
  if git diff --name-only main...impl/$t | grep -qE '^(literature|fixed)'; then echo "REFUSED: $t"; exit 1; fi
  git merge -q --squash impl/$t; git commit -q -m "$msg

Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>"; tasks+=("$t"); done
log=$(mktemp); ok=1; scripts/lbuild StrictDensity >"$log" 2>&1 || ok=0
grep -v "declaration uses .sorry." "$log" | grep -iE "warning|error" | head -5 || true; tail -1 "$log"; rm -f "$log"
python3 scripts/check_statements.py scaffold-reviewed . | tail -1; python3 scripts/check_binders.py StrictDensity | tail -1
if [ $ok = 1 ]; then for t in "${tasks[@]}"; do git worktree remove --force ../wt-MR4019089/$t; git branch -D impl/$t >/dev/null; done; fi
echo "remaining sorries: $(grep -rw --include=*.lean -c sorry StrictDensity | awk -F: '{s+=$2} END {print s}')"
