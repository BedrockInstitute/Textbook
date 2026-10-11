#!/bin/bash
# usage: dev/resizing/stage3/batch-commit.sh Bnn "short description"
# Run from the worktree root. Checks code identity and lint-prose, commits the
# batch's files with its status and reports, and marks the batch done.
set -u
D=dev/resizing/stage3
read -r -a FILES <<< "$(grep "^$1 " $D/batch-files.txt | cut -d' ' -f2-)"
.venv/bin/python $D/codeid.py "${FILES[@]}" || { echo "CODE CHANGED: abort"; exit 1; }
for f in "${FILES[@]}"; do .venv/bin/python scripts/gate/lint-prose.py --check "$f" >/dev/null 2>&1 || { echo "lint-prose FAIL $f"; exit 1; }; done
sed -i '' "s/^$1 .*/$1 done/" $D/batch-status.txt
git add "${FILES[@]}" $D/batch-status.txt $D/reports && git commit -q -m "Prose batch $1: $2

Trilingual exposition for: $(printf '%s ' "${FILES[@]}" | sed 's#src/##g; s#\.lagda\.md##g; s#/#.#g')
Agda code lines are unchanged (checked against HEAD).

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01K2Z6nqKrGahsMErWEEDMvU" || { echo "COMMIT FAILED (hook)"; sed -i '' "s/^$1 done/$1 running/" $D/batch-status.txt; exit 1; }
git log --oneline -1
