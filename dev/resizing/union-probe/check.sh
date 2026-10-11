#!/bin/sh
# Typecheck one union probe with the pinned Bedrock compiler.
# Usage (from this directory): ./check.sh File.agda
# Book sources: a stable `git archive HEAD src` copy in the scratchpad (commit
# recorded in logs/summary.txt), so the live src/ under concurrent refactoring
# is never read and no interface is written into src/. The prior probes
# (predicative-probe, internal-resizing, tiered-design) are read from scratch
# copies of their .agda files for the same reason.
set -u
B=/Users/alsg/Agentic/Bedrock/.worktrees/resizing
U=${UNION_SCRATCH:-/private/tmp/claude-501/-Users-alsg-Agentic-Bedrock/e3e211ce-58c2-4580-aaf1-c074ce521f82/scratchpad/union}
while [ $(( $(pgrep -x agda | wc -l) + $(pgrep -x outcrop-agda | wc -l) )) -ge 2 ]; do sleep 20; done
export GHCRTS="-A64m -I0 -M8g"
exec timeout 900 "$B/_build/outcrop-agda/bin/outcrop-agda" --no-libraries --safe --cubical --guardedness \
  --no-import-sorts -WnoUnsupportedIndexedMatch \
  -i . -i "$U/prior/predicative-probe" -i "$U/prior/internal-resizing" -i "$U/prior/tiered-design" \
  -i "$U/src" -i "$B/_build/dependencies/cubical-0.9" "$@"
