#!/bin/sh
# Typecheck one probe with the pinned Bedrock compiler. Usage: ./check.sh File.agda
# Book sources are read from the scratch copy of the pure-check tree used by the
# prior probes (code lines identical to src/ for Base, FOL and V at the time of
# the run; verified with dev/resizing/tiered-design/logs/code-compare.txt), so
# no interface is written into src/. The prior probes in ../predicative-probe
# (LocallySmall, Extract, Separation0) and ../internal-resizing (BoolSheaf,
# InternalResizing, SharpResizing, SharpPresentation, SharpConstructions) are
# on the path.
set -u
B=/Users/alsg/Agentic/Bedrock/.worktrees/resizing
S=${PROBE_SRC:-/private/tmp/claude-501/-Users-alsg-Agentic-Bedrock/e3e211ce-58c2-4580-aaf1-c074ce521f82/scratchpad/src}
export GHCRTS="-A64m -I0 -M8g"
exec timeout 900 "$B/_build/outcrop-agda/bin/outcrop-agda" --no-libraries --safe --cubical --guardedness \
  --no-import-sorts -WnoUnsupportedIndexedMatch \
  -i . -i "$B/dev/resizing/predicative-probe" -i "$B/dev/resizing/internal-resizing" \
  -i "$S" -i "$B/_build/dependencies/cubical-0.9" "$@"
