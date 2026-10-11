#!/bin/sh
# Typecheck one probe with the pinned Bedrock compiler. Usage: ./check.sh File.agda
# Book sources are read from a scratch copy of the pure-check tree (code lines
# identical to src/ at the time of the run) so no interface is written into src/.
# The prior probes in ../predicative-probe (LocallySmall, Extract) are on the path.
set -u
B=/Users/alsg/Agentic/Bedrock/.worktrees/resizing
S=${PROBE_SRC:-/private/tmp/claude-501/-Users-alsg-Agentic-Bedrock/e3e211ce-58c2-4580-aaf1-c074ce521f82/scratchpad/src}
export GHCRTS="-A64m -I0 -M8g"
exec timeout 900 "$B/_build/outcrop-agda/bin/outcrop-agda" --no-libraries --safe --cubical --guardedness \
  --no-import-sorts -WnoUnsupportedIndexedMatch \
  -i . -i "$B/dev/resizing/predicative-probe" -i "$S" -i "$B/_build/dependencies/cubical-0.9" "$@"
