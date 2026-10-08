#!/bin/sh
# Typecheck one probe with the pinned Bedrock compiler. Usage: ./check.sh File.agda
# Sources of the book are read from a scratch copy of the staged pure-check tree
# so that no interface is written outside the probe directory and the scratchpad.
set -u
B=/Users/alsg/Agentic/Bedrock/.worktrees/resizing
S=${PROBE_SRC:-/private/tmp/claude-501/-Users-alsg-Agentic-Bedrock/e3e211ce-58c2-4580-aaf1-c074ce521f82/scratchpad/src}
export GHCRTS="-A64m -I0 -M8g"
exec timeout 900 "$B/_build/outcrop-agda/bin/outcrop-agda" --no-libraries --safe --cubical --guardedness \
  --no-import-sorts -WnoUnsupportedIndexedMatch \
  -i . -i "$S" -i "$B/_build/dependencies/cubical-0.9" "$@"
