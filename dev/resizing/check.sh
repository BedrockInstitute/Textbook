#!/bin/sh
# Typecheck one module of the V𝔅 research development with the pinned Bedrock compiler.
# Usage: ./check.sh Module.agda   (run from this directory)
set -eu
B=/Users/alsg/Agentic/Bedrock/.worktrees/resizing
export GHCRTS="-A64m -I0 -M8g"
exec "$B/_build/outcrop-agda/bin/outcrop-agda" --no-libraries --safe --cubical --guardedness \
  --no-import-sorts -WnoUnsupportedIndexedMatch \
  -i . -i ../../src -i "$B/_build/dependencies/cubical-0.9" "$@"
