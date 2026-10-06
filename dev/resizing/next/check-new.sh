#!/bin/sh
# Check NEW overlay modules (no counterpart in src/) directly against src/.
# Usage (from the worktree root): dev/resizing/next/check-new.sh Module.agda [timeout]
set -eu
ROOT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
export GHCRTS="-A64m -I0 -M8g"
cd "$ROOT_DIR/dev/resizing/next"
exec timeout "${2:-120}" "$ROOT_DIR/_build/outcrop-agda/bin/outcrop-agda" --no-libraries \
  --safe --cubical --guardedness --no-import-sorts -WnoUnsupportedIndexedMatch \
  -i . -i "$ROOT_DIR/src" -i "$ROOT_DIR/_build/dependencies/cubical-0.9" "$1"
