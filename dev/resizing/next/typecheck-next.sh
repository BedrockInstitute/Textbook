#!/bin/sh
# Overlay typecheck for the categorical refactor (handbook T-12, T-1).
# Stages src/ plus the overlay dev/resizing/next/ into ONE root (_build/next/src);
# an overlay module replaces the staged module of the same path, whatever its
# extension, so no module name ever appears twice on the include path.
# Usage (from the worktree root): dev/resizing/next/typecheck-next.sh [Root.agda] [timeout-seconds]
# NEXT_STAGE=<dir> selects a private staging root, so two checks never share one.
set -eu
ROOT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
NEXT="$ROOT_DIR/dev/resizing/next"
STAGE=${NEXT_STAGE:-"$ROOT_DIR/_build/next/src"}
TARGET=${1:-Frontier.agda}
LIMIT=${2:-420}
mkdir -p "$STAGE"
rsync -a --delete --exclude '*.agdai' "$ROOT_DIR/src/" "$STAGE/"
cd "$NEXT"
find . \( -name '*.agda' -o -name '*.lagda.md' \) -not -path './_*' | while read -r f; do
  rel=${f#./}
  base=${rel%.lagda.md}; base=${base%.agda}
  rm -f "$STAGE/$base.agda" "$STAGE/$base.lagda.md"
  mkdir -p "$STAGE/$(dirname "$rel")"
  cp -p "$f" "$STAGE/$rel"
done
export GHCRTS="-A64m -I0 -M8g"
cd "$STAGE"
exec timeout "$LIMIT" "$ROOT_DIR/_build/outcrop-agda/bin/outcrop-agda" --no-libraries \
  --safe --cubical --guardedness --no-import-sorts -WnoUnsupportedIndexedMatch \
  -i "$STAGE" -i "$ROOT_DIR/_build/dependencies/cubical-0.9" "$TARGET"
