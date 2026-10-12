#!/bin/sh
# Check research probes against the current book source.
#
# Usage, from the repository root, after `make typecheck` (which stages the
# source and its pure interfaces under _build/typecheck):
#
#   dev/findings/probes/check.sh AtomMap.agda [More.agda ...]
#
# The probes and a copy of the staged source go to the ignored directory
# _build/findings-check; nothing is written under src/ or dev/. One Agda
# process, --safe, the pinned compiler, the repository heap budget, a wall-clock
# limit per probe, and Agda's own exit code.
set -u
W=$(cd "$(dirname "$0")/../../.." && pwd)
P="$W/dev/findings/probes"
S="$W/_build/findings-check"
T="$W/_build/typecheck"
[ -d "$T/src" ] || { echo "run 'make typecheck' first ($T/src is missing)"; exit 97; }
[ $# -ge 1 ] || { echo "usage: $0 Probe.agda [...]"; exit 96; }
mkdir -p "$S/probe" "$S/_build"
rsync -a --delete "$T/src/" "$S/src/"
rsync -a "$T/_build/" "$S/_build/"
cp "$T/bedrock.agda-lib" "$S/"
rsync -a --delete --include='*.agda' --exclude='*' "$P/" "$S/probe/"
rc_all=0
for probe in "$@"; do
  n=$(ps -axo comm | grep -cE '(install/bin/agda|outcrop-agda)$')
  if [ "$n" -ge 2 ]; then echo "agda busy ($n processes); stop"; exit 99; fi
  start=$(date +%s)
  (cd "$S" && AGDA_DIR="$W/_build/agda-home" GHCRTS="-A64m -I0 -M8g" timeout 600 \
    "$W/_build/outcrop-agda/bin/outcrop-agda" --no-libraries --safe --cubical --guardedness \
    --no-import-sorts -WnoUnsupportedIndexedMatch \
    -i "$S/src" -i "$S/probe" -i "$W/_build/dependencies/cubical-0.9" "probe/$(basename "$probe")")
  rc=$?
  echo "$(basename "$probe"): exit=$rc seconds=$(( $(date +%s) - start ))"
  [ "$rc" -eq 0 ] || rc_all=$rc
done
exit $rc_all
