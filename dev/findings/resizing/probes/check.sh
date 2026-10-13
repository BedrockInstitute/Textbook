#!/bin/sh
# Check the resizing probes against the current book source.
#
# Usage, from the repository root, after `make typecheck` (which stages the
# source and its pure interfaces under _build/typecheck):
#
#   dev/findings/resizing/probes/check.sh AtomMap.agda [Fail-GlueBig.agda ...]
#   dev/findings/resizing/probes/check.sh prototypes/vb/Everything.agda
#
# Arguments are paths relative to this directory. A probe in a subdirectory is
# checked with that subdirectory on the include path as well, so its module
# name is its basename. A probe whose second line is exactly `-- EXPECT: fail`
# is expected to be rejected by the compiler with a type or universe error: it
# passes when Agda exits with 42, and the expected message is quoted in the
# probe's header. `forcing/` holds probes that need another branch; it is never
# staged.
#
# The probes and a copy of the staged source go to the ignored directory
# _build/findings-check/resizing; nothing is written under src/ or dev/. One
# Agda process, --safe, the pinned compiler, the repository heap budget, a
# wall-clock limit of 300 s per probe, and Agda's own exit code. Each run's
# output is kept in _build/findings-check/resizing/log/. The runner refuses to
# start while two Agda processes run on the machine.
set -u
W=$(cd "$(dirname "$0")/../../../.." && pwd)
P="$W/dev/findings/resizing/probes"
S="$W/_build/findings-check/resizing"
T="$W/_build/typecheck"
[ -d "$T/src" ] || { echo "run 'make typecheck' first ($T/src is missing)"; exit 97; }
[ $# -ge 1 ] || { echo "usage: $0 Probe.agda [...]"; exit 96; }
mkdir -p "$S/probe" "$S/_build" "$S/log"
rsync -a --delete "$T/src/" "$S/src/"
rsync -a "$T/_build/" "$S/_build/"
cp "$T/bedrock.agda-lib" "$S/"
rsync -a --delete --exclude='forcing/' --include='*/' --include='*.agda' --exclude='*' "$P/" "$S/probe/"
rc_all=0
for probe in "$@"; do
  [ -f "$P/$probe" ] || { echo "$probe: no such probe"; rc_all=1; continue; }
  n=$(ps -axo comm | grep -cE '(install/bin/agda|outcrop-agda)$')
  if [ "$n" -ge 2 ]; then echo "agda busy ($n processes); stop"; exit 99; fi
  dir=$(dirname "$probe")
  inc="-i $S/probe"
  [ "$dir" != "." ] && inc="$inc -i $S/probe/$dir"
  expect=0
  [ "$(sed -n 2p "$P/$probe")" = "-- EXPECT: fail" ] && expect=42
  log="$S/log/$(echo "$probe" | tr '/' '_').log"
  start=$(date +%s)
  (cd "$S" && AGDA_DIR="$W/_build/agda-home" GHCRTS="-A64m -I0 -M8g" timeout 300 \
    "$W/_build/outcrop-agda/bin/outcrop-agda" --no-libraries --safe --cubical --guardedness \
    --no-import-sorts -WnoUnsupportedIndexedMatch \
    -i "$S/src" $inc -i "$W/_build/dependencies/cubical-0.9" "probe/$probe") > "$log" 2>&1
  rc=$?
  secs=$(( $(date +%s) - start ))
  if [ "$rc" -eq "$expect" ]; then
    if [ "$expect" -eq 0 ]; then echo "$probe: exit=$rc seconds=$secs"
    else echo "$probe: exit=$rc seconds=$secs (expected failure)"; fi
  else
    echo "$probe: exit=$rc seconds=$secs (expected $expect); log: $log"
    tail -n 5 "$log"
    rc_all=1
  fi
done
exit $rc_all
