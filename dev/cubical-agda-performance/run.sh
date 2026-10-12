#!/bin/sh
# Check and time the examples of the Cubical Agda performance handbook.
#
# Usage, from any directory:
#
#   dev/cubical-agda-performance/run.sh [options] TARGET...
#
# A TARGET is an example path relative to this directory
# (Examples/S/S1Bad.agda), a rule ID (S-1, which runs every example of that
# rule in name order), or a part letter (S, which runs the whole part).
#
# Options:
#   --size N      replace the definition `size = <digits>` in each target with N
#                 (only in the staged copy; the sources are never edited)
#   --profile K   pass --profile=K to Agda (definitions, internal, modules ...;
#                 Agda refuses some combinations, so give one kind per run);
#                 the profile is in the log, and the timing includes its overhead
#   --timeout S   wall-clock limit per example in seconds (default and maximum 180)
#   --warm        keep the target's interface (default: remove it, so that the
#                 target is checked cold with its dependencies warm)
#
# An example whose second line is exactly `-- EXPECT: fail` shows a form that
# Agda rejects; it passes when Agda exits with 42 (a type error), and the
# expected message is quoted in its header.
#
# Every run uses one Agda process at a time, the pinned compiler
# _build/outcrop-agda/bin/outcrop-agda, GHCRTS="-A64m -I0 -M8g", `timeout`, and
# Agda's own exit code. The runner waits while two or more Agda processes run on
# the machine. Nothing is written outside _build/perf-examples/: the examples
# are copied to _build/perf-examples/project/, whose interfaces live in
# _build/perf-examples/project/_build/; the cubical library is a copy-on-write
# clone in _build/perf-examples/cubical-0.9/ with its own AGDA_DIR, so the
# repository's interfaces and the shared dependency cache are never written.
#
# Before the targets, the runner checks Examples/Floor.agda cold: it imports
# everything the examples import, so its time is the floor of this session.
# Output: one line per target (exit code, wall seconds, peak RSS in MB) on
# standard output, appended with a timestamp to _build/perf-examples/results.tsv.
# Logs: _build/perf-examples/log/.
set -u
H=$(cd "$(dirname "$0")" && pwd)
W=$(cd "$H/../.." && pwd)
B="$W/_build/perf-examples"
AGDA="$W/_build/outcrop-agda/bin/outcrop-agda"
DEP="$W/_build/dependencies/cubical-0.9"
size=""; profile=""; limit=180; warm=0
while [ $# -gt 0 ]; do
  case "$1" in
    --size) size="$2"; shift 2 ;;
    --profile) profile="--profile=$2"; shift 2 ;;
    --timeout) limit="$2"; shift 2 ;;
    --warm) warm=1; shift ;;
    -*) echo "unknown option $1"; exit 96 ;;
    *) break ;;
  esac
done
[ $# -ge 1 ] || { sed -n '2,24p' "$0" | sed 's/^# \{0,1\}//'; exit 96; }
[ "$limit" -le 180 ] 2>/dev/null || { echo "--timeout must be at most 180"; exit 96; }
[ -x "$AGDA" ] || { echo "missing $AGDA; run 'make bootstrap'"; exit 97; }
[ -d "$DEP" ] || { echo "missing $DEP; run 'make bootstrap'"; exit 97; }

# Stage the library clone, the library registry and the examples.
mkdir -p "$B/log" "$B/agda-home"
[ -d "$B/cubical-0.9" ] || cp -cR "$DEP" "$B/cubical-0.9" 2>/dev/null || cp -R "$DEP" "$B/cubical-0.9"
echo "$B/cubical-0.9/cubical.agda-lib" > "$B/agda-home/libraries"
mkdir -p "$B/project"
rsync -a --delete --exclude='_build/' --include='*/' --include='*.agda' \
  --include='examples.agda-lib' --exclude='*' "$H/" "$B/project/"

# Expand rule IDs and part letters into example paths.
targets=""
for t in "$@"; do
  case "$t" in
    *.agda) targets="$targets $t" ;;
    [A-Z]-[0-9]*)
      p=${t%%-*}; n=${t#*-}
      for f in $(cd "$H" && ls Examples/$p/$p${n}[A-Z]*.agda 2>/dev/null | sort); do
        targets="$targets $f"; done ;;
    [A-Z])
      for f in $(cd "$H" && ls Examples/$t/*.agda 2>/dev/null | sort -V); do
        targets="$targets $f"; done ;;
    *) echo "unknown target $t"; exit 96 ;;
  esac
done
[ -n "$targets" ] || { echo "no examples match $*"; exit 96; }

wait_for_slot() {
  while :; do
    n=$(ps -axo comm | grep -cE '(^|/)(agda|outcrop-agda)$')
    [ "$n" -lt 2 ] && return 0
    echo "waiting: $n Agda processes running" >&2
    sleep 15
  done
}

# check FILE LABEL: check one module cold, print and record the result.
check() {
  f="$1"; label="$2"
  iface="$B/project/_build/2.8.0/agda/${f%.agda}.agdai"
  [ "$warm" -eq 1 ] || rm -f "$iface"
  log="$B/log/$(echo "$label" | tr '/' '_').log"
  wait_for_slot
  (cd "$B/project" && AGDA_DIR="$B/agda-home" GHCRTS="-A64m -I0 -M8g" \
    /usr/bin/time -l timeout "$limit" "$AGDA" $profile "$f") > "$log" 2>&1
  rc=$?
  expect=0
  [ "$(sed -n 2p "$B/project/$f")" = "-- EXPECT: fail" ] && expect=42
  secs=$(awk '$2 == "real" { print $1 }' "$log" | tail -n 1)
  rss=$(awk '/maximum resident set size/ { printf "%.0f", $1 / 1048576 }' "$log" | tail -n 1)
  line="$label	size=${size:-default}	exit=$rc	seconds=${secs:-?}	rss_mb=${rss:-?}"
  [ "$expect" -eq 42 ] && line="$line	expect=42"
  echo "$line"
  printf '%s\t%s\n' "$(date '+%Y-%m-%dT%H:%M:%S')" "$line" >> "$B/results.tsv"
  [ "$rc" -eq "$expect" ] && return 0
  grep -v -E '^ +[0-9]+ +' "$log" | tail -n 8 >&2
  return 1
}

check Examples/Floor.agda floor || exit 1
rc_all=0
for f in $targets; do
  [ -f "$H/$f" ] || { echo "$f: no such example"; rc_all=1; continue; }
  if [ -n "$size" ]; then
    grep -qE '^size = [0-9]+' "$B/project/$f" || { echo "$f: has no size parameter"; rc_all=1; continue; }
    sed -i '' -E "s/^size = [0-9]+/size = $size/" "$B/project/$f"
  fi
  check "$f" "$f" || rc_all=1
done
exit "$rc_all"
