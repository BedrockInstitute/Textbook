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
#   --repeat N    run the targets N times, alternating the order (odd rounds as
#                 given, even rounds reversed), and print each target's median,
#                 minimum, maximum and spread
#   --gut NAME    in the staged copy, replace the body of every clause of the
#                 definition NAME by a hole `?`, and expect exit 42 with Agda's
#                 "Unsolved interaction metas" message (a gut test or a frame
#                 floor); the sources stay hole-free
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
# Output: one line per run (exit code, wall seconds, peak RSS in MB) on standard
# output, appended to _build/perf-examples/results.tsv with a timestamp, the
# GHCRTS value and the number of Agda processes that were running when it
# started. Logs: _build/perf-examples/log/. Two `/usr/bin/time -l` reports end
# each log: the first wraps Agda alone (its counters, such as instructions
# retired, are Agda's), the second wraps `timeout` and survives a timeout; the
# recorded seconds and RSS come from the second.
set -u
H=$(cd "$(dirname "$0")" && pwd)
W=$(cd "$H/../.." && pwd)
B="$W/_build/perf-examples"
AGDA="$W/_build/outcrop-agda/bin/outcrop-agda"
DEP="$W/_build/dependencies/cubical-0.9"
RTS="-A64m -I0 -M8g"
size=""; profile=""; limit=180; warm=0; repeat=1; gut=""
while [ $# -gt 0 ]; do
  case "$1" in
    --size) size="$2"; shift 2 ;;
    --profile) profile="--profile=$2"; shift 2 ;;
    --timeout) limit="$2"; shift 2 ;;
    --warm) warm=1; shift ;;
    --repeat) repeat="$2"; shift 2 ;;
    --gut) gut="$2"; shift 2 ;;
    -*) echo "unknown option $1"; exit 96 ;;
    *) break ;;
  esac
done
[ $# -ge 1 ] || { sed -n '2,31p' "$0" | sed 's/^# \{0,1\}//'; exit 96; }
[ "$limit" -le 180 ] 2>/dev/null || { echo "--timeout must be at most 180"; exit 96; }
[ "$repeat" -ge 1 ] 2>/dev/null || { echo "--repeat must be a positive number"; exit 96; }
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

agda_count() { ps -axo comm | grep -cE '(^|/)(agda|outcrop-agda)$'; }

wait_for_slot() {
  while :; do
    n=$(agda_count)
    [ "$n" -lt 2 ] && return 0
    echo "waiting: $n Agda processes running" >&2
    sleep 15
  done
}

# gut_copy FILE NAME: in the staged FILE, replace the right-hand side of every
# clause of NAME by `?` and drop the clause's continuation lines (its body and
# `where` block). Fails when no clause of NAME is found.
gut_copy() {
  LC_ALL=C awk -v name="$2" '
    function ind(s) { match(s, /^ */); return RLENGTH }
    skip && $0 ~ /^ *$/ { print; next }
    skip && ind($0) > base { next }
    { skip = 0 }
    {
      i = ind($0); rest = substr($0, i + 1); k = length(name)
      after = substr(rest, k + 1, 2)
      if (substr(rest, 1, k) == name && (length(rest) == k || substr(after, 1, 1) == " ") \
          && after != " :") {
        e = index(rest, " = ")
        if (e == 0 && rest ~ / =$/) e = length(rest) - 1
        if (e > 0) {
          print substr($0, 1, i) substr(rest, 1, e + 1) " ?"
          skip = 1; base = i; found++; next
        }
      }
      print
    }
    END { exit found ? 0 : 1 }' "$1" > "$1.gut" && mv "$1.gut" "$1"
}

# check FILE LABEL [ROUND]: check one module cold, print and record the result.
check() {
  f="$1"; label="$2"; round="${3:-}"
  iface="$B/project/_build/2.8.0/agda/${f%.agda}.agdai"
  [ "$warm" -eq 1 ] || rm -f "$iface"
  log="$B/log/$(echo "$label" | tr '/' '_').log"
  wait_for_slot
  procs=$(agda_count)
  (cd "$B/project" && AGDA_DIR="$B/agda-home" GHCRTS="$RTS" \
    /usr/bin/time -l timeout "$limit" /usr/bin/time -l "$AGDA" $profile "$f") > "$log" 2>&1
  rc=$?
  expect=0
  [ "$(sed -n 2p "$B/project/$f")" = "-- EXPECT: fail" ] && expect=42
  [ -n "$gut" ] && [ "$label" != floor ] && expect=42
  secs=$(awk '$2 == "real" { print $1 }' "$log" | tail -n 1)
  rss=$(awk '/maximum resident set size/ { printf "%.0f\n", $1 / 1048576 }' "$log" | tail -n 1)
  line="$label	size=${size:-default}	exit=$rc	seconds=${secs:-?}	rss_mb=${rss:-?}"
  [ -n "$gut" ] && [ "$label" != floor ] && line="$line	gut=$gut"
  [ "$expect" -eq 42 ] && line="$line	expect=42"
  [ -n "$round" ] && line="$line	round=$round"
  echo "$line"
  printf '%s\t%s\tghcrts=%s\tagda_procs=%s\n' "$(date '+%Y-%m-%dT%H:%M:%S')" "$line" \
    "$RTS" "$procs" >> "$B/results.tsv"
  [ -n "$round" ] && printf '%s\t%s\n' "$label" "${secs:-?}" >> "$B/repeat.tmp"
  ok=0; [ "$rc" -eq "$expect" ] && ok=1
  # A gutted run must fail on the hole, not on another error.
  if [ "$ok" -eq 1 ] && [ -n "$gut" ] && [ "$label" != floor ]; then
    grep -q 'Unsolved interaction metas' "$log" || { ok=0; echo "$label: exit 42 without the hole message" >&2; }
  fi
  [ "$ok" -eq 1 ] && return 0
  grep -v -E '^ +[0-9]+ +' "$log" | tail -n 8 >&2
  return 1
}

check Examples/Floor.agda floor || exit 1

# Prepare the staged copies once.
rc_all=0; ready=""
for f in $targets; do
  [ -f "$H/$f" ] || { echo "$f: no such example"; rc_all=1; continue; }
  if [ -n "$size" ]; then
    grep -qE '^size = [0-9]+' "$B/project/$f" || { echo "$f: has no size parameter"; rc_all=1; continue; }
    sed -i '' -E "s/^size = [0-9]+/size = $size/" "$B/project/$f"
  fi
  if [ -n "$gut" ]; then
    [ "$(sed -n 2p "$B/project/$f")" = "-- EXPECT: fail" ] && { echo "$f: --gut needs a module that compiles"; rc_all=1; continue; }
    gut_copy "$B/project/$f" "$gut" || { echo "$f: no clause of $gut"; rc_all=1; continue; }
  fi
  ready="$ready $f"
done

if [ "$repeat" -eq 1 ]; then
  for f in $ready; do check "$f" "$f" || rc_all=1; done
  exit "$rc_all"
fi

# Repeated, order-reversed series.
reversed=""; for f in $ready; do reversed="$f $reversed"; done
rm -f "$B/repeat.tmp"
r=1
while [ "$r" -le "$repeat" ]; do
  if [ $((r % 2)) -eq 1 ]; then order=$ready; else order=$reversed; fi
  for f in $order; do check "$f" "$f" "$r" || rc_all=1; done
  r=$((r + 1))
done
for f in $ready; do
  s=$(awk -F '\t' -v f="$f" '$1 == f && $2 != "?" { print $2 }' "$B/repeat.tmp" | sort -n | awk -v f="$f" '
    { v[NR] = $1 }
    END {
      if (NR == 0) { print "summary\t" f "\truns=0"; exit }
      med = (NR % 2) ? v[(NR + 1) / 2] : (v[NR / 2] + v[NR / 2 + 1]) / 2
      printf "summary\t%s\truns=%d\tmedian=%.2f\tmin=%.2f\tmax=%.2f\tspread=%.1f%%\n",
        f, NR, med, v[1], v[NR], (med > 0 ? 100 * (v[NR] - v[1]) / med : 0)
    }')
  echo "$s"
  printf '%s\t%s\n' "$(date '+%Y-%m-%dT%H:%M:%S')" "$s" >> "$B/results.tsv"
done
rm -f "$B/repeat.tmp"
exit "$rc_all"
