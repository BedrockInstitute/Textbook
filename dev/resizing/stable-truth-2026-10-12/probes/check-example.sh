#!/bin/sh
# Probe runner: one Agda process, --safe, pinned compiler, interfaces under S/_build only.
W=<repository worktree>
S=<probe directory with copied src/ and probe/>
n=$(ps -axo comm | grep -cE '(install/bin/agda|outcrop-agda)$')
if [ "$n" -ge 2 ]; then echo "agda busy ($n processes)"; exit 99; fi
cd "$S" || exit 98
start=$(date +%s)
AGDA_DIR="$W/_build/agda-home" GHCRTS="-A64m -I0 -M8g" timeout 600 \
  "$W/_build/outcrop-agda/bin/outcrop-agda" --no-libraries --safe --cubical --guardedness \
  --no-import-sorts -WnoUnsupportedIndexedMatch \
  -i "$S/src" -i "$S/probe" -i "$W/_build/dependencies/cubical-0.9" "$@"
rc=$?
end=$(date +%s)
echo "exit=$rc seconds=$((end-start))"
exit $rc
