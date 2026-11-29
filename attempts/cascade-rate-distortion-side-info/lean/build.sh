#!/bin/sh
# Compile the cascade-disproof reduction modules (not part of the lake package, not wired into CI).
#
# Usage (from anywhere):  sh attempts/cascade-rate-distortion-side-info/lean/build.sh
#
# Prerequisite: the repository's lake build cache contains
# InfoTheory.Known.Certificates.CascadeRateDistortionSideInfo (part of the default target).
# The modules are compiled in dependency order into $CASCADE_BUILD_DIR (default: ./.build next to
# this script, git-ignored); each `lean` run kernel-checks every declaration, and each module ends
# with `#print axioms` for its main theorems. A final leanchecker pass replays the declarations of
# all modules through the kernel again.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$HERE/../../.." && pwd)
OUT=${CASCADE_BUILD_DIR:-$HERE/.build}
MODULES=${CASCADE_MODULES:-"Glue Pullback Reduction Eta"}
mkdir -p "$OUT/Cascade"
cd "$REPO/lean"
CHECK=""
for m in $MODULES; do
  echo "== Cascade.$m"
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$OUT lean -R $HERE -o $OUT/Cascade/$m.olean -i $OUT/Cascade/$m.ilean $HERE/Cascade/$m.lean"
  CHECK="$CHECK Cascade.$m"
done
echo "== leanchecker ($CHECK )"
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$OUT leanchecker $CHECK"
echo "OK"
