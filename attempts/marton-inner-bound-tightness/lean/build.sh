#!/bin/sh
# Compile the HLL reduction modules (not part of the lake package, not wired into CI).
#
# Usage (from anywhere):  sh attempts/marton-inner-bound-tightness/lean/build.sh
#
# Prerequisite: the repository's lake build cache contains InfoTheory.Bridge.MartonCoding and
# InfoTheory.Problems.{BroadcastChannel,MartonInnerBoundTightness}; if not, run
#   (cd lean && lake build InfoTheory.Bridge.MartonCoding)
# first. The modules are compiled in dependency order into $HLL_BUILD_DIR (default: ./.build
# next to this script, git-ignored); each `lean` run kernel-checks every declaration, and
# Reduction.lean ends with `#print axioms` for the three main theorems. A final leanchecker
# pass replays the declarations of all twelve modules through the kernel again.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$HERE/../../.." && pwd)
OUT=${HLL_BUILD_DIR:-$HERE/.build}
mkdir -p "$OUT/HLL"
cd "$REPO/lean"
modules="Blocking MartonGlue Channel Reduction LiftTools Lifting LiftBound LogBounds BaseTable BaseLaw BaseNumerics HLL42"
for m in $modules; do
  echo "== HLL.$m"
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$OUT lean -R $HERE -o $OUT/HLL/$m.olean -i $OUT/HLL/$m.ilean $HERE/HLL/$m.lean"
done
for m in $modules; do
  echo "== leanchecker HLL.$m"
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$OUT leanchecker HLL.$m"
done
echo "OK"
