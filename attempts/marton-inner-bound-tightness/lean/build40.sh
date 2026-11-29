#!/bin/sh
# Compile the HLL40 scheme-K checker modules (outside the lake package; the computational part
# uses core Lean only). Usage, from anywhere:
#   sh attempts/marton-inner-bound-tightness/lean/build40.sh [Module ...]
# Default modules: Basic Tables Checker Models Boxes. Outputs go to $HLL_BUILD_DIR
# (default ./.build next to this script, git-ignored). Each `lean` run kernel-checks every
# declaration, so the reported time of a module containing `decide +kernel` proofs is
# (elaboration + kernel) time for those proofs.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$HERE/../../.." && pwd)
OUT=${HLL_BUILD_DIR:-$HERE/.build}
mkdir -p "$OUT/HLL40"
cd "$REPO/lean"
MODS=${*:-"Basic Tables Checker Models Boxes"}
for m in $MODS; do
  echo "== HLL40.$m"
  /usr/bin/time -p lake env sh -c "LEAN_PATH=\$LEAN_PATH:$OUT lean -R $HERE -o $OUT/HLL40/$m.olean -i $OUT/HLL40/$m.ilean $HERE/HLL40/$m.lean"
done
