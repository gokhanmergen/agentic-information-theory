#!/usr/bin/env bash
# Compile the CESC modules in dependency order with the repository's Lean/Mathlib cache.
# Usage (from anywhere):  bash attempts/conditional-entropy-sharp-continuity/lean/build.sh
# Requires the lean/.lake build cache (Mathlib + InfoTheory.Problems.ConditionalEntropySharpContinuity).
# Oleans for the CESC modules go to ./.build (gitignored); CESC/Final.lean and CESC/Proof.lean end
# with `#print axioms`. Regenerate the Solutions file with: python3 -I mksol.py <this dir> <out.lean>
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$HERE/../../.." && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p "$HERE/.build/CESC"
cd "$REPO/lean"
for m in Basic Bipartite Main Regularize Final JointConvexity Twirl Proof; do
  echo "== CESC.$m"
  lake env bash -c 'LEAN_PATH="'"$HERE"'/.build:$LEAN_PATH" lean -R "'"$HERE"'" \
    -o "'"$HERE"'/.build/CESC/'"$m"'.olean" -i "'"$HERE"'/.build/CESC/'"$m"'.ilean" \
    "'"$HERE"'/CESC/'"$m"'.lean"'
done
