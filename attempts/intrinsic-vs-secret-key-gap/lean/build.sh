#!/usr/bin/env bash
# Compile the IVSK modules in dependency order against the repository's lean/.lake cache.
# Usage (from anywhere):  bash attempts/intrinsic-vs-secret-key-gap/lean/build.sh [Module ...]
# Oleans go to ./.build (gitignored). Proof.lean ends with `#print axioms`.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$HERE/../../.." && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p "$HERE/.build/IVSK"
cd "$REPO/lean"
MODS=("$@")
if [ ${#MODS[@]} -eq 0 ]; then
  MODS=(Basic Witness Intrinsic Convex LessNoisy Hybrid Rectangle ZeroRate Proof)
fi
for m in "${MODS[@]}"; do
  [ -f "$HERE/IVSK/$m.lean" ] || { echo "== skip IVSK.$m (missing)"; continue; }
  echo "== IVSK.$m"
  lake env bash -c 'LEAN_PATH="'"$HERE"'/.build:$LEAN_PATH" lean -DautoImplicit=false -DrelaxedAutoImplicit=false -R "'"$HERE"'" \
    -o "'"$HERE"'/.build/IVSK/'"$m"'.olean" -i "'"$HERE"'/.build/IVSK/'"$m"'.ilean" \
    "'"$HERE"'/IVSK/'"$m"'.lean"'
done
