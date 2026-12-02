#!/bin/sh
# Reproduce every number of 2026-12-01-claude-opus-5-5-derived-channel-and-hw-certificate.md.
# VENV: python with mpmath+numpy (repo .venv); SYS: python with numpy+scipy.
# Optimiser outputs (.npy) go to a temporary directory, never into the repo.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
VENV=${VENV:-$HERE/../../../../.venv/bin/python}
SYS=${SYS:-python3}
TMP=$(mktemp -d)
cd "$HERE"
echo "== HW constant: rigorous lower bound (explicit |U|=3 point)"; $VENV hw_primal_certificate_lower.py
echo "== HW constant: rigorous upper bound (dual + interval branch and bound)"
$VENV hw_dual_certificate_upper.py 29060299/100000000 66353023/100000000 64628316/100000000
echo "== HW dual multipliers (float)"; $SYS hw_dual_multipliers.py
echo "== derived channel: certified rates of the stored rational policies"
for n in 3 4 5 6 7 10; do $VENV derived_channel_certify.py policy_n$n.json; done
echo "== derived channel: independent cross-check"; $SYS derived_channel_crosscheck.py policy_n3.json policy_n7.json
cd "$TMP"
echo "== derived channel optimiser, n=2 (asym, seed 0, 8 starts) and n=3 (sym, seed 2, 200 starts)"
$SYS "$HERE/derived_channel_opt.py" 2 0 8 asym | tail -2
$SYS "$HERE/derived_channel_opt.py" 3 2 200 sym | tail -2
echo "== stationary clockless schemes: k=3 sym (m=5, seed 5, 10 starts), k=2 asym (m=6, seed 5, 30 starts)"
$SYS "$HERE/stationary_markov_opt.py" 3 5 5 10 sym | tail -4
$SYS "$HERE/stationary_markov_opt.py" 2 6 5 30 asym | tail -4
rm -rf "$TMP"
