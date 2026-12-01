#!/bin/sh
# Reproduce every data file in ./data (run from this directory).
# Needs: python3 with numpy+scipy (double-precision cross-check), and a Python with
# python-flint (>=0.6) and mpmath for the high-precision runs, e.g.
#     python3 -m venv /tmp/venv && /tmp/venv/bin/pip install numpy scipy mpmath python-flint
# Wall-clock on one core of an Apple-silicon laptop: double runs ~2 min, hp sweep ~2-3 h.
set -e
HPY=${HPY:-python3}          # interpreter with python-flint + mpmath
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
mkdir -p data

# 1. main result: arb (python-flint) continuation, 192-bit, trapezoid h = 2^-5, A in [0.5, 30]
$HPY hp_sweep.py --Amin 0.5 --Amax 30 --dA 0.05 --prec 192 --hlog2 -5 --kktdx 0.05 --out data

# 2. independent double-precision continuation (numpy), two quadrature steps, A <= 16.4
python3 sweep.py --Amax 16.4 --dA 0.02 --h 0.04  --out data/double
python3 sweep.py --Amax 16.4 --dA 0.01 --h 0.025 --L 14 --out data/double

# 3a. re-solve every transition at 320 bits, h = 2^-6, L = 18 (exact arb Jacobian)
$HPY verify_hp.py data/hp_transitions.json > data/verify_hp_320bit.txt
# 3b. where the origin turns from local min to local max of i on each even branch
$HPY inflection.py data/hp_transitions.json > data/inflection.txt

# 3c. independent mpmath (40 digits, trapezoid h = 0.04 and 0.03, L = 14) re-solve of every transition
$HPY verify_mp.py data/hp_transitions.json --dps 40 --h 0.04 > data/mpmath_verification.txt

# 4. tables and checks
python3 hp_analyze.py data/hp_transitions.json data/hp_sweep.csv \
    --double data/double/transitions_h0.04_dA0.02_Amax16.4.json \
             data/double/transitions_h0.025_dA0.01_Amax16.4.json \
    --table data/transition_table.csv > data/hp_analyze_output.txt
