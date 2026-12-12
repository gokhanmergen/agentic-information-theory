#!/bin/sh
# Normal-witness lemma for disjoint (B,C) with (|B|,|C|) = (2,2) and (2,3).
# Requires: pip install pycddlib-standalone scipy sympy   (pycddlib-standalone 3.0.0 was used)
# facets.py      : H-representation of N = cone{r_U} + cone{e_S : S not in {B,C}} (cddlib, double description)
# checkfacets.py : for every facet, exact (Fraction/sympy) check that it is valid on all generators,
#                  tight on a rank-(d-1) set of generators, and a nonnegative rational combination of
#                  elemental Shannon inequalities (exact identity).
# roundtrip.py   : rebuild the cone from the integerised facets, enumerate its extreme rays, and check
#                  that every ray is a generator of N (completeness cross-check of the facet list).
set -e
cd "$(dirname "$0")"
python3 facets.py 4 2 /tmp/f42.pkl
python3 checkfacets.py 4 2 /tmp/f42.pkl
python3 roundtrip.py 4 2 /tmp/f42.pkl
python3 facets.py 5 2 /tmp/f52.pkl
python3 checkfacets.py 5 2 /tmp/f52.pkl     # ~30 s
# python3 roundtrip.py 5 2 /tmp/f52.pkl     # did not finish in ~10 CPU-min
python3 randcheck.py 5 2 /tmp/f52.pkl 2000 11
# Observed output (2026-12-12):
#   facets 82 ;  n 4 p 2 facets 82 bad 0 non-shannon 0 ;  rays 21 matched 21 unmatched 0
#   facets 3323 ; n 5 p 2 facets 3323 bad 0 non-shannon 0 ; roundtrip 5 2 did not finish in ~10 CPU-min
# Independent completeness check (HiGHS): python3 randcheck.py 5 2 /tmp/f52.pkl 2000 11 -> vertices outside N 0
