"""Write a sparse exact dual certificate  R + a M >= b  for the symmetry-reduced multi-demand
Shannon LP of ../man-corner-lp/caching_lp.py (Tian 2018), via ../man-corner-lp/sparsify_certificate.py.

Usage: python3 certify.py N K "d1;d2;..." a b out.json      (a, b fractions; demands 1-based)
The output is checked independently by ../man-corner-lp/check_certificate.py.
"""
import sys, time
from fractions import Fraction as Fr
from sparsify_lib import sparsify, CachingLP

N, K = int(sys.argv[1]), int(sys.argv[2])
D = [tuple(int(c) - 1 for c in s) for s in sys.argv[3].split(";")]
a, b = Fr(sys.argv[4]), Fr(sys.argv[5])
out = sys.argv[6]
t0 = time.time()
L = CachingLP(N, K, D)
L.solve(1.0)  # builds A_ub, A_eq
print(f"N={N} K={K} D={sys.argv[3]} classes={L.m}; target R + {a} M >= {b}", flush=True)
sparsify(L, N, K, D, a, b, out)
print(f"done [{time.time()-t0:.0f}s]")
