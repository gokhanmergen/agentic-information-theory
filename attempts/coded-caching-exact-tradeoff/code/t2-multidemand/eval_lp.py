"""Evaluate the symmetry-reduced multi-demand Shannon LP (../man-corner-lp/caching_lp.py)
at several cache sizes.  Usage: python3 eval_lp.py N K "d1;d2;..." M1,M2,...  (M as fractions)"""
import os, sys, time
from fractions import Fraction as Fr
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "man-corner-lp"))
from caching_lp import CachingLP
N, K = int(sys.argv[1]), int(sys.argv[2])
D = [tuple(int(c) - 1 for c in s) for s in sys.argv[3].split(";")]
t0 = time.time()
L = CachingLP(N, K, D)
print(f"N={N} K={K} D={sys.argv[3]} classes={L.m} rows={len(L.ineq_ids)} [{time.time()-t0:.0f}s]", flush=True)
for Ms in sys.argv[4].split(","):
    M = Fr(Ms)
    r, _ = L.solve(float(M))
    print(f"  M={M}: LP={r:.6f}  [{time.time()-t0:.0f}s]", flush=True)
