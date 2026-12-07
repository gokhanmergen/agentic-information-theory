"""Add each candidate 4th demand to a base list at (N,K)=(6,6); print the Shannon LP value.
Usage: python3 try_fourth_demand.py "d1;d2;d3" "e1,e2,..." t"""
import sys, time, random
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'man-corner-lp'))
from fractions import Fraction as F
from caching_lp import CachingLP
base = sys.argv[1]
extras = sys.argv[2].split(',')
t = int(sys.argv[3]) if len(sys.argv) > 3 else 2
for ex in extras:
    Ds = base + ';' + ex if ex else base
    D = [tuple(int(c) - 1 for c in x) for x in Ds.split(';')]
    t0 = time.time()
    L = CachingLP(6, 6, D)
    r, _ = L.solve(float(F(t * 6, 6)))
    print(f"D={Ds} t={t} LP={r:.6f} classes={L.m} rows={len(L.ineq_ids)} [{time.time()-t0:.0f}s]", flush=True)
