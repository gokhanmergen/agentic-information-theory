import sys, time, random
sys.path.insert(0, '/Users/gokhanmergen/PycharmProjects/information_theory_problems_all/information_theory_problems_gemini/information-theory-problems/attempts/coded-caching-exact-tradeoff/code/man-corner-lp')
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
