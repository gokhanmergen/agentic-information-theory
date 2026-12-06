"""Cutting-plane LP for (N,K,M)=(5,5,1): Tian's symmetry-reduced Shannon LP (../man-corner-lp/caching_lp.py)
plus violated Zhang-Yeung inequalities
    2I(C;D) <= I(A;B) + I(A;CD) + 3I(C;D|A) + I(C;D|B)
for A,B,C,D groups of base variables (singletons and pairs).  ZY is valid on the closure of the entropic
cone, hence on symmetrised (averaged) code vectors, so every bound found is a valid converse.
Usage: python zy_cuts.py [demands...]   (default: best Shannon triple 11234 53211 31142)"""
import sys, itertools, time
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
sys.path.insert(0, "../man-corner-lp")
from caching_lp import CachingLP

def H(*groups):
    m = 0
    for g in groups: m |= g
    return m

def zy_terms(A, B, C, D):
    """ZY as dict mask->coef with sum coef*h(mask) >= 0."""
    t = {}
    def add(m, c):
        if m: t[m] = t.get(m, 0) + c
    # I(X;Y|Z) = h(XZ)+h(YZ)-h(XYZ)-h(Z)
    def I(X, Y, Z, c):
        add(X | Z, c); add(Y | Z, c); add(X | Y | Z, -c); add(Z, -c)
    I(A, B, 0, 1); I(A, C | D, 0, 1); I(C, D, A, 3); I(C, D, B, 1); I(C, D, 0, -2)
    return {m: c for m, c in t.items() if c}

def main():
    N = K = 5; M = 1.0
    ds = [a for a in sys.argv[1:] if not a.startswith("--")] or ["11234", "53211", "31142"]
    D = [tuple(int(ch) - 1 for ch in s) for s in ds]
    lp = CachingLP(N, K, D, use_symmetry=True)
    R0, res = lp.solve(M)
    print(f"Shannon LP: {R0:.6f}  (classes {lp.m})", flush=True)
    n = lp.n; cid = lp.cid
    groups = [1 << i for i in range(n)] + [(1 << i) | (1 << j) for i in range(n) for j in range(i + 1, n)]
    rng = np.random.default_rng(0)
    RANDOM = "--random" in sys.argv
    A_ub, b_ub = lp.A_ub, lp.b_ub
    cuts = []; seen = set()
    for it in range(30):
        x = res.x
        hval = lambda m: 0.0 if cid[m] < 0 else x[cid[m]]
        viol = []
        t0 = time.time()
        def quads():
            if not RANDOM:
                for A in groups:
                    for B in groups:
                        if A & B: continue
                        for C in groups:
                            if C & (A | B): continue
                            for Dg in groups:
                                if Dg & (A | B | C) or Dg < C: continue
                                yield A, B, C, Dg
            else:
                for _ in range(400000):
                    lab = rng.integers(0, 5, size=n)   # 0..3 -> A,B,C,D ; 4 -> unused
                    ms = [int(sum(1 << i for i in range(n) if lab[i] == g)) for g in range(4)]
                    if all(ms): yield tuple(ms)
        for A, B, C, Dg in quads():
            if True:
                if True:
                    if True:
                        terms = zy_terms(A, B, C, Dg)
                        key = tuple(sorted((int(cid[m]), c) for m, c in terms.items() if cid[m] >= 0))
                        if key in seen: continue
                        v = sum(c * hval(m) for m, c in terms.items())
                        if v < -1e-7: viol.append((v, key))
        viol.sort()
        print(f" iter {it}: {len(viol)} violated ZY instances (scan {time.time()-t0:.0f}s), worst {viol[0][0] if viol else 0:.5f}", flush=True)
        if not viol: break
        for v, key in viol[:400]:
            seen.add(key)
            row = np.zeros(lp.m + 1)
            for c_id, c in key: row[c_id] -= c
            cuts.append(row)
        A = sp.vstack([A_ub, sp.csr_matrix(np.array(cuts))]).tocsr()
        b = np.concatenate([b_ub, np.zeros(len(cuts))])
        res = linprog(lp.c, A_ub=A, b_ub=b, A_eq=sp.csr_matrix(lp.A_eq), b_eq=lp.b_eq,
                      bounds=[(0, None)] * (lp.m + 1), method="highs")
        print(f" iter {it}: LP with {len(cuts)} ZY cuts: R >= {res.fun:.6f}", flush=True)

if __name__ == "__main__":
    main()
