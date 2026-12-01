"""Cheap lower/upper bounds on the Sperner capacity C(D) = 2^Sigma(D) of every digraph class
on <= 5 vertices; lists the classes where they do not meet.

Usage: python3 kov_bounds.py CLASSES.txt OUT.json     (CLASSES.txt from kov_enumerate.py;
needs numpy + scipy; ~1-2 min)

Convention (the catalog's): arc (u, v) in E means "u is distinguishable from v in the
direction u -> v". C is a Sperner code iff for every ORDERED pair x != y of codewords some
coordinate has (x_i, y_i) in E.  C(D) = sup_k |C_k|^(1/k).

Lower bounds on C(D):
  t      largest vertex set admitting a linear order with every earlier->later pair an arc
         (contains a transitive tournament T_t; C(T_t) = t, monotonicity).
  thS    Shannon capacity (clique convention) of the symmetric part (pairs with both arcs);
         for <= 5 vertices it is the clique number unless the symmetric part is C5 (then sqrt5).
Upper bounds on C(D):
  thU    Shannon capacity of the underlying graph (pairs with >= 1 arc); omega(U) or sqrt5.
  alon   min(max outdeg, max indeg) + 1 (Alon 1998, Thm 1.2).
  psi    min(psi*_d(D), psi*_d(D^rev)): fractional directed local chromatic number,
         Korner-Pilotto-Simonyi 2005 (out-neighbourhoods taken in D itself; see attempt file).
"""
import itertools, json, sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

SQ5 = 5 ** 0.5


def pairs(n):
    return [(u, v) for u in range(n) for v in range(n) if u != v]


def decode(n, mask):
    return {p for k, p in enumerate(pairs(n)) if mask >> k & 1}


def max_transitive(n, E):
    """largest S with an order such that all earlier->later pairs are arcs (DP over subsets)."""
    good = [False] * (1 << n)
    good[0] = True
    best = 0
    for S in range(1, 1 << n):
        for v in range(n):
            if S >> v & 1:
                R = S & ~(1 << v)
                if good[R] and all((v, u) in E for u in range(n) if R >> u & 1):
                    good[S] = True
                    break
        if good[S]:
            best = max(best, bin(S).count("1"))
    return best


def clique_number(n, adj):
    best = 0
    for S in range(1 << n):
        vs = [v for v in range(n) if S >> v & 1]
        if len(vs) > best and all(adj(a, b) for a, b in itertools.combinations(vs, 2)):
            best = len(vs)
    return best


def is_c5(n, adj):
    if n != 5:
        return False
    deg = [sum(adj(u, v) for v in range(n) if v != u) for u in range(n)]
    if deg != [2] * 5:
        return False
    # connected 2-regular on 5 vertices = C5
    seen, st = {0}, [0]
    while st:
        u = st.pop()
        for v in range(n):
            if v != u and adj(u, v) and v not in seen:
                seen.add(v); st.append(v)
    return len(seen) == 5


def shannon_small(n, adj):
    return SQ5 if is_c5(n, adj) else clique_number(n, adj)


def psi_frac(n, E):
    """fractional directed local chromatic number psi*_d (Simonyi-Tardos-Zsban LP form)."""
    und = lambda a, b: (a, b) in E or (b, a) in E
    ind = [S for S in range(1, 1 << n)
           if all(not und(a, b) for a, b in itertools.combinations([v for v in range(n) if S >> v & 1], 2))]
    m = len(ind)
    # variables x_A (m) and t; minimise t
    c = np.zeros(m + 1); c[-1] = 1
    A, b = [], []
    for v in range(n):  # -sum_{A ni v} x_A <= -1
        A.append([-(S >> v & 1) for S in ind] + [0]); b.append(-1)
    for v in range(n):
        Nv = sum(1 << u for u in range(n) if (v, u) in E)
        A.append([1 if S & Nv else 0 for S in ind] + [-1]); b.append(0)
    r = linprog(c, A_ub=np.array(A, float), b_ub=np.array(b, float), bounds=[(0, None)] * (m + 1), method="highs")
    assert r.status == 0
    return 1 + r.fun


if __name__ == "__main__":
    rows = []
    for line in open(sys.argv[1]):
        n, mask = map(int, line.split())
        E = decode(n, mask)
        Er = {(b, a) for (a, b) in E}
        sym = lambda a, b: (a, b) in E and (b, a) in E
        und = lambda a, b: (a, b) in E or (b, a) in E
        t = max_transitive(n, E)
        thS = shannon_small(n, sym)
        thU = shannon_small(n, und)
        outd = max(sum((u, v) in E for v in range(n)) for u in range(n))
        ind_ = max(sum((v, u) in E for v in range(n)) for u in range(n))
        alon = min(outd, ind_) + 1
        psi = min(psi_frac(n, E), psi_frac(n, Er))
        lo = max(t, thS)
        up = min(thU, alon, psi)
        rows.append(dict(n=n, mask=mask, t=t, thS=thS, thU=thU, alon=alon, psi=psi, lo=lo, up=up))
    open(sys.argv[2], "w").write(json.dumps(rows))
    open_ = [r for r in rows if r["up"] > r["lo"] + 1e-9]
    print("classes:", len(rows), " unresolved by cheap bounds:", len(open_))
    from collections import Counter
    print(Counter((r["n"], round(r["lo"], 4), round(r["up"], 4)) for r in open_))
