"""Exact search over H-periodic independent sets of G (x) G, G = C5^{v3}, for subgroups H <= Z_5^6.

Coordinates of Z_5^6: (x1,x2,x3, y1,y2,y3) (x = first G-factor, y = second).
A difference d is ALLOWED (distinct vertices v, v+d non-adjacent) iff x-half or y-half of d lies in
D = {0,+-2}^3 \\ 0.  If S is a union of cosets of H, S is independent iff (i) every nonzero h in H is
allowed and (ii) for distinct cosets a+H, b+H every element of a-b+H is allowed.
So alpha restricted to H-periodic sets = |H| * (max independent set of the quotient conflict graph).
We enumerate all subgroups H of order 5 (lines) and 25 (planes) satisfying (i), reduce them modulo
the symmetry group ({+-1}^3 x| S3) wr S2 (order 4608) acting linearly, and solve each quotient
exactly with HiGHS (scipy milp, clique/edge formulation).
Run: python coset_search.py [lines|planes] [time_limit] [clique|milp]
(default 'clique': exact max clique of the sparse compatibility graph via networkx.max_weight_clique;
 'milp' = HiGHS edge formulation, which failed to find anything in 600 s on the 4.76M-edge conflict graph)
"""
import itertools, sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix

Z = list(itertools.product(range(5), repeat=6))
def isD(h):
    return any(h) and all(a in (0, 2, 3) for a in h)
def allowed(d):
    return (not any(d)) or isD(d[:3]) or isD(d[3:])
ALLOWED = np.zeros(5 ** 6, dtype=bool)
def enc(v):
    c = 0
    for a in v:
        c = c * 5 + a
    return c
for d in Z:
    ALLOWED[enc(d)] = allowed(d)

def span(gens):
    S = {tuple([0] * 6)}
    for g in gens:
        S = {tuple((s[i] + k * g[i]) % 5 for i in range(6)) for s in S for k in range(5)}
    return S

# symmetry group acting on Z_5^6 coordinates: signs (64), perms within halves (36), swap (2)
SYMS = []
for sw in (0, 1):
    for p1 in itertools.permutations(range(3)):
        for p2 in itertools.permutations(range(3)):
            perm = list(p1) + [3 + i for i in p2]
            if sw:
                perm = perm[3:] + perm[:3]
            for sg in itertools.product((1, 4), repeat=6):
                SYMS.append((perm, sg))
def act(s, v):
    perm, sg = s
    return tuple((sg[i] * v[perm[i]]) % 5 for i in range(6))

def canon(H):
    return min(tuple(sorted(enc(act(s, h)) for h in H)) for s in SYMS)

def subgroups(order):
    lines = []
    seenl = set()
    for v in Z:
        if any(v) and all(ALLOWED[enc(tuple((k * a) % 5 for a in v))] for k in range(1, 5)):
            L = frozenset(span([v]))
            if L not in seenl:
                seenl.add(L); lines.append(v)
    if order == 5:
        return [span([v]) for v in lines]
    planes = set()
    for a, b in itertools.combinations(lines, 2):
        P = frozenset(span([a, b]))
        if len(P) == 25 and all(ALLOWED[enc(h)] for h in P):
            planes.add(P)
    return [set(P) for P in planes]

def solve_quotient(H, tl):
    Hc = np.array([enc(h) for h in H])
    # coset representatives
    rep = {}
    reps = []
    for v in Z:
        c = enc(v)
        if c in rep:
            continue
        idx = len(reps); reps.append(v)
        for h in H:
            rep[enc(tuple((v[i] + h[i]) % 5 for i in range(6)))] = idx
    n = len(reps)
    # coset difference classes: a-b+H allowed entirely?
    okcls = {}
    for v in Z:
        r = rep[enc(v)]
        okcls[r] = okcls.get(r, True) and ALLOWED[enc(v)]
    zero = rep[0]
    R = np.array(reps)
    rows, cols = [], []
    for i in range(n):
        d = (R[i + 1:] - R[i]) % 5
        codes = (d * (5 ** np.arange(5, -1, -1))).sum(1)
        bad = [j for j, c in enumerate(codes) if not okcls[rep[int(c)]]]
        for j in bad:
            rows.append(i); cols.append(i + 1 + j)
    m = len(rows)
    if MODE == "clique":
        # exact maximum clique in the (sparse) COMPATIBILITY graph of cosets, networkx enumeration
        import networkx as nx
        conf = set(zip(rows, cols))
        Cg = nx.Graph(); Cg.add_nodes_from(range(n))
        for i in range(n):
            for j in range(i + 1, n):
                if (i, j) not in conf:
                    Cg.add_edge(i, j)
        cl, wt = nx.max_weight_clique(Cg, weight=None)
        sol = [reps[i] for i in cl]
        return n, m, len(cl), float(len(cl)), "exact-clique", sol
    A = coo_matrix((np.ones(2 * m), (np.repeat(np.arange(m), 2), np.array(list(zip(rows, cols))).ravel())), shape=(m, n))
    res = milp(c=-np.ones(n), constraints=[LinearConstraint(A, -np.inf, 1)], integrality=np.ones(n),
               bounds=Bounds(0, 1), options={"time_limit": tl})
    best = -res.fun if res.x is not None else 0
    dual = -res.mip_dual_bound if getattr(res, "mip_dual_bound", None) is not None else float("nan")
    sol = [reps[i] for i in range(n) if res.x is not None and res.x[i] > 0.5]
    return n, m, best, dual, res.status, sol

def verify(S):
    S = list(S)
    for i in range(len(S)):
        for j in range(i + 1, len(S)):
            d = tuple((S[i][k] - S[j][k]) % 5 for k in range(6))
            if not allowed(d):
                return False
    return True

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "planes"
    tl = float(sys.argv[2]) if len(sys.argv) > 2 else 300
    MODE = sys.argv[3] if len(sys.argv) > 3 else "clique"
    order = 25 if which == "planes" else 5
    Hs = subgroups(order)
    classes = {}
    for H in Hs:
        classes.setdefault(canon(H), H)
    print(f"{which}: {len(Hs)} allowed subgroups of order {order}, {len(classes)} symmetry classes")
    sys.stdout.flush()
    overall = 0
    for k, H in classes.items():
        t = time.time()
        n, m, best, dual, st, sol = solve_quotient(H, tl)
        size = int(round(best)) * order
        S = [tuple((r[i] + h[i]) % 5 for i in range(6)) for r in sol for h in H]
        ok = verify(S)
        overall = max(overall, size)
        gens = sorted(H)[1:3]
        print(f"H~{sorted(H)[1]}..: quotient n={n} conflicts={m}: best={size} (verified={ok}), "
              f"upper={dual*order:.1f}, status={st}, {time.time()-t:.0f}s")
        sys.stdout.flush()
    print("max H-periodic independent set found:", overall)
