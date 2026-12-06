"""Binary line-parity array codes on AG(2,p): data x_P, P in F_p^2; for each chosen direction one parity per
line (XOR of its p points); optionally one global parity. Test the primitive multiset k-batch property for a
request (P_1..P_k) by SAT: choose disjoint coordinate sets S_t with sum of columns = e_{P_t} over GF(2).
Usage: python line_array_sat.py p c k ntrials [noglobal]"""
import sys, itertools, random
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def directions(p, c):
    # (1,0)=rows? use direction vectors: inf -> (0,1); slope s -> (1,s)
    ds = [(0, 1)] + [(1, s) for s in range(p)]
    return ds[:c]

def build(p, c, glob=True):
    pts = [(a, b) for a in range(p) for b in range(p)]
    idx = {P: i for i, P in enumerate(pts)}
    cols = [[i] for i in range(p * p)]           # data coordinates
    for (u, v) in directions(p, c):
        seen = set()
        for P in pts:
            if P in seen: continue
            line = [((P[0] + t * u) % p, (P[1] + t * v) % p) for t in range(p)]
            seen.update(line); cols.append([idx[Q] for Q in line])
    if glob: cols.append(list(range(p * p)))
    return pts, idx, cols

def xor_clauses(lits, rhs, pool):
    """Tseitin chain for XOR(lits) = rhs."""
    cl = []
    if not lits:
        return [[]] if rhs else []
    acc = lits[0]
    for l in lits[1:]:
        z = pool.id(("x", len(pool.obj2id)))
        cl += [[-z, acc, l], [-z, -acc, -l], [z, -acc, l], [z, acc, -l]]
        acc = z
    cl.append([acc] if rhs else [-acc])
    return cl

def batch_ok(p, cols, req, time_limit=120):
    """True / False / None (timeout).  CryptoMiniSat with native XOR clauses (Gauss-Jordan)."""
    import pycryptosat
    n = p * p; N = len(cols); k = len(req)
    var = lambda t, h: 1 + t * N + h
    inc = [[] for _ in range(n)]
    for h, col in enumerate(cols):
        for j in col: inc[j].append(h)
    s = pycryptosat.Solver(time_limit=time_limit)
    for t, P in enumerate(req):
        for j in range(n):
            s.add_xor_clause([var(t, h) for h in inc[j]], j == P)
    for h in range(N):
        for t1 in range(k):
            for t2 in range(t1 + 1, k):
                s.add_clause([-var(t1, h), -var(t2, h)])
    sat, _ = s.solve()
    return sat

def requests(p, k, ntrials, rng):
    """structured multiplicity patterns with random positions + special collinear placements"""
    pats = [c for c in itertools.combinations_with_replacement(range(k), k)]
    parts = sorted({tuple(sorted([list(c).count(i) for i in set(c)], reverse=True)) for c in pats})
    out = []
    for _ in range(ntrials):
        part = rng.choice(parts)
        m = len(part)
        mode = rng.random()
        if mode < 0.4 and m <= p:   # collinear distinct points
            u = rng.choice([(0, 1)] + [(1, s) for s in range(p)]); P0 = (rng.randrange(p), rng.randrange(p))
            ts = rng.sample(range(p), m); P = [((P0[0] + t * u[0]) % p, (P0[1] + t * u[1]) % p) for t in ts]
        else:
            P = []
            while len(P) < m:
                Q = (rng.randrange(p), rng.randrange(p))
                if Q not in P: P.append(Q)
        req = []
        for mult, Q in zip(part, P): req += [Q[0] * p + Q[1]] * mult
        out.append((part, req))
    return out

if __name__ == "__main__":
    p, c, k, ntr = map(int, sys.argv[1:5]); glob = not (len(sys.argv) > 5 and sys.argv[5] == "noglobal")
    pts, idx, cols = build(p, c, glob)
    rng = random.Random(1000 * p + c)
    fails = 0
    for part, req in requests(p, k, ntr, rng):
        if not batch_ok(p, cols, req):
            fails += 1
            if fails <= 3: print("  FAIL", part, [pts[i] for i in req], flush=True)
    print(f"p={p} c={c} k={k} global={glob}: redundancy {len(cols)-p*p}, n={p*p}: {fails}/{ntr} sampled requests fail", flush=True)
