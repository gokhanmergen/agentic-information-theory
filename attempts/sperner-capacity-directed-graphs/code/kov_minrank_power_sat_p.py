"""SAT search for a low-rank Haemers matrix of D^k over GF(p), p an odd prime (one-hot encoding).

Usage: python3 kov_minrank_power_sat_p.py MASK K R P

Same problem as kov_minrank_power_sat.py (which is GF(2)): find A, B in GF(p)^{N x R} with
<A_x, B_x> = 1 and <A_x, B_y> = 0 for every arc x -> y of D^k.  WLOG <A_x,B_x> = 1 (scale B_x).
Each field element is a one-hot vector of p booleans; products and running sums are encoded by
explicit transition clauses.  Same (valid) symmetry breaking: A on a transitive chain = e_a.
Any model is re-verified exactly; UNSAT means minrank_GF(p)(D^k) > R.
"""
import itertools, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kov_power_lower import longest_transitive
from pysat.solvers import Solver


def pairs(n):
    return [(u, v) for u in range(n) for v in range(n) if u != v]


def main():
    mask, k, R, p = map(int, sys.argv[1:5])
    n = 5
    E = {q for kk, q in enumerate(pairs(n)) if mask >> kk & 1}
    V = list(itertools.product(range(n), repeat=k))
    N = len(V)
    arc = lambda x, y: any((x[i], y[i]) in E for i in range(k))
    cnt = [0]
    cl = []

    def new():
        cnt[0] += 1
        return cnt[0]

    def elem():
        e = [new() for _ in range(p)]
        cl.append(e[:])  # exactly one value: at least one + pairwise at most one
        cl.extend([[-a, -b] for a, b in itertools.combinations(e, 2)])
        return e

    A = [[elem() for _ in range(R)] for _ in range(N)]
    B = [[elem() for _ in range(R)] for _ in range(N)]
    arcm = [[x != y and arc(x, y) for y in V] for x in V]
    t, chain = longest_transitive(V, arcm)
    for a, x in enumerate(chain[:R]):
        for j in range(R):
            cl.append([A[V.index(x)][j][1 if j == a else 0]])

    def dot(x, y, target):
        prev = None
        for j in range(R):
            prod = elem()
            for a in range(p):
                for b in range(p):
                    cl.append([-A[x][j][a], -B[y][j][b], prod[a * b % p]])
            if prev is None:
                prev = prod
            else:
                s = elem()
                for a in range(p):
                    for b in range(p):
                        cl.append([-prev[a], -prod[b], s[(a + b) % p]])
                prev = s
        cl.append([prev[target]])

    ncons = 0
    for x in range(N):
        for y in range(N):
            if x == y or arcm[x][y]:
                dot(x, y, 1 if x == y else 0); ncons += 1
    t0 = time.time()
    with Solver(name="cadical153", bootstrap_with=cl) as s:
        ok = s.solve()
        dt = time.time() - t0
        if not ok:
            print(mask, "k=%d R=%d GF(%d)" % (k, R, p), "UNSAT", "constraints=%d" % ncons, "%.1fs" % dt, flush=True)
            return
        model = set(l for l in s.get_model() if l > 0)
    val = lambda e: [a for a in range(p) if e[a] in model][0]
    Av = [[val(A[x][j]) for j in range(R)] for x in range(N)]
    Bv = [[val(B[x][j]) for j in range(R)] for x in range(N)]
    M = [[sum(Av[x][j] * Bv[y][j] for j in range(R)) % p for y in range(N)] for x in range(N)]
    assert all(M[x][x] == 1 for x in range(N))
    assert all(M[x][y] == 0 for x in range(N) for y in range(N) if arcm[x][y])
    print(mask, "k=%d R=%d GF(%d)" % (k, R, p), "SAT (verified): C(D) <= %.5f" % R ** (1 / k), "%.1fs" % dt, flush=True)
    print("A =", Av)
    print("B =", Bv)


main()
