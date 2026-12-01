"""SAT search for a low-rank Haemers matrix of D^k over GF(2).

Usage: python3 kov_minrank_power_sat.py MASK K R [TIMEOUT_S]

Looks for A, B in GF(2)^{N x R} (N = 5^k) with <A_x, B_x> = 1 for all x and <A_x, B_y> = 0
whenever x -> y is an arc of D^k.  M = A B^T then has rank <= R, nonzero diagonal and zeros on
arcs, so C(D)^k = C(D^k) <= R (Haemers-type bound, see kov_minrank.py).  Any model found is
re-verified with exact GF(2) arithmetic.  UNSAT means minrank_GF(2)(D^k) > R.

Symmetry breaking (valid): let x^1..x^t be a transitive chain of D^k (x^a -> x^b for a < b,
from kov_power_lower.longest_transitive).  M restricted to the chain is triangular with unit
diagonal, so the rows A_{x^1..x^t} are independent; replacing (A, B) by (A G, B G^{-T}) for
G in GL(R, 2) leaves M unchanged, so WLOG A_{x^a} = e_a (a <= t <= R).
"""
import itertools, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kov_power_lower import longest_transitive
from pysat.solvers import Solver


def pairs(n):
    return [(u, v) for u in range(n) for v in range(n) if u != v]


def main():
    mask, k, R = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    n = 5
    E = {p for kk, p in enumerate(pairs(n)) if mask >> kk & 1}
    V = list(itertools.product(range(n), repeat=k))
    N = len(V)
    arc = lambda x, y: any((x[i], y[i]) in E for i in range(k))
    cnt = [0]

    def new():
        cnt[0] += 1
        return cnt[0]

    A = [[new() for _ in range(R)] for _ in range(N)]
    B = [[new() for _ in range(R)] for _ in range(N)]
    cl = []
    arcm = [[x != y and arc(x, y) for y in V] for x in V]
    t, chain = longest_transitive(V, arcm)
    for a, x in enumerate(chain[:R]):
        for j in range(R):
            cl.append([A[V.index(x)][j]] if j == a else [-A[V.index(x)][j]])

    def parity(x, y, target):
        prev = None
        for j in range(R):
            p = new()
            cl.extend([[-p, A[x][j]], [-p, B[y][j]], [p, -A[x][j], -B[y][j]]])
            if prev is None:
                prev = p
            else:
                s = new()
                cl.extend([[-s, prev, p], [-s, -prev, -p], [s, -prev, p], [s, prev, -p]])
                prev = s
        cl.append([prev] if target else [-prev])

    ncons = 0
    for x in range(N):
        for y in range(N):
            if x == y:
                parity(x, y, 1); ncons += 1
            elif arc(V[x], V[y]):
                parity(x, y, 0); ncons += 1
    t0 = time.time()
    with Solver(name="cadical153", bootstrap_with=cl) as s:
        ok = s.solve()
        dt = time.time() - t0
        if not ok:
            print(mask, "k=%d R=%d" % (k, R), "UNSAT", "constraints=%d" % ncons, "%.1fs" % dt, flush=True)
            return
        model = set(l for l in s.get_model() if l > 0)
    Av = [[1 if A[x][j] in model else 0 for j in range(R)] for x in range(N)]
    Bv = [[1 if B[x][j] in model else 0 for j in range(R)] for x in range(N)]
    M = [[sum(Av[x][j] * Bv[y][j] for j in range(R)) % 2 for y in range(N)] for x in range(N)]
    assert all(M[x][x] == 1 for x in range(N))
    assert all(M[x][y] == 0 for x in range(N) for y in range(N) if x != y and arc(V[x], V[y]))
    print(mask, "k=%d R=%d" % (k, R), "SAT (verified): C(D) <= %.5f" % R ** (1 / k), "%.1fs" % dt, flush=True)
    print("A =", Av)
    print("B =", Bv)


main()
