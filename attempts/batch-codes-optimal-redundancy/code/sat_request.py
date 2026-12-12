"""Decide one request in C(p,c) exactly with CryptoMiniSat (native XOR), and if SAT, independently
verify the returned recovery sets by column XOR.
Usage: python sat_request.py p c timelimit x1,y1*m1 x2,y2*m2 ...
e.g.   python sat_request.py 11 5 3600 0,0*2 0,1*2 5,0*1 5,5*1"""
import sys
import pycryptosat
from line_array_sat import build


def solve(p, c, req, time_limit):
    pts, idx, cols = build(p, c, True)
    n = p * p
    N = len(cols)
    k = len(req)
    var = lambda t, h: 1 + t * N + h
    inc = [[] for _ in range(n)]
    for h, col in enumerate(cols):
        for j in col:
            inc[j].append(h)
    s = pycryptosat.Solver(time_limit=time_limit, threads=1)
    for t, P in enumerate(req):
        for j in range(n):
            s.add_xor_clause([var(t, h) for h in inc[j]], j == P)
    for h in range(N):
        for t1 in range(k):
            for t2 in range(t1 + 1, k):
                s.add_clause([-var(t1, h), -var(t2, h)])
    # symmetry breaking between identical requests is NOT used (keeps the encoding transparent)
    sat, model = s.solve()
    if not sat:
        return sat, None
    sets = [[h for h in range(N) if model[var(t, h)]] for t in range(k)]
    # independent check
    used = set()
    for t, S in enumerate(sets):
        acc = [0] * n
        for h in S:
            assert h not in used
            used.add(h)
            for j in cols[h]:
                acc[j] ^= 1
        assert [j for j in range(n) if acc[j]] == [req[t]], "bad recovery"
    return True, sets


if __name__ == "__main__":
    p, c, tl = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    req = []
    for tok in sys.argv[4:]:
        xy, m = tok.split("*")
        x, y = map(int, xy.split(","))
        req += [(x % p) * p + (y % p)] * int(m)
    import time
    t0 = time.time()
    sat, sets = solve(p, c, req, tl)
    print("p=%d c=%d req=%s -> %s (%.1fs)" % (p, c, sys.argv[4:], {True: "SAT(verified)", False: "UNSAT", None: "TIMEOUT"}[sat], time.time() - t0))
    if sets:
        print("recovery set sizes", [len(S) for S in sets])
