"""SAT-decide every fully blocked 2+2+1+1 request (blocked2211.py) in C(p,5).
Usage: python blocked_sweep.py p timelimit [max_instances]"""
import sys, time
from blocked2211 import blocked
from sat_request import solve

p, tl = int(sys.argv[1]), float(sys.argv[2])
mx = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
for i, (perm, P, Q, R, S) in enumerate(blocked(p)[:mx]):
    ix = lambda X: X[0] * p + X[1]
    req = [ix(P)] * 2 + [ix(Q)] * 2 + [ix(R), ix(S)]
    t0 = time.time()
    sat, _ = solve(p, 5, req, tl)
    print(i, perm, P, Q, R, S, {True: "SAT(verified)", False: "UNSAT", None: "TIMEOUT"}[sat],
          "%.1fs" % (time.time() - t0), flush=True)
