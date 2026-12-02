"""Exact solution (attempt) of the fibre-weight integer relaxation with SCIP + row generation.

  max sum_x w(x)  s.t.  w in Z_{>=0}^{125},  w(K) <= 8  for all 391,600 ten-cliques K of G.

Row generation: start from the translation orbits of a few cliques; solve; add the full translation
orbits of all violated cliques; repeat.  The final master contains only valid constraints, so its
proven optimum / dual bound is an upper bound on the full relaxation and hence on alpha(G (x) G).
Usage: python fiber_weight_scip.py maxcliques10.txt time_limit_per_round_s max_rounds
Every round's SCIP dual bound is a valid (floating-point) upper bound on alpha(G (x) G).
"""
import sys, time
import numpy as np
from scipy.sparse import csr_matrix
from pyscipopt import Model, quicksum

def dec(c): return (c % 5, (c // 5) % 5, c // 25)
def code(v): return v[0] + 5 * v[1] + 25 * v[2]
def tr(c, t):
    tt = dec(t)
    return tuple(sorted(code(tuple((dec(v)[i] + tt[i]) % 5 for i in range(3))) for v in c))

cl0 = [tuple(map(int, l.split())) for l in open(sys.argv[1]) if l.strip()]
tl = float(sys.argv[2]) if len(sys.argv) > 2 else 600
MAXR = int(sys.argv[3]) if len(sys.argv) > 3 else 50
allc = sorted({tr(c, t) for c in cl0 for t in range(125)})
cid = {c: i for i, c in enumerate(allc)}
N = csr_matrix((np.ones(10 * len(allc)), (np.repeat(np.arange(len(allc)), 10), np.array(allc).ravel())),
               shape=(len(allc), 125))
active = set()
def add_orbit(c):
    for t in range(125):
        active.add(cid[tr(c, t)])
for c in cl0[:: max(1, len(cl0) // 20)]:
    add_orbit(c)
rnd = 0
while True:
    rnd += 1
    m = Model(); m.hideOutput()
    m.setParam("limits/time", tl)
    w = [m.addVar(vtype="I", lb=0, ub=8) for _ in range(125)]
    for i in active:
        m.addCons(quicksum(w[v] for v in allc[i]) <= 8)
    m.setObjective(quicksum(w), "maximize")
    t = time.time(); m.optimize()
    st = m.getStatus()
    ub = m.getDualbound()
    sol = np.array([round(m.getVal(x)) for x in w]) if m.getNSols() > 0 else None
    viol = [] if sol is None else np.nonzero(N @ sol > 8)[0]
    print(f"round {rnd}: rows={len(active)} status={st} best={m.getObjVal() if sol is not None else None} "
          f"dual_bound={ub:.3f} violated_rows={len(viol)} ({time.time()-t:.0f}s)", flush=True)
    if sol is None or len(viol) == 0 or rnd >= MAXR:
        if sol is not None and len(viol) == 0:
            print("feasible for ALL ten-cliques; weight histogram", np.bincount(sol).tolist())
            print("w =", sol.tolist())
        print("FINAL: valid upper bound on alpha(G(x)G) from this relaxation:", ub)
        break
    seen = set()
    for i in viol[:200]:
        c = allc[i]
        if c not in seen:
            add_orbit(c); seen.update(tr(c, t) for t in range(125))
