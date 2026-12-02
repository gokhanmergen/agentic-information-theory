"""Solve (T_max, E_max)-restricted Shannon LP for (n, k, n-1) on target facets."""
import sys
import time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

def solve_facets(prefix, facets):
    t0 = time.time()
    vals = [int(x) for x in open(prefix + "_meta.txt").read().split()]
    n, k, n_orb, n_ineq, empty_id, full_id, node_id, edge_id, n_mono = vals
    ineqs = np.fromfile(prefix + "_ineqs.bin", dtype=np.int32).reshape(-1, 4)
    monos = np.fromfile(prefix + "_monos.bin", dtype=np.int32).reshape(-1, 2)
    ns, nm, nk = len(ineqs), len(monos), n_orb
    print(f"Loaded {prefix}: ({n},{k},{n-1}), {nk} orbits, {ns} submod, {nm} mono [{time.time()-t0:.2f}s]", flush=True)

    rs = np.arange(ns, dtype=np.int32)
    rm = np.arange(ns, ns + nm, dtype=np.int32)
    rows = np.concatenate([rs, rs, rs, rs, rm, rm])
    cols = np.concatenate([ineqs[:,0], ineqs[:,3], ineqs[:,1], ineqs[:,2], monos[:,0], monos[:,1]])
    data = np.concatenate([np.ones(ns), np.ones(ns), -np.ones(ns), -np.ones(ns), np.ones(nm), -np.ones(nm)])
    A_ub = coo_matrix((data, (rows, cols)), shape=(ns + nm, nk)).tocsc()
    b_ub = np.zeros(ns + nm)
    bounds = [(0.0, 1.0)] * nk
    bounds[empty_id] = (0.0, 0.0)
    bounds[full_id] = (1.0, 1.0)

    for label, wa, wb, target in facets:
        ts = time.time()
        c = np.zeros(nk)
        c[node_id] = float(wa)
        c[edge_id] = float(wb)
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ipm")
        a_val = res.x[node_id] if res.success else float('nan')
        b_val = res.x[edge_id] if res.success else float('nan')
        gap = target - res.fun if res.success else float('nan')
        print(f"  {label:8s}: {wa}a + {wb}b >= {res.fun:.8f} (target {target}, gap={gap:.8f}) at (a={a_val:.6f}, b={b_val:.6f}) [{time.time()-ts:.2f}s]", flush=True)

if __name__ == "__main__":
    mode = sys.argv[1]
    prefix = sys.argv[2]
    if mode == "655":
        facets = [
            ("F0", 4, 1, 1),
            ("F1", 36, 15, 10),
            ("F2", 6, 5, 2),
            ("F3", 2, 5, 1),
        ]
    elif mode == "756":
        facets = [
            ("F0", 4, 2, 1),
            ("F1", 181, 129, 49),
            ("F2", 145, 180, 46),
            ("F3", 15, 50, 7),
        ]
    solve_facets(prefix, facets)
