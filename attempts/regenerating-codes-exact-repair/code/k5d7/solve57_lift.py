"""Restricted (8,5,7) Shannon LP as in solve57.py, optionally with the lifted inequality
123 a + 142 b >= 34 (conditioning lift of the certified (n,4,6) facet 89 a + 142 b >= 34)
added as one extra row on the storage/bandwidth coordinates.  Floating point screen.

Usage: python3 solve57_lift.py <prefix> {0|1}
"""
import sys
import time
import numpy as np
from scipy.sparse import coo_matrix, vstack, csr_matrix
from scipy.optimize import linprog

prefix, use_lift = sys.argv[1], int(sys.argv[2])
n, k, nk, ns, empty_id, full_id, node_id, edge_id, nm = [
    int(x) for x in open(prefix + "_meta.txt").read().split()]
ineqs = np.fromfile(prefix + "_ineqs.bin", dtype=np.int32).reshape(-1, 4)
monos = np.fromfile(prefix + "_monos.bin", dtype=np.int32).reshape(-1, 2)
rs = np.arange(ns, dtype=np.int32)
rm = np.arange(ns, ns + nm, dtype=np.int32)
rows = np.concatenate([rs, rs, rs, rs, rm, rm])
cols = np.concatenate([ineqs[:, 0], ineqs[:, 3], ineqs[:, 1], ineqs[:, 2], monos[:, 0], monos[:, 1]])
data = np.concatenate([np.ones(2 * ns), -np.ones(2 * ns), np.ones(nm), -np.ones(nm)])
A = coo_matrix((data, (rows, cols)), shape=(ns + nm, nk)).tocsr()
b = np.zeros(ns + nm)
if use_lift:
    # -(123 h(W0) + 142 h(S01) - 34 h(full)) <= 0
    extra = np.zeros(nk)
    extra[node_id], extra[edge_id], extra[full_id] = -123.0, -142.0, 34.0
    A = vstack([A, csr_matrix(extra)]).tocsc()
    b = np.zeros(A.shape[0])
bounds = [(0.0, 1.0)] * nk
bounds[empty_id] = (0.0, 0.0)
bounds[full_id] = (1.0, 1.0)
for label, wa, wb, tgt in [("mid23", 135, 230, 42), ("mid34", 528, 547, 142)]:
    c = np.zeros(nk)
    c[node_id], c[edge_id] = wa, wb
    t0 = time.time()
    res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method="highs-ipm")
    print(f"lift={use_lift} {label}: min {res.fun:.8f} target {tgt} gap {tgt-res.fun:.8f} "
          f"at a={res.x[node_id]:.6f} b={res.x[edge_id]:.6f} lift-slack="
          f"{123*res.x[node_id]+142*res.x[edge_id]-34:.6f} [{time.time()-t0:.1f}s]", flush=True)
