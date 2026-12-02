"""Fast warm-started cutting-plane solver for large (T_max, E_max) Shannon LPs.
Starts with ALL monotonicity constraints + a compact seed of submodularity constraints
(all low-E submod + 2 submod per orbit), then adds top violated submodularity constraints
in batches using highs-ds (dual simplex, warm/fast on sparse active sets) or highs-ipm.
"""
import sys
import time
import numpy as np
from scipy.sparse import coo_matrix, vstack
from scipy.optimize import linprog

def build_sparse_sub(ineqs_sub, nk):
    ns = len(ineqs_sub)
    rs = np.arange(ns, dtype=np.int32)
    rows = np.concatenate([rs, rs, rs, rs])
    cols = np.concatenate([ineqs_sub[:,0], ineqs_sub[:,3], ineqs_sub[:,1], ineqs_sub[:,2]])
    data = np.concatenate([np.ones(ns), np.ones(ns), -np.ones(ns), -np.ones(ns)])
    return coo_matrix((data, (rows, cols)), shape=(ns, nk)).tocsc()

def build_sparse_mono(monos, nk):
    nm = len(monos)
    rm = np.arange(nm, dtype=np.int32)
    rows = np.concatenate([rm, rm])
    cols = np.concatenate([monos[:,0], monos[:,1]])
    data = np.concatenate([np.ones(nm), -np.ones(nm)])
    return coo_matrix((data, (rows, cols)), shape=(nm, nk)).tocsc()

def solve_cp(prefix, wa, wb, target, batch_size=15000, max_iters=40, tol=1e-7):
    t0 = time.time()
    vals = [int(x) for x in open(prefix + "_meta.txt").read().split()]
    n, k, n_orb, n_ineq, empty_id, full_id, node_id, edge_id, n_mono = vals
    ineqs = np.fromfile(prefix + "_ineqs.bin", dtype=np.int32).reshape(-1, 4)
    monos = np.fromfile(prefix + "_monos.bin", dtype=np.int32).reshape(-1, 2)
    nk = n_orb
    print(f"[CP] {prefix}: ({n},{k},{n-1}), {nk} orbits, {len(ineqs)} sub, {len(monos)} mono", flush=True)

    # Seed: all monos + small initial subset of submod (uniform stride ~20k rows)
    A_mono = build_sparse_mono(monos, nk)
    stride = max(1, len(ineqs) // 20000)
    active_mask = np.zeros(len(ineqs), dtype=bool)
    active_mask[::stride] = True
    # Also ensure every o12 == full_id inequality is included! (Often critical for k-reconstruction!)
    active_mask[ineqs[:, 3] == full_id] = True
    active_idx = np.where(active_mask)[0]
    A_sub = build_sparse_sub(ineqs[active_idx], nk)

    c = np.zeros(nk)
    c[node_id] = float(wa)
    c[edge_id] = float(wb)
    bounds = [(0.0, 1.0)] * nk
    bounds[empty_id] = (0.0, 0.0)
    bounds[full_id] = (1.0, 1.0)

    oX, o1, o2, o12 = ineqs[:, 0], ineqs[:, 1], ineqs[:, 2], ineqs[:, 3]

    for it in range(max_iters):
        ts = time.time()
        A_cur = vstack([A_sub, A_mono], format="csc")
        b_cur = np.zeros(A_cur.shape[0])
        res = linprog(c, A_ub=A_cur, b_ub=b_cur, bounds=bounds, method="highs-ds")
        assert res.success, f"LP failed at iter {it}: {res.message}"
        x = res.x
        # Check violations over ALL ineqs: x[oX] + x[o12] - x[o1] - x[o2] > tol
        viol = x[oX] + x[o12] - x[o1] - x[o2]
        viol[active_mask] = 0.0
        max_v = float(viol.max())
        n_viol = int((viol > tol).sum())
        gap = target - res.fun
        print(f"  it={it:2d}: rows={A_cur.shape[0]:6d}, fun={res.fun:.8f} (gap={gap:.8f}), n_viol={n_viol:6d}, max_v={max_v:.3e} [{time.time()-ts:.2f}s]", flush=True)
        if max_v <= tol:
            print(f"  CONVERGED in {time.time()-t0:.2f}s! ({wa}a + {wb}b >= {res.fun:.8f}, gap={gap:.8f}) at ({x[node_id]:.6f}, {x[edge_id]:.6f})", flush=True)
            return res, active_idx
        # Pick top batch_size violated constraints
        cand = np.where(viol > tol)[0]
        if len(cand) > batch_size:
            top = np.argpartition(viol[cand], -batch_size)[-batch_size:]
            add_idx = cand[top]
        else:
            add_idx = cand
        active_mask[add_idx] = True
        active_idx = np.concatenate([active_idx, add_idx])
        A_sub = vstack([A_sub, build_sparse_sub(ineqs[add_idx], nk)], format="csc")
    return res, active_idx

if __name__ == "__main__":
    prefix = sys.argv[1]
    wa, wb, target = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    solve_cp(prefix, wa, wb, target)
