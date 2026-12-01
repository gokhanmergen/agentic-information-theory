"""
Exports ALL exact rational Shannon dual certificates (with explicit raw subset witnesses
(X, a, b) for submodularity and (X, Y) with X subseteq Y for monotonicity) to
attempts/regenerating-codes-exact-repair/code/certificates/*.json, so that
verify_certificates.py can independently verify every single certificate from scratch
using ONLY Python stdlib and fractions.Fraction!
"""

import json
import os
import struct
import time
from fractions import Fraction
from math import gcd
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from extract_sparse_dual import exact_rational_solve
from verify_certificates import ExactVerifier


def export_cert(prefix: str, w_alpha: int, w_beta: int, target_rhs: int, label: str, E_max=None, slack_tol=1e-7):
    t0 = time.time()
    vals = [int(x) for x in open(prefix + "_meta.txt").read().split()]
    n, k, n_orb, n_ineq, empty_id, full_id, node_id, edge_id, n_mono = vals
    orbits = np.fromfile(prefix + "_orbits.bin", dtype=np.uint64)
    ineqs = np.fromfile(prefix + "_ineqs.bin", dtype=np.int32).reshape(-1, 4)
    monos = np.fromfile(prefix + "_monos.bin", dtype=np.int32).reshape(-1, 2)

    # Read witnesses: each entry is (uint64 X, int32 a, int32 b) = 16 bytes
    wit_bytes = open(prefix + "_witness.bin", "rb").read()
    assert len(wit_bytes) == n_ineq * 16

    if E_max is not None:
        edge_bits = [(j, n + j*(n-1) + (i if i < j else i - 1)) for j in range(n) for i in range(n) if i != j]
        e_cnt = np.zeros(n_orb, dtype=np.int32)
        for oid, m in enumerate(orbits):
            if oid == full_id:
                continue
            mm = int(m)
            e_cnt[oid] = sum(1 for j, b in edge_bits if ((mm >> b) & 1) and not ((mm >> j) & 1))
        keep = np.where(e_cnt <= E_max)[0]
    else:
        keep = np.arange(n_orb, dtype=np.int32)

    remap = np.full(n_orb, -1, dtype=np.int32)
    remap[keep] = np.arange(len(keep), dtype=np.int32)
    s_ok_idx = np.where((remap[ineqs[:,0]] >= 0) & (remap[ineqs[:,1]] >= 0) & (remap[ineqs[:,2]] >= 0) & (remap[ineqs[:,3]] >= 0))[0]
    m_ok_idx = np.where((remap[monos[:,0]] >= 0) & (remap[monos[:,1]] >= 0))[0]
    sub, mon = remap[ineqs[s_ok_idx]], remap[monos[m_ok_idx]]
    ns, nm, nk = len(sub), len(mon), len(keep)

    rs, rm = np.arange(ns, dtype=np.int32), np.arange(ns, ns + nm, dtype=np.int32)
    rows = np.concatenate([rs, rs, rs, rs, rm, rm])
    cols = np.concatenate([sub[:,0], sub[:,3], sub[:,1], sub[:,2], mon[:,0], mon[:,1]])
    data = np.concatenate([np.ones(ns), np.ones(ns), -np.ones(ns), -np.ones(ns), np.ones(nm), -np.ones(nm)])
    A_ub = coo_matrix((data, (rows, cols)), shape=(ns + nm, nk)).tocsc()
    r_empty, r_full, r_node, r_edge = int(remap[empty_id]), int(remap[full_id]), int(remap[node_id]), int(remap[edge_id])

    # Solve primal with highs-ipm (or highs-ds if tiny) to filter tight constraints
    c_p = np.zeros(nk)
    c_p[r_node] = float(w_alpha)
    c_p[r_edge] = float(w_beta)
    bounds_p = [(0.0, 1.0)] * nk
    bounds_p[r_empty] = (0.0, 0.0)
    bounds_p[r_full] = (1.0, 1.0)
    res_p = linprog(c_p, A_ub=A_ub, b_ub=np.zeros(ns + nm), bounds=bounds_p, method="highs-ipm")
    assert res_p.success and abs(res_p.fun - target_rhs) < 1e-6, f"Primal failed: {res_p.fun} vs {target_rhs}"

    AT = A_ub.T.tocsc()
    keep_rows = [j for j in range(nk) if j != r_empty]
    row_map = {orig: new_i for new_i, orig in enumerate(keep_rows)}
    b_eq = np.zeros(len(keep_rows))
    b_eq[row_map[r_node]] = -float(w_alpha)
    b_eq[row_map[r_edge]] = -float(w_beta)
    b_eq[row_map[r_full]] = float(target_rhs)
    A_eq = AT[keep_rows, :].tocsc()

    slacks = -(A_ub @ res_p.x)
    res_d = None
    # Use slacks <= 1e-5 directly (we want the genuinely SPARSEST L1-min dual across ALL tight columns!)
    for tol_try in [1e-5, 1e-3]:
        cand_cols = np.where(slacks <= tol_try)[0]
        if len(cand_cols) == 0:
            continue
        res_d = linprog(np.ones(len(cand_cols)), A_eq=A_eq[:, cand_cols].tocsc(), b_eq=b_eq, bounds=(0.0, None), method="highs-ds")
        if res_d.success:
            break
    assert res_d is not None and res_d.success, f"L1 dual failed for {label}"

    supp_local = np.where(res_d.x > 1e-9)[0]
    supp_sub = cand_cols[supp_local]

    # Fast exact rational recovery: first try rational snapping (instant!) and check exact 0/1 residual;
    # fall back to exact Gaussian elimination over Q only if snapping has nonzero residual!
    def check_exact(u_cand):
        if any(q < 0 for q in u_cand):
            return False
        bal = [Fraction(0)] * n_orb
        bal[node_id] += Fraction(w_alpha)
        bal[edge_id] += Fraction(w_beta)
        for q, r_sub in zip(u_cand, supp_sub):
            if q == 0:
                continue
            if r_sub < ns:
                oX, o1, o2, o12 = ineqs[int(s_ok_idx[r_sub])]
                bal[oX] += q; bal[o12] += q; bal[o1] -= q; bal[o2] -= q
            else:
                m0, m1 = monos[int(m_ok_idx[r_sub - ns])]
                bal[m0] += q; bal[m1] -= q
        for j in range(n_orb):
            if j == empty_id:
                continue
            elif j == full_id:
                if bal[j] != Fraction(target_rhs):
                    return False
            else:
                if bal[j] != Fraction(0):
                    return False
        return True

    u_exact = None
    for max_den in [100, 10000, 1000000]:
        u_try = [Fraction(float(res_d.x[i])).limit_denominator(max_den) for i in supp_local]
        if check_exact(u_try):
            u_exact = u_try
            break
    if u_exact is None:
        A_dense = A_eq[:, supp_sub].toarray()
        active_rows = [i for i in range(len(keep_rows)) if b_eq[i] != 0 or np.any(A_dense[i] != 0)]
        u_exact = exact_rational_solve(np.round(A_dense[active_rows]).astype(int), np.round(b_eq[active_rows]).astype(int))
        assert u_exact is not None and check_exact(u_exact), f"Exact solve failed for {label}"

    # Compute common denominator
    den = 1
    for q in u_exact:
        if q > 0:
            den = den * q.denominator // gcd(den, q.denominator)

    # Build explicit witnesses for JSON
    V = ExactVerifier(n, k)
    sub_list = []
    mono_list = []
    for q, r_sub in zip(u_exact, supp_sub):
        assert q >= 0
        if q == 0:
            continue
        w_int = int(q * den)
        if r_sub < ns:
            orig_i = int(s_ok_idx[r_sub])
            X_mask, a, b = struct.unpack_from("<Qii", wit_bytes, orig_i * 16)
            sub_list.append({"weight": w_int, "X": int(X_mask), "a": int(a), "b": int(b)})
        else:
            orig_m = int(m_ok_idx[r_sub - ns])
            m0, m1 = int(monos[orig_m, 0]), int(monos[orig_m, 1])
            X_mask = int(orbits[m0])
            target_canon = V.canonical(int(orbits[m1]))
            # Find v such that canonical(close(X | (1<<v))) == target_canon
            found_Y = None
            for v in range(V.nvars):
                if not ((X_mask >> v) & 1):
                    Y_cand = V.close(X_mask | (1 << v))
                    if V.canonical(Y_cand) == target_canon:
                        found_Y = Y_cand
                        break
            assert found_Y is not None and (X_mask & found_Y) == X_mask
            mono_list.append({"weight": w_int, "X": X_mask, "Y": int(found_Y)})

    os.makedirs("attempts/regenerating-codes-exact-repair/code/certificates", exist_ok=True)
    out_path = f"attempts/regenerating-codes-exact-repair/code/certificates/{label}.json"
    cert = {
        "label": label,
        "n": n,
        "k": k,
        "d": n - 1,
        "w_alpha": w_alpha,
        "w_beta": w_beta,
        "rhs": target_rhs,
        "denom": den,
        "submodularity": sub_list,
        "monotonicity": mono_list,
    }
    with open(out_path, "w") as f:
        json.dump(cert, f, indent=2)
    print(f"Exported {label} [{time.time()-t0:.2f}s]: {w_alpha}*a + {w_beta}*b >= {target_rhs} (D={den}, {len(sub_list)} sub + {len(mono_list)} mono)", flush=True)


if __name__ == "__main__":
    specs = [
        ("attempts/regenerating-codes-exact-repair/code/cache/4_3_T2", 4, 6, 3, "4_3_F1", None),
        ("attempts/regenerating-codes-exact-repair/code/cache/5_3_T2", 7, 17, 5, "5_3_F1", None),
        ("attempts/regenerating-codes-exact-repair/code/cache/6_3_T2", 10, 34, 7, "6_3_F1", None),
        ("attempts/regenerating-codes-exact-repair/code/cache/5_4_T3", 15, 10, 6, "5_4_F1", None),
        ("attempts/regenerating-codes-exact-repair/code/cache/5_4_T3", 5, 10, 3, "5_4_F2", None),
        ("attempts/regenerating-codes-exact-repair/code/cache/6_4_T3", 44, 49, 17, "6_4_F1", 6),
        ("attempts/regenerating-codes-exact-repair/code/cache/6_4_T3", 16, 46, 9, "6_4_F2", 6),
        ("attempts/regenerating-codes-exact-repair/code/cache/7_4_T3", 89, 142, 34, "7_4_F1", 6),
        ("attempts/regenerating-codes-exact-repair/code/cache/7_4_T3", 11, 42, 6, "7_4_F2", 6),
        ("attempts/regenerating-codes-exact-repair/code/cache/7_5_T3", 15, 50, 7, "7_5_F3", 6),
    ]
    import sys
    only = set(sys.argv[1:])
    for prefix, wa, wb, rhs, label, emax in specs:
        if only and label not in only:
            continue
        export_cert(prefix, wa, wb, rhs, label, E_max=emax)
