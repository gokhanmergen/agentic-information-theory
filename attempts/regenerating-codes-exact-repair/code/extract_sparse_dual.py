"""
Extract ULTRA-SPARSE exact rational (fractions.Fraction) dual proofs of Shannon-type
outer bounds for exact-repair regenerating codes!

Given (prefix, w_alpha, w_beta, target_rhs):
1. First find a feasible dual solution (or solve primal with highs-ipm / highs-ds to get active support).
2. Solve the L1-minimizing dual LP:
     min  sum_r u_r
     s.t. A_ub^T u = -c  (on all orbits except empty_id and full_id)
          (A_ub^T u)[full_id] = target_rhs
          u >= 0
   Notice: since primal is min c^T x s.t. A_ub x <= 0, x[empty]=0, x[full]=1,
   any u >= 0 with:
     sum_r u_r * (-A_ub[r, :])  +  c  =  target_rhs * e_full + c_empty * e_empty
   WAIT: check signs!
   In our matrix A_ub:
     Each submodularity row r encodes:   h(oX) + h(o12) - h(o1) - h(o2) <= 0
     Each monotonicity row r encodes:    h(m0) - h(m1) <= 0
   So for u >= 0, we have:
     0 >= u^T (A_ub x) = (A_ub^T u)^T x
   Thus:
     c^T x >= c^T x + (A_ub^T u)^T x = (c + A_ub^T u)^T x.
   If (c + A_ub^T u)[j] == 0 for ALL j not in {empty_id, full_id},
   and (c + A_ub^T u)[full_id] == target_rhs (note c[full_id] = 0),
   then for EVERY feasible x (with x[empty]=0, x[full]=1):
     c^T x >= target_rhs * x[full] + (c + A_ub^T u)[empty] * x[empty] = target_rhs!!
   Even better: if (c + A_ub^T u)[j] >= 0 for all j != empty_id (since h(j) >= 0!),
   that's ALSO valid (just uses h(j) >= 0)!
   For exact equality without even needing h(j) >= 0 on interior orbits, we enforce:
     (A_ub^T u)[j] == -c[j]   for all j not in {empty_id, full_id}
     (A_ub^T u)[full_id] == target_rhs.
3. Lift the sparse basic solution u to EXACT fractions.Fraction via exact Gaussian elimination
   (or rational reconstruction + exact residual verification) so residual == 0/1 identically!
"""

import time
import sys
from fractions import Fraction
from math import gcd
import numpy as np
from scipy.sparse import coo_matrix, vstack
from scipy.optimize import linprog
from solve_restricted import RestrictedShannonLP


def exact_rational_solve(A_sub_int, b_int):
    """
    Solve A_sub_int @ u = b_int exactly over Q (A_sub_int has shape m x k, k <= m, full column rank or find basic solution).
    Actually simpler: we pass the columns of A_eq corresponding to support S (size ~20-100),
    and solve A_S @ u_S = b exactly over Q using Fraction Gaussian elimination!
    """
    # Convert to list of lists of Fraction
    m, k = A_sub_int.shape
    M = [[Fraction(int(A_sub_int[i, j])) for j in range(k)] + [Fraction(int(b_int[i]))] for i in range(m)]
    piv_cols = []
    r = 0
    for c in range(k):
        piv = None
        for i in range(r, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(k + 1)]
        piv_cols.append(c)
        r += 1
    # Check consistency
    for i in range(r, m):
        if M[i][k] != 0:
            return None
    if len(piv_cols) != k:
        # Underdetermined (free vars exist) - set free vars to 0 if that keeps nonneg, or return None
        u = [Fraction(0)] * k
        for row_idx, col_idx in enumerate(piv_cols):
            u[col_idx] = M[row_idx][k]
        return u
    u = [Fraction(0)] * k
    for row_idx, col_idx in enumerate(piv_cols):
        u[col_idx] = M[row_idx][k]
    return u


def decode_orbit_fmt(n, mask):
    edge_idx = {}
    idx = n
    for j in range(n):
        for i in range(n):
            if i != j:
                edge_idx[(j, i)] = idx
                idx += 1
    nodes = [i for i in range(n) if (mask >> i) & 1]
    edges = [(j, i) for (j, i), b in edge_idx.items() if ((mask >> b) & 1) and not ((mask >> j) & 1)]
    if len(nodes) == n:
        return "ALL"
    if not nodes and not edges:
        return "EMPTY"
    s = ""
    if nodes:
        s += "W" + "".join(str(x) for x in nodes)
    if edges:
        if s:
            s += "+"
        s += ",".join(f"{j}->{i}" for j, i in edges)
    return s


def extract_sparse_dual(prefix: str, w_alpha: int, w_beta: int, target_rhs: int, label: str = "", use_ipm_filter: bool = False):
    t0 = time.time()
    lp = RestrictedShannonLP(prefix)
    n_orb = lp.n_orb
    n_rows = lp.A_ub.shape[0]

    # Build A_eq = A_ub^T with empty_id removed (keep all other n_orb - 1 rows)
    AT = lp.A_ub.T.tocsc()
    keep_rows = [j for j in range(n_orb) if j != lp.empty_id]
    row_map = {orig: new_i for new_i, orig in enumerate(keep_rows)}

    b_eq = np.zeros(len(keep_rows))
    b_eq[row_map[lp.node_id]] = -float(w_alpha)
    b_eq[row_map[lp.edge_id]] = -float(w_beta)
    b_eq[row_map[lp.full_id]] = float(target_rhs)

    A_eq = AT[keep_rows, :].tocsc()

    # Optional: if huge (like 6_4_T3 with 158k cols), first solve primal with highs-ipm to get active constraints
    # OR solve dual directly with highs-ds / highs-ipm!
    # Wait: if we solve primal with highs-ipm, any constraint with slack > 1e-4 at the primal optimum
    # MUST have dual multiplier 0 by complementary slackness!!
    # Let's check! If we filter to tight constraints (slack <= 1e-5 at primal opt) FIRST,
    # 158,000 columns drops to ~3,000 columns, and then L1-min simplex runs in 0.2 SECONDS!!
    if use_ipm_filter:
        c_p = np.zeros(n_orb)
        c_p[lp.node_id] = float(w_alpha)
        c_p[lp.edge_id] = float(w_beta)
        bounds_p = [(0.0, 1.0)] * n_orb
        bounds_p[lp.empty_id] = (0.0, 0.0)
        bounds_p[lp.full_id] = (1.0, 1.0)
        res_p = linprog(c_p, A_ub=lp.A_ub, b_ub=lp.b_ub, bounds=bounds_p, method="highs-ipm")
        assert res_p.success
        assert abs(res_p.fun - target_rhs) < 1e-6, f"Primal opt {res_p.fun} != target {target_rhs}"
        slacks = -(lp.A_ub @ res_p.x)  # >= 0
        cand_cols = np.where(slacks <= 1e-5)[0]
        print(f"  [{label}] IPM primal opt={res_p.fun:.10f} in {time.time()-t0:.2f}s; tight cols={len(cand_cols)}/{n_rows}", flush=True)
    else:
        cand_cols = np.arange(n_rows)

    A_sub = A_eq[:, cand_cols].tocsc()
    c_l1 = np.ones(len(cand_cols))
    res_d = linprog(c_l1, A_eq=A_sub, b_eq=b_eq, bounds=(0.0, None), method="highs-ds")
    if not res_d.success:
        # Fallback: relax slack threshold to 1e-3 or all cols
        print(f"  [{label}] Tight-col L1 failed ({res_d.message}), relaxing threshold...", flush=True)
        slacks = -(lp.A_ub @ res_p.x)
        cand_cols = np.where(slacks <= 1e-2)[0]
        A_sub = A_eq[:, cand_cols].tocsc()
        c_l1 = np.ones(len(cand_cols))
        res_d = linprog(c_l1, A_eq=A_sub, b_eq=b_eq, bounds=(0.0, None), method="highs-ds")
        assert res_d.success, f"Dual L1 failed: {res_d.message}"

    u_float = res_d.x
    supp_local = np.where(u_float > 1e-9)[0]
    supp_orig = cand_cols[supp_local]
    print(f"  [{label}] L1-min dual found in {time.time()-t0:.2f}s: support size = {len(supp_orig)}, sum(u) = {res_d.fun:.6f}", flush=True)

    # Exact rational verification over Q!
    # Restrict rows to only orbits touched by supp_orig U {node_id, edge_id, full_id}
    A_dense = A_eq[:, supp_orig].toarray()
    # Keep only nonzero rows (or rows with nonzero b_eq)
    active_rows = [i for i in range(len(keep_rows)) if b_eq[i] != 0 or np.any(A_dense[i] != 0)]
    A_rat = np.round(A_dense[active_rows]).astype(int)
    b_rat = np.round(b_eq[active_rows]).astype(int)

    u_exact = exact_rational_solve(A_rat, b_rat)
    if u_exact is None or any(q < 0 for q in u_exact):
        # Snap floats to fractions and verify exact residual!
        print(f"  [{label}] Gaussian elim returned non-unique/neg, trying rational snap...", flush=True)
        u_exact = [Fraction(float(u_float[i])).limit_denominator(100000) for i in supp_local]

    # INDEPENDENT EXACT VERIFICATION across ALL n_orb orbits!
    balance = [Fraction(0)] * n_orb
    balance[lp.node_id] += Fraction(w_alpha)
    balance[lp.edge_id] += Fraction(w_beta)
    for mult, r_orig in zip(u_exact, supp_orig):
        assert mult >= 0, f"Negative multiplier {mult}!"
        if r_orig < lp.n_ineq:
            oX, o1, o2, o12 = lp.ineqs[r_orig]
            # row is +h(oX) + h(o12) - h(o1) - h(o2) <= 0
            balance[oX] += mult
            balance[o12] += mult
            balance[o1] -= mult
            balance[o2] -= mult
        else:
            m0, m1 = lp.monos[r_orig - lp.n_ineq]
            # row is +h(m0) - h(m1) <= 0
            balance[m0] += mult
            balance[m1] -= mult

    # Check exact identity!
    ok = True
    for j in range(n_orb):
        if j == lp.empty_id:
            continue
        elif j == lp.full_id:
            if balance[j] != Fraction(target_rhs):
                print(f"  ERROR at full_id: got {balance[j]}, expected {target_rhs}")
                ok = False
        else:
            if balance[j] != Fraction(0):
                print(f"  ERROR at orbit {j}: residual {balance[j]}")
                ok = False
    assert ok, "EXACT RATIONAL VERIFICATION FAILED!"

    # Clear denominators to print clean integer certificate!
    den = 1
    for q in u_exact:
        den = den * q.denominator // gcd(den, q.denominator)
    nnz_terms = [(int(q * den), int(r_orig)) for q, r_orig in zip(u_exact, supp_orig) if q > 0]
    print(f"  [{label}] *** EXACT RATIONAL CERTIFICATE VERIFIED (0 RESIDUAL)!! ***")
    print(f"  [{label}]   Proves: {w_alpha}*alpha + {w_beta}*beta >= {target_rhs}  (common denom D={den}, {len(nnz_terms)} inequalities, sum_int={sum(m for m,_ in nnz_terms)})")
    if len(nnz_terms) <= 60:
        for mult_int, r_orig in sorted(nnz_terms, key=lambda t: (-t[0], t[1])):
            if r_orig < lp.n_ineq:
                oX, o1, o2, o12 = lp.ineqs[r_orig]
                sX = decode_orbit_fmt(lp.n, int(lp.orbits[oX]))
                s1 = decode_orbit_fmt(lp.n, int(lp.orbits[o1]))
                s2 = decode_orbit_fmt(lp.n, int(lp.orbits[o2]))
                s12 = decode_orbit_fmt(lp.n, int(lp.orbits[o12]))
                print(f"    +{mult_int:3d} * [ h({s1}) + h({s2}) - h({s12}) - h({sX}) >= 0 ]")
            else:
                m0, m1 = lp.monos[r_orig - lp.n_ineq]
                s0 = decode_orbit_fmt(lp.n, int(lp.orbits[m0]))
                s1 = decode_orbit_fmt(lp.n, int(lp.orbits[m1]))
                print(f"    +{mult_int:3d} * [ h({s1}) - h({s0}) >= 0 ]")
    return den, nnz_terms


if __name__ == "__main__":
    print("=== k = 3 FAMILY ===")
    extract_sparse_dual("attempts/regenerating-codes-exact-repair/code/cache/5_3_T2", 7, 17, 5, "5_3_F1", use_ipm_filter=False)
    extract_sparse_dual("attempts/regenerating-codes-exact-repair/code/cache/6_3_T2", 10, 34, 7, "6_3_F1", use_ipm_filter=False)
    print("\n=== k = 4 FAMILY ===")
    extract_sparse_dual("attempts/regenerating-codes-exact-repair/code/cache/5_4_T3", 5, 10, 3, "5_4_F2", use_ipm_filter=True)
    extract_sparse_dual("attempts/regenerating-codes-exact-repair/code/cache/5_4_T3", 15, 10, 6, "5_4_F1", use_ipm_filter=True)
    extract_sparse_dual("attempts/regenerating-codes-exact-repair/code/cache/6_4_T3", 16, 46, 9, "6_4_F2", use_ipm_filter=True)
    extract_sparse_dual("attempts/regenerating-codes-exact-repair/code/cache/6_4_T3", 44, 49, 17, "6_4_F1", use_ipm_filter=True)
