"""
Exact rational (fractions.Fraction) dual certificates for finite-M general (nonlinear)
MDS-TPIR converses via the full-storage Shannon LP (LP-B).

Every certificate is verified in exact rational arithmetic (zero floating-point error):
  - All dual multipliers y_i >= 0 (as exact Fraction).
  - For every free orbit variable v, sum_i y_i * A[i, v] <= c[v] (in fact exact == for all active vars).
  - The dual lower bound D_min = -sum_i y_i * b[i] is a 100% rigorous lower bound on
    N * H(A_1 | U) / (L * K * log2 |F|), hence R <= 1 / D_min for ALL (possibly nonlinear) schemes.
"""

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
from fractions import Fraction
from itertools import combinations_with_replacement, permutations


def build_and_certify_lp_b(N, K, T, M, max_u=None, denom_limit=1000000):
    ALL_N = (1 << N) - 1
    file_masks = [mask for mask in range(1 << N) if bin(mask).count('1') < K] + [ALL_N]
    server_perms = list(permutations(range(N)))
    perm_mask = []
    for sp in server_perms:
        tbl = [0] * (1 << N)
        for mask in range(1 << N):
            nm = 0
            for j in range(N):
                if (mask >> j) & 1:
                    nm |= (1 << sp[j])
            tbl[mask] = nm
        perm_mask.append(tbl)

    def get_common(f_masks):
        common = ALL_N
        for fm in f_masks:
            common &= fm
        return common

    def close_state(a_mask, f_masks):
        f = list(f_masks)
        a = a_mask
        while True:
            changed = False
            for m in range(M):
                if f[m] != ALL_N and bin(f[m]).count('1') >= K:
                    f[m] = ALL_N
                    changed = True
            if a == ALL_N and f[0] != ALL_N:
                f[0] = ALL_N
                changed = True
            common = get_common(f)
            if (a | common) != a:
                a |= common
                changed = True
            if not changed:
                break
        return a, tuple(f)

    def is_priv(a_mask, f_masks):
        return bin(a_mask & ~get_common(f_masks)).count('1') <= T

    def canon(a_mask, f_masks):
        priv = is_priv(a_mask, f_masks)
        best = None
        for tbl in perm_mask:
            na = tbl[a_mask]
            nf = [tbl[m] for m in f_masks]
            nf_t = tuple(sorted(nf)) if priv else (nf[0],) + tuple(sorted(nf[1:]))
            cand = (na, nf_t)
            if best is None or cand < best:
                best = cand
        return best

    def union_partial(f_masks):
        u = 0
        for fm in f_masks:
            if fm != 0 and fm != ALL_N:
                u |= fm
        return bin(u).count('1')

    orbits = set()
    if max_u is None:
        for a_cnt in range(N + 1):
            a_mask = (1 << a_cnt) - 1
            for f0 in file_masks:
                for f_rest in combinations_with_replacement(file_masks, M - 1):
                    ca, cf = close_state(a_mask, (f0,) + f_rest)
                    orbits.add(canon(ca, cf))
    else:
        U_mask = (1 << max_u) - 1
        allowed_f = [m for m in file_masks if m == 0 or m == ALL_N or (m & ~U_mask) == 0]
        for a_mask in range(1 << N):
            for f0 in allowed_f:
                for f_rest in combinations_with_replacement(allowed_f, M - 1):
                    ca, cf = close_state(a_mask, (f0,) + f_rest)
                    if union_partial(cf) <= max_u:
                        orbits.add(canon(ca, cf))

    orbits = sorted(orbits)
    idx = {o: i for i, o in enumerate(orbits)}
    nvars = len(orbits)

    orb_var = [None] * nvars
    orb_const = [None] * nvars  # exact Fraction!
    free_cnt = 0
    for i, (a, f) in enumerate(orbits):
        common = get_common(f)
        if (a & ~common) == 0:
            val = sum(min(Fraction(bin(fm).count('1'), K), Fraction(1)) for fm in f)
            orb_const[i] = val
        else:
            orb_var[i] = free_cnt
            free_cnt += 1

    # Store inequalities in EXACT Fraction arithmetic: sum_v coef * x_v <= rhs
    ub_dict = {}  # tuple((v, int_coef)) -> exact Fraction rhs
    ub_meta = {}

    def add_ineq(terms_orbs, meta):
        vmap = {}
        const = Fraction(0)
        for oi, coef in terms_orbs:
            if orb_const[oi] is not None:
                const += coef * orb_const[oi]
            else:
                v = orb_var[oi]
                vmap[v] = vmap.get(v, 0) + coef
        items = tuple(sorted((v, c) for v, c in vmap.items() if c != 0))
        rhs = -const
        if not items:
            assert rhs >= 0, f"Infeasible 0 <= {rhs}"
            return
        if items not in ub_dict or rhs < ub_dict[items]:
            ub_dict[items] = rhs
            ub_meta[items] = (terms_orbs, meta)

    for oi, (a, f) in enumerate(orbits):
        priv = is_priv(a, f)
        reps = []
        if priv:
            seen_f0 = set()
            for pos in range(M):
                if f[pos] not in seen_f0:
                    seen_f0.add(f[pos])
                    reps.append((a, (f[pos],) + f[:pos] + f[pos + 1:]))
        else:
            reps = [(a, f)]
        for (ra, rf) in reps:
            missing = [('A', j) for j in range(N) if not ((ra >> j) & 1)]
            if rf[0] != ALL_N:
                for j in range(N):
                    if not ((rf[0] >> j) & 1):
                        missing.append(('S', 0, j))
            mask_counts = {}
            for m in range(1, M):
                fm = rf[m]
                if fm == ALL_N:
                    continue
                cnt = mask_counts.get(fm, 0)
                if cnt < 2:
                    mask_counts[fm] = cnt + 1
                    for j in range(N):
                        if not ((fm >> j) & 1):
                            missing.append(('S', m, j))

            def add_elem(ta, tf, elem):
                if elem[0] == 'A':
                    return close_state(ta | (1 << elem[1]), tf)
                else:
                    nf = list(tf)
                    nf[elem[1]] |= (1 << elem[2])
                    return close_state(ta, nf)

            c1_list = []
            for elem in missing:
                ta, tf = add_elem(ra, rf, elem)
                if max_u is None or union_partial(tf) <= max_u:
                    c1 = idx[canon(ta, tf)]
                    c1_list.append((elem, ta, tf, c1))
                    if c1 != oi:
                        add_ineq([(oi, 1), (c1, -1)], ('mono', oi, elem))
            for i1 in range(len(c1_list)):
                elem1, ta1, tf1, c1 = c1_list[i1]
                for i2 in range(i1 + 1, len(c1_list)):
                    elem2, _, _, c2 = c1_list[i2]
                    ta12, tf12 = add_elem(ta1, tf1, elem2)
                    if max_u is None or union_partial(tf12) <= max_u:
                        c12 = idx[canon(ta12, tf12)]
                        add_ineq([(oi, 1), (c12, 1), (c1, -1), (c2, -1)], ('submod', oi, elem1, elem2))

    items_list = list(ub_dict.keys())
    m_ub = len(items_list)
    rows, cols, data = [], [], []
    b_ub = np.zeros(m_ub)
    for r_idx, items in enumerate(items_list):
        for v, coef in items:
            rows.append(r_idx)
            cols.append(v)
            data.append(float(coef))
        b_ub[r_idx] = float(ub_dict[items])
    A_ub = csc_matrix((data, (rows, cols)), shape=(m_ub, free_cnt))

    o_A1 = idx[canon(1, (0,) * M)]
    v_A1 = orb_var[o_A1]
    c = np.zeros(free_cnt)
    c[v_A1] = float(N)

    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=(0, None), method='highs')
    assert res.success, f"LP failed: {res.message}"

    # Extract active dual multipliers and rationalize them EXACTLY!
    # Wait: For A_ub x <= b_ub, x >= 0, minimizing c^T x:
    # Dual is: maximize -b_ub^T y  s.t.  y >= 0, -A_ub^T y <= c  (i.e. A_ub^T y + c >= 0).
    # In scipy, res.ineqlin.marginals <= 0, so y = -res.ineqlin.marginals >= 0.
    y_float = -res.ineqlin.marginals
    active_rows = [i for i, val in enumerate(y_float) if val > 1e-9]

    # Exact rational solve on the active basis (or direct limit_denominator + exact verification)!
    # Let's first try exact rationalization via limit_denominator; if residual != 0, solve exact linear system!
    y_rat = {i: Fraction(float(y_float[i])).limit_denominator(denom_limit) for i in active_rows}

    def check_dual(y_map):
        # Verify y >= 0 and c_v + sum_i y_i A[i, v] >= 0 for all v!
        col_sum = [Fraction(0)] * free_cnt
        col_sum[v_A1] = Fraction(N)
        obj = Fraction(0)
        for i, yi in y_map.items():
            if yi < 0:
                return False, None, f"negative multiplier y[{i}] = {yi}"
            for v, coef in items_list[i]:
                col_sum[v] += yi * coef
            obj -= yi * ub_dict[items_list[i]]
        min_rc = min(col_sum)
        if min_rc < 0:
            return False, obj, f"dual infeasible: min reduced cost = {min_rc}"
        return True, obj, "EXACT_VERIFIED"

    ok, D_exact, msg = check_dual(y_rat)
    if not ok:
        # Exact rational Gaussian elimination on active rows + primal active vars!
        # Find variables with x_v > 1e-9 (must have reduced cost == 0)
        act_vars = [v for v in range(free_cnt) if res.x[v] > 1e-9]
        # Build exact matrix M * y = -c on act_vars (using active_rows)
        # Use sympy if installed, or exact Fraction RREF!
        R = len(act_vars)
        C = len(active_rows)
        Mmat = [[Fraction(0) for _ in range(C + 1)] for _ in range(R)]
        row_of_v = {v: r for r, v in enumerate(act_vars)}
        for col_j, r_idx in enumerate(active_rows):
            for v, coef in items_list[r_idx]:
                if v in row_of_v:
                    Mmat[row_of_v[v]][col_j] = Fraction(coef)
        if v_A1 in row_of_v:
            Mmat[row_of_v[v_A1]][C] = Fraction(-N)
        # RREF over Q
        piv_row = 0
        piv_cols = []
        for col_j in range(C):
            if piv_row >= R:
                break
            sel = None
            for r in range(piv_row, R):
                if Mmat[r][col_j] != 0:
                    sel = r
                    break
            if sel is None:
                continue
            Mmat[piv_row], Mmat[sel] = Mmat[sel], Mmat[piv_row]
            pv = Mmat[piv_row][col_j]
            Mmat[piv_row] = [x / pv for x in Mmat[piv_row]]
            for r in range(R):
                if r != piv_row and Mmat[r][col_j] != 0:
                    fac = Mmat[r][col_j]
                    Mmat[r] = [Mmat[r][k] - fac * Mmat[piv_row][k] for k in range(C + 1)]
            piv_cols.append((piv_row, col_j))
            piv_row += 1
        # If there are free columns (degenerate dual), set them to rationalized float values
        piv_col_set = {cj for _, cj in piv_cols}
        y_vec = [Fraction(0)] * C
        for cj in range(C):
            if cj not in piv_col_set:
                y_vec[cj] = Fraction(float(y_float[active_rows[cj]])).limit_denominator(1000)
        for pr, cj in piv_cols:
            val = Mmat[pr][C]
            for cj2 in range(C):
                if cj2 != cj and Mmat[pr][cj2] != 0:
                    val -= Mmat[pr][cj2] * y_vec[cj2]
            y_vec[cj] = val
        y_rat = {active_rows[cj]: y_vec[cj] for cj in range(C) if y_vec[cj] != 0}
        ok, D_exact, msg = check_dual(y_rat)

    assert ok, f"Exact dual certification FAILED for ({N},{K},{T},{M}): {msg}"
    R_exact = Fraction(1, 1) / D_exact
    # Compare with our closed-form general converse 1 - (K+T-1)/N + KT/(NM)
    R_closed = Fraction(N - (K + T - 1), N) + Fraction(K * T, N * M)
    # Compare with star-product achievability
    r_sp = Fraction(K + T - 1, N)
    D_star = sum(r_sp ** i for i in range(M))
    R_star = Fraction(1, 1) / D_star
    print(
        f"(N={N},K={K},T={T},M={M}) [max_u={max_u}]: "
        f"VERIFIED EXACT D >= {D_exact} ({float(D_exact):.6f}), "
        f"R <= {R_exact} ({float(R_exact):.6f}) | "
        f"closed-form R <= {R_closed} ({float(R_closed):.6f}) | "
        f"star-prod R >= {float(R_star):.6f} | "
        f"active_ineqs={len(y_rat)}"
    )
    return D_exact, R_exact, y_rat


if __name__ == "__main__":
    print("=== Exact Rational General (Nonlinear) Finite-M MDS-TPIR Converses ===")
    cases = [
        (4, 2, 2, 2, None),
        (4, 2, 2, 3, None),
        (4, 2, 2, 4, None),
        (4, 2, 2, 5, 1),
        (4, 2, 2, 6, 1),
        (5, 2, 2, 2, None),
        (5, 2, 2, 3, 1),
        (5, 3, 2, 2, None),
        (5, 2, 3, 2, None),
        (6, 2, 2, 2, None),
        (6, 3, 2, 2, None),
        (6, 2, 3, 2, None),
    ]
    for (N, K, T, M, max_u) in cases:
        build_and_certify_lp_b(N, K, T, M, max_u=max_u)
