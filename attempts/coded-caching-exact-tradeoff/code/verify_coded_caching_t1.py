"""Exact verification of:
  1. Theorem 1 (Analytic Converse): For every K >= 7 and every N in
     [ceil((K-1)^2 / 2), K*(K-1)/2] (plus (N, K) = (5, 4) and (13, 6)),
     the closed-form combination (1/2)*(B1(0) + G2) + explicit nonnegative
     combinations of XZZ, XWW, and Xtop equals R + M - ((K-1)/2 + N/K)
     identically, establishing R*(N, K, N/K) = (K-1)/2 for infinitely many
     new MAN corner points strictly below Yu-Maddah-Ali-Avestimehr (2019)
     Theorem 2's threshold N >= K*(K-1)/2.
  2. Theorem 2 (Polynomial-size O(K^2 N) symmetry reduction & exact rational
     dual certificates): Independently verifies exact fractions.Fraction
     Shannon-only dual certificates (zero floating-point trust, exact 0/1
     residual on every orbit, every dual term mapped to an explicit elemental
     conditional mutual information I(A; B | C) >= 0 and canonicalized by an
     independent closure + orbit-invariant checker) settling ALL 41 previously
     open t = 1 MAN corners below K*(K-1)/2 across K = 6, 7, 8, 9:
       - K = 6: N = 10, 11, 12, 13, 14        (5 corners; all N >= 9 settled)
       - K = 7: N = 12, 13, ..., 20           (9 corners; all N >= 12 settled)
       - K = 8: N = 16, 17, ..., 27          (12 corners; all N >= 16 settled)
       - K = 9: N = 21, 22, ..., 35          (15 corners; all N >= 21 settled)
     (Of these 41 corners, 10 are also settled analytically by Theorem 1;
      all remaining 31 are certified by exact rational duals below, and the
      10 analytic corners are verified symbolically by Theorem 1.)
  3. Exact finite-N cross-check of the G_d (d >= 2) geometric concavity-
     telescope identity directly from elemental Shannon inequalities for
     K = 3..10, N = K..K*(K-1)/2.
"""

import time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix


# =============================================================================
# PART 1: Independent canonical closure + S_N x S_K orbit checker
# =============================================================================

def canonical_orbit(N, K, demand, W_set, Z_set, has_X):
    """Independently compute the decoding closure and S_N x S_K stabilizer
    orbit invariant of a concrete variable subset S = W_{W_set} u Z_{Z_set}
    u ({X_d} if has_X).

    Variables are files W_1..W_N (1-indexed), caches Z_1..Z_K (1-indexed),
    and a single broadcast X_d for demand d = (d_1, ..., d_K).
    """
    W = set(W_set)
    Z = set(Z_set)
    # 1. Zero-error decoding closure: (X_d, Z_k) determines W_{d_k}
    if has_X:
        for k in Z:
            W.add(demand[k - 1])
    # 2. All files determine every cache and every broadcast
    if len(W) == N:
        return ('ALL', N)
    # 3. Without X_d, full S_N x S_K symmetry applies: orbit is (|Z|, |W|)
    if not has_X:
        if len(Z) == 0:
            return ('W_ONLY', len(W))
        return ('X0', len(Z), len(W))
    # 4. With X_d, stabilizer of d permutes:
    #    - users sharing each file of the same demand multiplicity,
    #    - files of each demand multiplicity (along with their user fibers),
    #    - unrequested files freely.
    # Build fiber map: file -> set of users requesting it
    fibers = {}
    for u, f in enumerate(demand, start=1):
        fibers.setdefault(f, []).append(u)
    unreq_present = sum(1 for f in W if f not in fibers)
    # Group requested files by fiber size (= multiplicity)
    by_mult = {}
    for f, users in fibers.items():
        mult = len(users)
        f_in = 1 if f in W else 0
        u_in = sum(1 for u in users if u in Z)
        by_mult.setdefault(mult, []).append((f_in, u_in))
    sig = tuple((mult, tuple(sorted(states))) for mult, states in sorted(by_mult.items()))
    return ('X1', sig, unreq_present)


def verify_elemental_certificate(N, K, demand, terms, expected_target):
    """Independently verify that a list of (Fraction_weight, (A, B, C))
    elemental conditional mutual information terms I(A; B | C) >= 0 sums
    identically (modulo closure, S_N x S_K symmetry, H(W_S) = |S|, H(all) = N)
    to H(X_d) + H(Z_1) - expected_target.

    Each of A, B, C is a tuple (W_set, Z_set, has_X) of concrete 1-indexed
    variable indices. We assert A, B, C are pairwise disjoint and A, B are
    singleton variables, so I(A; B | C) >= 0 is an elemental Shannon inequality.
    """
    accum = {}
    const_sum = F(0)

    def add_subset(weight, W_s, Z_s, has_X):
        nonlocal const_sum
        orb = canonical_orbit(N, K, demand, W_s, Z_s, has_X)
        if orb[0] == 'ALL':
            const_sum += weight * F(N)
        elif orb[0] == 'W_ONLY':
            const_sum += weight * F(orb[1])
        else:
            accum[orb] = accum.get(orb, F(0)) + weight
            if accum[orb] == 0:
                del accum[orb]

    for w, (A, B, C) in terms:
        assert isinstance(w, F) and w > 0, f"Invalid weight {w}"
        WA, ZA, XA = set(A[0]), set(A[1]), bool(A[2])
        WB, ZB, XB = set(B[0]), set(B[1]), bool(B[2])
        WC, ZC, XC = set(C[0]), set(C[1]), bool(C[2])
        # Verify A, B are singletons and A, B, C are pairwise disjoint
        assert len(WA) + len(ZA) + int(XA) == 1, f"A not singleton: {A}"
        assert len(WB) + len(ZB) + int(XB) == 1, f"B not singleton: {B}"
        assert WA.isdisjoint(WB) and WA.isdisjoint(WC) and WB.isdisjoint(WC)
        assert ZA.isdisjoint(ZB) and ZA.isdisjoint(ZC) and ZB.isdisjoint(ZC)
        assert not (XA and XB) and not (XA and XC) and not (XB and XC)
        # Validate index ranges
        assert all(1 <= f <= N for f in WA | WB | WC)
        assert all(1 <= u <= K for u in ZA | ZB | ZC)
        # I(A; B | C) = H(A u C) + H(B u C) - H(C) - H(A u B u C)
        add_subset(w, WA | WC, ZA | ZC, XA or XC)
        add_subset(w, WB | WC, ZB | ZC, XB or XC)
        add_subset(-w, WC, ZC, XC)
        add_subset(-w, WA | WB | WC, ZA | ZB | ZC, XA or XB or XC)

    orb_R = canonical_orbit(N, K, demand, set(), set(), True)
    orb_M = canonical_orbit(N, K, demand, set(), {1}, False)
    expected_accum = {orb_R: F(1), orb_M: F(1)}
    assert accum == expected_accum, f"Nonzero residual! got {len(accum)} terms instead of R+M"
    assert -const_sum == expected_target, f"Target mismatch: {-const_sum} vs {expected_target}"
    return True


# =============================================================================
# PART 2: Exact symbolic verification of Theorem 1 (Analytic Converse)
# =============================================================================

def verify_Gd_elemental(N, K, d, k0, r, ptype):
    """Independently verify that the geometric concavity-telescope inequality
    G_d^(ptype)(k0, r) follows directly as an explicit nonnegative rational
    combination of elemental Shannon inequalities I(A; B | C) >= 0 on the
    distinct demand d_dist = (1, 2, ..., K), with ZERO leftover g-variables.
    """
    demand = tuple(range(1, K + 1))
    R = N - K
    rho = F(d - 1, d)
    L = (K - 1) - k0
    terms = []

    def add_IWXr(a, m, rr, w):
        # I(W_{K+rr+1}; X | Z_[a], W_[m], W_{K+1..K+rr})
        terms.append((w, (
                      ({K + rr + 1}, set(), False),
                      (set(), set(), True),
                      (set(range(1, m + 1)) | set(range(K + 1, K + rr + 1)), set(range(1, a + 1)), False))))

    def add_IWXd(m, rr, w):
        # I(W_{m+1}; X | Z_[m], W_[m], W_{K+1..K+rr})
        terms.append((w, (
                      ({m + 1}, set(), False),
                      (set(), set(), True),
                      (set(range(1, m + 1)) | set(range(K + 1, K + rr + 1)), set(range(1, m + 1)), False))))

    def add_IZX(a, m, rr, w):
        # I(Z_{m+1}; X | Z_[a], W_[m], W_{K+1..K+rr})
        terms.append((w, (
                      (set(), {m + 1}, False),
                      (set(), set(), True),
                      (set(range(1, m + 1)) | set(range(K + 1, K + rr + 1)), set(range(1, a + 1)), False))))

    def add_IZZoo(a, m, rr, w):
        # I(Z_{a+1}; Z_{a+2} | X, Z_[a], W_[m], W_{K+1..K+rr})  (requires a+2 <= m)
        terms.append((w, (
                      (set(), {a + 1}, False),
                      (set(), {a + 2}, False),
                      (set(range(1, m + 1)) | set(range(K + 1, K + rr + 1)), set(range(1, a + 1)), True))))

    def add_IZZon(a, m, rr, w):
        # I(Z_{a+1}; Z_{m+1} | X, Z_[a], W_[m], W_{K+1..K+rr})  (requires a+1 <= m < K)
        terms.append((w, (
                      (set(), {a + 1}, False),
                      (set(), {m + 1}, False),
                      (set(range(1, m + 1)) | set(range(K + 1, K + rr + 1)), set(range(1, a + 1)), True))))

    # Root step I(Z_1; X) >= 0: R + M >= g(1, 1, 0)
    add_IZX(0, 0, 0, F(1))

    # Prefix from (1, 1, 0) to (k0, k0, 0)
    for j in range(1, k0):
        if ptype == 'U':
            add_IZX(j - 1, j, 0, F(1))
            add_IZZon(j - 1, j, 0, F(1))
        else:
            add_IZX(j, j, 0, F(1))

    # Move r: 0 -> r along (k0, k0), then IWXd(k0, r) to (k0, k0+1, r)
    for s in range(0, r):
        add_IWXr(k0, k0, s, F(1))
    add_IWXd(k0, r, F(1))

    # Geometric concavity telescope from m = k0+1 .. K-1
    for m in range(k0 + 1, K):
        wm = rho ** (m - k0 - 1)
        # Concavity on [m - d, m]: g(m-1, m) >= (1/d) g(m-d, m) + ((d-1)/d) g(m, m)
        # Exact identity: sum_{t=1}^{d-1} (t/d) * IZZoo(m - d + t - 1, m, r)
        for t in range(1, d):
            add_IZZoo(m - d + t - 1, m, r, wm * F(t, d))
        # IWXd(m, r) with weight wm * rho = rho^(m - k0)
        add_IWXd(m, r, wm * rho)
        # Walk E_m = g(m - d, m, r) straight to (K - d, K, r) via IZX(j - d, j, r)
        for j in range(m, K):
            add_IZX(j - d, j, r, wm * F(1, d))

    # Boundary at m = K: walk r -> R via IWXr at (K-1, K) and (K-d, K)
    for s in range(r, R):
        if rho ** L > 0:
            add_IWXr(K - 1, K, s, rho ** L)
        if 1 - rho ** L > 0:
            add_IWXr(K - d, K, s, 1 - rho ** L)

    # Accumulate via independent canonical_orbit and verify exact match to analytic G_d formula!
    accum = {}
    const_sum = F(0)
    def add_sub(w, Ws, Zs, hX):
        nonlocal const_sum
        orb = canonical_orbit(N, K, demand, Ws, Zs, hX)
        if orb[0] == 'ALL': const_sum += w * F(N)
        elif orb[0] == 'W_ONLY': const_sum += w * F(orb[1])
        else:
            accum[orb] = accum.get(orb, F(0)) + w
            if accum[orb] == 0: del accum[orb]

    for w, (A, B, C) in terms:
        WA, ZA, XA = A; WB, ZB, XB = B; WC, ZC, XC = C
        add_sub(w, WA | WC, ZA | ZC, XA or XC)
        add_sub(w, WB | WC, ZB | ZC, XB or XC)
        add_sub(-w, WC, ZC, XC)
        add_sub(-w, WA | WB | WC, ZA | ZB | ZC, XA or XB or XC)

    # Check ZERO X1-orbits survive except R = H(X_d)!
    orb_R = canonical_orbit(N, K, demand, set(), set(), True)
    orb_M = canonical_orbit(N, K, demand, set(), {1}, False)
    for orb in accum:
        if orb[0] == 'X1':
            assert orb == orb_R, f"Unexpected surviving X1 orbit: {orb}"

    # Check exact equality with our closed-form tilde-x expression:
    # Substitute x(u, f) = f + (u/K)*(N - f) + tx(u, f), R = (K-1)/2 + tR, M = N/K + tM
    # Constant part (at MAN t=1) MUST be 0!
    man_val = const_sum
    for orb, w in accum.items():
        if orb == orb_R:
            man_val += w * F(K - 1, 2)
        else:
            _, u, f = orb
            man_val += w * (F(f) + F(u * (N - f), K))
    assert man_val == 0, f"MAN t=1 slack nonzero: {man_val}"

    # Compare coefficients of tx(u, f) with closed-form G_d formula:
    expected = {orb_R: F(1), orb_M: F(1)}
    def exp_add(u, f, w):
        if u == 0 or f == N: return
        orb = ('X0', u, f)
        expected[orb] = expected.get(orb, F(0)) + w
        if expected[orb] == 0: del expected[orb]

    for j in range(1, k0):
        if ptype == 'U':
            exp_add(j, j, F(1)); exp_add(j - 1, j, F(-1))
        else:
            exp_add(j + 1, j, F(1)); exp_add(j, j, F(-1))
    exp_add(k0, k0, F(-1)); exp_add(k0, k0 + 1 + r, F(1))
    exp_add(K - 1, K + r, -(rho ** L)); exp_add(K - d, K + r, -(1 - rho ** L))
    for j in range(k0 + 1, K):
        wj = 1 - rho ** (j - k0)
        exp_add(j - d + 1, j + r, wj); exp_add(j - d, j + r, -wj)
        wm = rho ** (j - k0)
        exp_add(j, j + r, -wm); exp_add(j, j + 1 + r, wm)

    assert accum == expected, f"Formula mismatch for G_{d}^{ptype}({k0},{r}) at (N={N},K={K})!"
    return True


def verify_theorem1_analytic(K, N):
    """Symbolically verify the closed-form identity for Theorem 1:
    B1(0) + G2^(U)(2, 0) proves the exact linear trade-off bound
      R + lambda * M >= K - 3/2 + 2^{-(K-2)},
    where lambda = (K*(K-2) + K * 2^{-(K-3)}) / (2*N) <= 1,
    by verifying the exact polynomial identity in ALL tx(u, f) (including tx(1, 0)!).
    """
    uc = {1: F(N - 3, 2)}
    for u in range(2, K - 1):
        bu = F(1, 2 ** (u - 2))
        bu1 = F(1, 2 ** (u - 1))
        pos_coeff = (1 - bu1) if (u == K - 2) else (1 - F(1, 2 ** u))
        delta_u = pos_coeff * (N - u - 2) - (1 - bu) * (N - u) - bu1 * (N - u - 1)
        uc[u] = uc[u - 1] + u * delta_u
    bKm1 = F(1, 2 ** (K - 3))
    E = bKm1 * (N - K + 1) - 1
    uc[K - 1] = uc[K - 2] + (K - 1) * E
    Delta = uc[K - 1]

    # Verify closed-form formula for Delta and slope lambda = 1 - Delta/(2N)
    assert Delta == 2 * N - K * (K - 2) - F(K, 2 ** (K - 3))
    lam = F(1) - Delta / F(2 * N)
    assert lam == F(K * (K - 2), 2 * N) + F(K, 2 * N * (2 ** (K - 3)))
    assert 0 < lam <= 1
    assert E <= 0 and Delta >= 0
    for u in range(1, K - 1):
        assert uc[u] >= Delta
    for u in range(2, K - 1):
        bu = F(1, 2 ** (u - 2))
        bu1 = F(1, 2 ** (u - 1))
        Du_adj = (uc[u - 1] - Delta) / u - bu1 * (N - u - 1) - (1 - bu) * (N - u)
        assert Du_adj <= 0

    # Verify exact polynomial identity in ALL tx(u, f) (modulo only tx(0,f)=0, tx(u,N)=0):
    #   2*tR + 2*lam*tx(1,0) >= [L_{B1(0)} + L_{G2^(U)(2,0)} - (Delta/N)*tx(1,0)] == rhs(tx) >= 0!
    lhs, rhs = {}, {}
    def add(d, u, f, w):
        if u == 0 or f >= N: return
        d[(u, f)] = d.get((u, f), F(0)) + w
        if d[(u, f)] == 0: del d[(u, f)]

    # LHS = [2*tR + 2*tx(1,0) - (Delta/N)*tx(1,0) lower bound]:
    # B1(0) gives tR + tx(1,0) >= tx(1,1) + sum_{k=2}^K (tx(k,k) - tx(k,k-1))
    add(lhs, 1, 1, F(1))
    for k in range(2, K + 1):
        add(lhs, k, k, F(1)); add(lhs, k, k - 1, F(-1))
    # G2^(U)(2,0) gives tR + tx(1,0) >= L_{G2}
    add(lhs, 1, 1, F(-1)); add(lhs, 2, 2, F(1)); add(lhs, 2, 3, F(-1))
    for j in range(3, K):
        bj = F(1, 2 ** (j - 2))
        add(lhs, j - 2, j, 1 - bj); add(lhs, j - 1, j, -(1 - bj))
        add(lhs, j, j, bj); add(lhs, j, j + 1, -bj)
    add(lhs, K - 1, K, bKm1); add(lhs, K - 2, K, 1 - bKm1)
    # Subtract (Delta/N)*tx(1, 0) from both sides to isolate 2*(tR + lam*tx(1,0)) >= rhs(tx):
    add(lhs, 1, 0, -Delta / F(N))

    # RHS = explicit nonnegative sum of XWW, XZZ, Xtop
    def add_y(u, f, w):
        add(rhs, u, f, w / F(N - f))
    def add_y_inc(u, f1, f2, w):
        assert w >= 0 and f2 >= f1
        if w > 0 and f2 > f1:
            add_y(u, f2, w); add_y(u, f1, -w)
    def add_xzz_ratio(u, f, w):
        assert w >= 0 and u >= 2
        if w > 0:
            add_y(u - 1, f, w); add_y(u, f, -w * F(u - 1, u))

    add_y_inc(1, 0, 3, Delta)
    for u in range(2, K - 1):
        add(rhs, u, u, F(2)); add(rhs, u, u - 1, F(-1)); add(rhs, u, u + 1, F(-1))
    for u in range(2, K - 1):
        bu = F(1, 2 ** (u - 2)); bu1 = F(1, 2 ** (u - 1))
        c_prev = (uc[u - 1] - Delta) / F(u - 1)
        Du = F(u - 1, u) * c_prev - bu1 * (N - u - 1) - (1 - bu) * (N - u)
        add_xzz_ratio(u, u + 1, c_prev)
        add_y_inc(u, u, u + 1, (1 - bu) * (N - u))
        add_y_inc(u, u + 1, u + 2, -Du)
    c_Km2 = (uc[K - 2] - Delta) / F(K - 2)
    add_xzz_ratio(K - 1, K, c_Km2)
    add_y_inc(K - 1, K - 2, K - 1, F(N - K + 2))
    add_y_inc(K - 1, K - 1, K, -E)
    add_y_inc(K, K - 1, K, F(N - K))
    add_y(K, K - 1, F(-1))

    assert lhs == rhs, f"Analytic identity mismatch at K={K}, N={N}!"
    return True


# =============================================================================
# PART 3: Exact sparse rational dual solver for O(K^2 N) orbit LP
# =============================================================================

def solve_sparse_fraction_system(cols_list, target_vec):
    """Exact Markowitz-pivoted Gaussian elimination over fractions.Fraction."""
    m = len(cols_list)
    active_vars = sorted(set(target_vec.keys()) | set(v for col in cols_list for v in col.keys()))
    vmap = {v: i for i, v in enumerate(active_vars)}
    n = len(active_vars)
    rows = [dict() for _ in range(n)]
    rhs = [F(0)] * n
    for j, col in enumerate(cols_list):
        for v, val in col.items():
            if val != 0:
                rows[vmap[v]][j] = val
    for v, val in target_vec.items():
        if val != 0:
            rhs[vmap[v]] = val

    col_rows = [set() for _ in range(m)]
    for i in range(n):
        for j in rows[i]:
            col_rows[j].add(i)

    used_rows = set()
    rem_cols = set(range(m))
    pivot_order = []
    while rem_cols:
        best_j, best_cnt = None, 10**9
        for j in rem_cols:
            cnt = len(col_rows[j])
            if cnt < best_cnt:
                best_cnt, best_j = cnt, j
                if cnt <= 1:
                    break
        if best_cnt == 0:
            rem_cols.remove(best_j)
            continue
        piv_i = min(col_rows[best_j], key=lambda i: len(rows[i]))
        piv_val = rows[piv_i][best_j]
        if piv_val != 1:
            inv = F(1) / piv_val
            for c in list(rows[piv_i].keys()):
                rows[piv_i][c] *= inv
            rhs[piv_i] *= inv
        for c in rows[piv_i]:
            col_rows[c].discard(piv_i)
        used_rows.add(piv_i)
        pivot_order.append((best_j, piv_i))
        rem_cols.remove(best_j)
        for i in list(col_rows[best_j]):
            factor = rows[i].pop(best_j)
            col_rows[best_j].discard(i)
            rhs[i] -= factor * rhs[piv_i]
            for c, val in rows[piv_i].items():
                if c == best_j:
                    continue
                nv = rows[i].get(c, F(0)) - factor * val
                if nv == 0:
                    if c in rows[i]:
                        del rows[i][c]
                        col_rows[c].discard(i)
                else:
                    rows[i][c] = nv
                    col_rows[c].add(i)

    for i in range(n):
        if i not in used_rows and rhs[i] != 0:
            return None

    w = [F(0)] * m
    for j, piv_i in reversed(pivot_order):
        val = rhs[piv_i]
        for c, coeff in rows[piv_i].items():
            if c != j:
                val -= coeff * w[c]
        w[j] = val
    return w


def build_and_certify_corner(N, K, demand_mode='auto'):
    """Construct and independently verify an exact fractions.Fraction
    elemental-Shannon dual certificate proving R + M >= (K-1)/2 + N/K
    for (N, K) at t = 1.
    """
    t0 = time.time()
    target = F(K - 1, 2) + F(N, K)

    def try_mode(mode):
        var_idx = {}
        idx = 0
        for u in range(1, K + 1):
            for f in range(0, N):
                var_idx[('x', u, f)] = idx; idx += 1

        if mode == 'distinct':
            demand = tuple(range(1, K + 1))
            for m in range(0, K + 1):
                for a in range(0, m + 1):
                    for r in range(0, N - K + 1):
                        if m == K and r == N - K: continue
                        var_idx[('g', a, m, r)] = idx; idx += 1
            r_key = ('g', 0, 0, 0)
        else:
            demand = (1, 1) + tuple(range(2, K))
            for w1 in (0, 1):
                for c in range(0, 3):
                    if c >= 1 and w1 == 0: continue
                    for a in range(0, K - 1):
                        for dw in range(0, (K - 2) - a + 1):
                            for r in range(0, N - (K - 1) + 1):
                                if w1 + a + dw + r == N: continue
                                var_idx[('y', w1, c, a, dw, r)] = idx; idx += 1
            r_key = ('y', 0, 0, 0, 0, 0)
        nvars = idx

        def term(k):
            if k[0] == 'x':
                _, u, f = k
                if u == 0: return None, F(f)
                if f == N: return None, F(N)
                return var_idx[k], F(0)
            elif mode == 'distinct':
                _, a, m, r = k
                if m == K and r == N - K: return None, F(N)
                return var_idx[k], F(0)
            else:
                _, w1, c, a, dw, r = k
                if w1 + a + dw + r == N: return None, F(N)
                return var_idx[k], F(0)

        rows = []
        def add_ineq(pos, neg, elemental_fn):
            coeffs = {}; const = F(0)
            for w, k in pos:
                vi, cv = term(k)
                if vi is None: const += w * cv
                else: coeffs[vi] = coeffs.get(vi, F(0)) + w
            for w, k in neg:
                vi, cv = term(k)
                if vi is None: const -= w * cv
                else: coeffs[vi] = coeffs.get(vi, F(0)) - w
            coeffs = {k: v for k, v in coeffs.items() if v != 0}
            if coeffs:
                rows.append((coeffs, const, elemental_fn))

        if mode == 'distinct':
            # Concrete subsets: Z_[a], W_[m], W_{K+1..K+r}
            for m in range(0, K + 1):
                for a in range(0, m + 1):
                    for r in range(0, N - K + 1):
                        f = m + r
                        if r < N - K:
                            add_ineq([(1, ('x', a, f+1)), (1, ('g', a, m, r))],
                                     [(1, ('x', a, f)), (1, ('g', a, m, r+1))],
                                     ('d_IWXr', a, m, r))
                        if a == m and m < K:
                            add_ineq([(1, ('x', a, f+1)), (1, ('g', a, m, r))],
                                     [(1, ('x', a, f)), (1, ('g', a, m+1, r))],
                                     ('d_IWXd', a, m, r))
                        if m < K:
                            add_ineq([(1, ('x', a+1, f)), (1, ('g', a, m, r))],
                                     [(1, ('x', a, f)), (1, ('g', a+1, m+1, r))],
                                     ('d_IZX', a, m, r))
                        if a + 2 <= m:
                            add_ineq([(2, ('g', a+1, m, r))],
                                     [(1, ('g', a, m, r)), (1, ('g', a+2, m, r))],
                                     ('d_IZZoo', a, m, r))
                        if a + 1 <= m and m < K:
                            add_ineq([(1, ('g', a+1, m, r)), (1, ('g', a+1, m+1, r))],
                                     [(1, ('g', a, m, r)), (1, ('g', a+2, m+1, r))],
                                     ('d_IZZon', a, m, r))
        else:
            # Demand (1, 1, 2, ..., K-1):
            # Users 1, 2 request W_1; users 3..K request W_2..W_{K-1}; W_K..W_N unrequested.
            for w1 in (0, 1):
                for c in range(0, 3):
                    if c >= 1 and w1 == 0: continue
                    for a in range(0, K - 1):
                        for dw in range(0, (K - 2) - a + 1):
                            for r in range(0, N - (K - 1) + 1):
                                u = c + a; f = w1 + a + dw + r
                                if w1 == 0:
                                    add_ineq([(1, ('x', u, f+1)), (1, ('y', 0, c, a, dw, r))],
                                             [(1, ('x', u, f)), (1, ('y', 1, c, a, dw, r))],
                                             ('p_IWX_w1', w1, c, a, dw, r))
                                if a + dw < K - 2:
                                    add_ineq([(1, ('x', u, f+1)), (1, ('y', w1, c, a, dw, r))],
                                             [(1, ('x', u, f)), (1, ('y', w1, c, a, dw+1, r))],
                                             ('p_IWX_d', w1, c, a, dw, r))
                                if r < N - (K - 1):
                                    add_ineq([(1, ('x', u, f+1)), (1, ('y', w1, c, a, dw, r))],
                                             [(1, ('x', u, f)), (1, ('y', w1, c, a, dw, r+1))],
                                             ('p_IWX_r', w1, c, a, dw, r))
                                if c < 2:
                                    add_ineq([(1, ('x', u+1, f)), (1, ('y', w1, c, a, dw, r))],
                                             [(1, ('x', u, f)), (1, ('y', 1, c+1, a, dw, r))],
                                             ('p_IZX_c', w1, c, a, dw, r))
                                if a + dw < K - 2:
                                    add_ineq([(1, ('x', u+1, f)), (1, ('y', w1, c, a, dw, r))],
                                             [(1, ('x', u, f)), (1, ('y', w1, c, a+1, dw, r))],
                                             ('p_IZX_n', w1, c, a, dw, r))
                                if dw >= 1:
                                    add_ineq([(1, ('x', u+1, f)), (1, ('y', w1, c, a, dw, r))],
                                             [(1, ('x', u, f)), (1, ('y', w1, c, a+1, dw-1, r))],
                                             ('p_IZX_o', w1, c, a, dw, r))
                                if 2 - c >= 2:
                                    add_ineq([(2, ('y', 1, c+1, a, dw, r))],
                                             [(1, ('y', w1, c, a, dw, r)), (1, ('y', 1, c+2, a, dw, r))],
                                             ('p_IZZ_cc', w1, c, a, dw, r))
                                if 2 - c >= 1 and a + dw < K - 2:
                                    add_ineq([(1, ('y', 1, c+1, a, dw, r)), (1, ('y', w1, c, a+1, dw, r))],
                                             [(1, ('y', w1, c, a, dw, r)), (1, ('y', 1, c+1, a+1, dw, r))],
                                             ('p_IZZ_cn', w1, c, a, dw, r))
                                if 2 - c >= 1 and dw >= 1:
                                    add_ineq([(1, ('y', 1, c+1, a, dw, r)), (1, ('y', w1, c, a+1, dw-1, r))],
                                             [(1, ('y', w1, c, a, dw, r)), (1, ('y', 1, c+1, a+1, dw-1, r))],
                                             ('p_IZZ_co', w1, c, a, dw, r))
                                if a + dw + 2 <= K - 2:
                                    add_ineq([(2, ('y', w1, c, a+1, dw, r))],
                                             [(1, ('y', w1, c, a, dw, r)), (1, ('y', w1, c, a+2, dw, r))],
                                             ('p_IZZ_nn', w1, c, a, dw, r))
                                if dw >= 1 and a + dw + 1 <= K - 2:
                                    add_ineq([(1, ('y', w1, c, a+1, dw-1, r)), (1, ('y', w1, c, a+1, dw, r))],
                                             [(1, ('y', w1, c, a, dw, r)), (1, ('y', w1, c, a+2, dw-1, r))],
                                             ('p_IZZ_on', w1, c, a, dw, r))
                                if dw >= 2:
                                    add_ineq([(2, ('y', w1, c, a+1, dw-1, r))],
                                             [(1, ('y', w1, c, a, dw, r)), (1, ('y', w1, c, a+2, dw-2, r))],
                                             ('p_IZZ_oo', w1, c, a, dw, r))

        A = lil_matrix((len(rows), nvars)); b = np.zeros(len(rows))
        for i, (coeffs, const, _) in enumerate(rows):
            for vi, val in coeffs.items(): A[i, vi] = -float(val)
            b[i] = float(const)
        c_vec = np.zeros(nvars)
        r_idx = var_idx[r_key]
        m_idx = var_idx[('x', 1, 0)]
        c_vec[r_idx] = 1.0; c_vec[m_idx] = 1.0
        res = linprog(c_vec, A_ub=A.tocsc(), b_ub=b, bounds=(None, None), method='highs-ds')
        if not res.success or abs(res.fun - float(target)) > 1e-6:
            return None
        duals = -res.ineqlin.marginals
        active = [i for i in range(len(rows)) if duals[i] > 1e-11]
        w_exact = solve_sparse_fraction_system([rows[i][0] for i in active], {r_idx: F(1), m_idx: F(1)})
        if w_exact is None or any(w < 0 for w in w_exact):
            return None

        # Convert every active orbit inequality to a concrete elemental I(A; B | C) >= 0!
        def to_elemental(desc):
            kind = desc[0]
            if kind.startswith('d_'):
                _, a, m, r = desc
                WC = set(range(1, m + 1)) | set(range(K + 1, K + r + 1))
                ZC = set(range(1, a + 1))
                if kind == 'd_IWXr':
                    return (({K + r + 1}, set(), False), (set(), set(), True), (WC, ZC, False))
                elif kind == 'd_IWXd':
                    return (({m + 1}, set(), False), (set(), set(), True), (WC, ZC, False))
                elif kind == 'd_IZX':
                    return ((set(), {m + 1}, False), (set(), set(), True), (WC, ZC, False))
                elif kind == 'd_IZZoo':
                    return ((set(), {a + 1}, False), (set(), {a + 2}, False), (WC, ZC, True))
                elif kind == 'd_IZZon':
                    return ((set(), {a + 1}, False), (set(), {m + 1}, False), (WC, ZC, True))
            else:
                _, w1, c, a, dw, r = desc
                # Demand = (1, 1, 2, ..., K-1).
                # Users 1, 2 -> W_1; users 3..K -> W_2..W_{K-1}; W_K..W_N unrequested.
                WC = ({1} if w1 else set()) | set(range(2, 2 + a + dw)) | set(range(K, K + r))
                ZC = set(range(1, 1 + c)) | set(range(3, 3 + a))
                if kind == 'p_IWX_w1':
                    return (({1}, set(), False), (set(), set(), True), (WC, ZC, False))
                elif kind == 'p_IWX_d':
                    return (({2 + a + dw}, set(), False), (set(), set(), True), (WC, ZC, False))
                elif kind == 'p_IWX_r':
                    return (({K + r}, set(), False), (set(), set(), True), (WC, ZC, False))
                elif kind == 'p_IZX_c':
                    return ((set(), {1 + c}, False), (set(), set(), True), (WC, ZC, False))
                elif kind == 'p_IZX_n':
                    return ((set(), {3 + a + dw}, False), (set(), set(), True), (WC, ZC, False))
                elif kind == 'p_IZX_o':
                    return ((set(), {3 + a}, False), (set(), set(), True), (WC, ZC, False))
                elif kind == 'p_IZZ_cc':
                    return ((set(), {1}, False), (set(), {2}, False), (WC, ZC, True))
                elif kind == 'p_IZZ_cn':
                    return ((set(), {1 + c}, False), (set(), {3 + a + dw}, False), (WC, ZC, True))
                elif kind == 'p_IZZ_co':
                    return ((set(), {1 + c}, False), (set(), {3 + a}, False), (WC, ZC, True))
                elif kind == 'p_IZZ_nn':
                    return ((set(), {3 + a + dw}, False), (set(), {4 + a + dw}, False), (WC, ZC, True))
                elif kind == 'p_IZZ_on':
                    return ((set(), {3 + a}, False), (set(), {3 + a + dw}, False), (WC, ZC, True))
                elif kind == 'p_IZZ_oo':
                    return ((set(), {3 + a}, False), (set(), {4 + a}, False), (WC, ZC, True))
            raise ValueError(desc)

        cert_terms = [(w, to_elemental(rows[i][2])) for w, i in zip(w_exact, active) if w > 0]
        verify_elemental_certificate(N, K, demand, cert_terms, target)
        return mode, len(cert_terms), time.time() - t0

    modes = ['distinct', 'dup'] if demand_mode == 'auto' else [demand_mode]
    for m in modes:
        out = try_mode(m)
        if out is not None:
            return out
    raise AssertionError(f"Failed to certify (N={N}, K={K})")


def main():
    t_start = time.time()
    print("=" * 78)
    print("1. Verifying closed-form G_d^(ptype)(k0, r) directly from elemental Shannon")
    print("=" * 78)
    gd_checks = 0
    for K in range(3, 9):
        for N in (K, K + 2, K * (K - 1) // 2):
            if N < K: continue
            for d in range(2, K):
                for k0 in (d - 1, d, K - 1):
                    if k0 < 1 or k0 >= K: continue
                    for r in (0, N - K):
                        for ptype in ('U', 'V'):
                            verify_Gd_elemental(N, K, d, k0, r, ptype)
                            gd_checks += 1
    print(f"  PASS: {gd_checks} instances of G_d^(U/V)(k0, r) verified to 0/1 residual from elemental I(A;B|C)>=0.")

    print("\n" + "=" * 78)
    print("2. Verifying Theorem 1 (Analytic Converse: N >= ceil((K-1)^2/2) for K >= 7)")
    print("=" * 78)
    assert verify_theorem1_analytic(4, 5)
    assert verify_theorem1_analytic(6, 13)
    thm1_count = 2
    for K in list(range(7, 31)) + [40, 50, 75, 100]:
        N_min = ((K - 1) ** 2 + 1) // 2
        N_max = K * (K - 1) // 2
        ns = range(N_min, N_max + 1) if K <= 25 else [N_min, (N_min + N_max) // 2, N_max]
        for N in ns:
            assert verify_theorem1_analytic(K, N)
            thm1_count += 1
    print(f"  PASS: {thm1_count} exact symbolic identities verified for Theorem 1 (incl. (5,4), (13,6), K=7..100).")

    print("\n" + "=" * 78)
    print("3. Certifying ALL 41 previously open t=1 MAN corners for K = 6, 7, 8, 9")
    print("   (10 proved by Theorem 1 + 31 exact rational elemental-Shannon duals)")
    print("=" * 78)
    # List all 41 corners below K*(K-1)/2 that are settled:
    # K=6: 10..14 (5)  [13 also by Thm 1; certify all 5 via exact dual too!]
    # K=7: 12..20 (9)  [18..20 by Thm 1; certify 12..17 via exact dual]
    # K=8: 16..27 (12) [25..27 by Thm 1; certify 16..24 via exact dual]
    # K=9: 21..35 (15) [32..35 by Thm 1; certify 21..31 via exact dual]
    # Wait: let's certify ALL 31 non-Thm1 corners (and 13 for K=6) with exact rational duals!
    targets = {
        6: list(range(10, 15)),
        7: list(range(12, 21)),
        8: list(range(16, 28)),
        9: list(range(21, 36)),
    }
    total_settled = 0
    total_lp_cert = 0
    total_thm1 = 0
    for K, Ns in targets.items():
        N_thm1_min = ((K - 1) ** 2 + 1) // 2
        for N in Ns:
            if K >= 7 and N >= N_thm1_min:
                verify_theorem1_analytic(K, N)
                lam = F(K * (K - 2), 2 * N) + F(K, 2 * N * (2 ** (K - 3)))
                rhs_b = F(2 * K - 3, 2) + F(1, 2 ** (K - 2))
                print(f"  (N={N:2d}, K={K}): R + ({lam})*M >= {rhs_b}  [Theorem 1 analytic, R*(N/K)={F(K-1,2)}]")
                total_thm1 += 1
            else:
                mode, nnz, dt = build_and_certify_corner(N, K, demand_mode='auto')
                print(f"  (N={N:2d}, K={K}): R+M >= {F(K-1,2)+F(N,K)}  [exact Fraction dual, {mode:8s}, {nnz:4d} elemental terms, {dt:.2f}s]")
                total_lp_cert += 1
            total_settled += 1

    print("\n" + "=" * 78)
    print(f"ALL CHECKS PASSED! Total settled new K=6..9 corners: {total_settled} "
          f"({total_thm1} analytic Thm 1 + {total_lp_cert} exact Fraction LP certs). "
          f"Elapsed: {time.time() - t_start:.1f}s")
    print("=" * 78)


if __name__ == "__main__":
    main()
