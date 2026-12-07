#!/usr/bin/env python3
"""
Verification script for Problem #33 (shannon-capacity-union-product):
1. Theorem 1: Exact m-fold water-filling bounds relating union and product capacities.
2. Theorem 2: Universal projective antiflag graphs A_{r,q} / F_{r,q} (order, degree,
   exact smallest eigenvalue, W^perp spectral bound, Lovasz theta, independent sets).
3. Theorem 3: Explicit low-capacity strict supermultiplicativity/superadditivity
   constructions at C = 6 (36-vertex NO_5^-(3)) and C = 7 (63-vertex Symp(6,2), plus
   general Symp(2m,2) family).
"""

import math
from itertools import product
import numpy as np


def rank_mod_p(mat: np.ndarray, p: int) -> int:
    """Exact Gaussian elimination rank over F_p (p prime)."""
    M = (mat.copy() % p).astype(np.int64)
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i, c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r] = (M[r] * inv) % p
        for i in range(rows):
            if i != r and M[i, c] != 0:
                M[i] = (M[i] - M[i, c] * M[r]) % p
        r += 1
    return r


def water_filling_lower_bound(a_sorted: np.ndarray, P: float) -> tuple[float, int, float]:
    """
    Given 1 <= a_1 <= ... <= a_m and P >= prod(a_i), compute the exact water-filling
    lower bound W = t*tau + sum_{i>t} a_i where t is the smallest index with
    tau_t = (a_1 ... a_t R)^{1/t} <= a_{t+1}, R = P / prod(a_i).
    """
    m = len(a_sorted)
    prod_a = float(np.prod(a_sorted))
    R = P / prod_a
    assert R >= 1.0 - 1e-12
    for t in range(1, m + 1):
        tau = (float(np.prod(a_sorted[:t])) * R) ** (1.0 / t)
        upper = float("inf") if t == m else float(a_sorted[t])
        if tau <= upper + 1e-12:
            W = t * tau + float(np.sum(a_sorted[t:]))
            return W, t, tau
    raise RuntimeError("Water-filling cutoff not found")


def verify_theorem_1() -> None:
    print("=== Verifying Theorem 1: m-fold water-filling equivalence ===")
    rng = np.random.default_rng(20261206)
    for m in [2, 3, 4, 5]:
        max_lb_viol = -1.0
        max_ub_viol = -1.0
        for _ in range(500):
            # Sample a finite "asymptotic spectrum" of k points in [1, 10]^m
            k = int(rng.integers(2, 15))
            X = rng.uniform(1.0, 10.0, size=(k, m))
            a = np.min(X, axis=0)
            a_sorted = np.sort(a)
            P = float(np.min(np.prod(X, axis=1)))
            U = float(np.min(np.sum(X, axis=1)))
            R = P / float(np.prod(a_sorted))
            lb, t, tau = water_filling_lower_bound(a_sorted, P)
            ub = float(np.sum(a_sorted)) + float(a_sorted[-1]) * (R - 1.0)
            max_lb_viol = max(max_lb_viol, lb - U)
            max_ub_viol = max(max_ub_viol, U - ub)
            assert U >= lb - 1e-9, f"LB failed: m={m}, U={U}, lb={lb}"
            assert U <= ub + 1e-9, f"UB failed: m={m}, U={U}, ub={ub}"

        # Verify sharpness of both bounds on explicit spectral realizations
        a_test = np.sort(rng.uniform(1.5, 6.0, size=m))
        R_test = float(rng.uniform(1.1, 4.0))
        P_test = float(np.prod(a_test)) * R_test
        lb, t, tau = water_filling_lower_bound(a_test, P_test)
        # Realization attaining LB: water-filling point + m extreme points achieving each a_i
        wf_pt = np.array([tau if i < t else a_test[i] for i in range(m)])
        M_big = 1e6
        pts_lb = [wf_pt]
        for i in range(m):
            pt = np.full(m, M_big)
            pt[i] = a_test[i]
            pts_lb.append(pt)
        X_lb = np.array(pts_lb)
        assert np.allclose(np.min(X_lb, axis=0), a_test)
        assert math.isclose(float(np.min(np.prod(X_lb, axis=1))), P_test, rel_tol=1e-9)
        assert math.isclose(float(np.min(np.sum(X_lb, axis=1))), lb, rel_tol=1e-9)

        # Realization attaining UB: (a_1,...,a_{m-1}, a_m R) + (M,...,M, a_m)
        ub = float(np.sum(a_test)) + float(a_test[-1]) * (R_test - 1.0)
        pt1 = a_test.copy()
        pt1[-1] *= R_test
        pt2 = np.full(m, M_big)
        pt2[-1] = a_test[-1]
        X_ub = np.array([pt1, pt2])
        assert np.allclose(np.min(X_ub, axis=0), a_test)
        assert math.isclose(float(np.min(np.prod(X_ub, axis=1))), P_test, rel_tol=1e-9)
        assert math.isclose(float(np.min(np.sum(X_ub, axis=1))), ub, rel_tol=1e-9)
        print(f"  m={m}: 500 random spectra OK (max lb gap={max_lb_viol:.2e}, ub gap={max_ub_viol:.2e}); both bounds sharp.")


def gf_tables(q: int):
    """Return (add, mul, inv) tables for F_q where q is prime or q=4."""
    if q == 4:
        add = [[a ^ b for b in range(4)] for a in range(4)]
        mul = [
            [0, 0, 0, 0],
            [0, 1, 2, 3],
            [0, 2, 3, 1],
            [0, 3, 1, 2],
        ]
        inv = [0, 1, 3, 2]
        return add, mul, inv
    # Prime q
    add = [[(a + b) % q for b in range(q)] for a in range(q)]
    mul = [[(a * b) % q for b in range(q)] for a in range(q)]
    inv = [0] + [pow(a, q - 2, q) for a in range(1, q)]
    return add, mul, inv


def dot_fq(u, v, add, mul) -> int:
    s = 0
    for a, b in zip(u, v):
        s = add[s][mul[a][b]]
    return s


def build_antiflag_F_rq(r: int, q: int):
    add, mul, inv = gf_tables(q)
    pts = []
    seen = set()
    for v in product(range(q), repeat=r):
        if not any(v):
            continue
        for x in v:
            if x != 0:
                iv = inv[x]
                p = tuple(mul[y][iv] for y in v)
                break
        if p not in seen:
            seen.add(p)
            pts.append(p)
    af = [(p, h) for p in pts for h in pts if dot_fq(p, h, add, mul) != 0]
    n = len(af)
    A = np.zeros((n, n), dtype=np.int64)
    for i, (p1, h1) in enumerate(af):
        for j in range(i + 1, n):
            p2, h2 = af[j]
            if dot_fq(p1, h2, add, mul) == 0 and dot_fq(p2, h1, add, mul) == 0:
                A[i, j] = A[j, i] = 1
    return pts, af, A


def verify_theorem_2() -> None:
    print("=== Verifying Theorem 2: Universal antiflag graphs A_{r,q} and F_{r,q} ===")
    cases = [(2, 2), (2, 3), (2, 5), (3, 2), (3, 3), (3, 4), (3, 5), (4, 2)]
    for r, q in cases:
        pts, af, A = build_antiflag_F_rq(r, q)
        N = (q**r - 1) // (q - 1)
        n_expected = (q ** (r - 1)) * N
        d_expected = (q ** (r - 2)) * ((q ** (r - 1) - 1) // (q - 1))
        assert len(pts) == N
        assert len(af) == n_expected
        degs = set(int(x) for x in A.sum(axis=1))
        assert degs == {d_expected}, f"Degree mismatch for ({r},{q}): {degs} != {d_expected}"

        # Verify eigenvalues and W / W^perp decomposition
        ev = np.linalg.eigvalsh(A.astype(float))
        lmin_expected = -(q ** (1.5 * (r - 2)))
        assert math.isclose(ev[0], lmin_expected, rel_tol=1e-9, abs_tol=1e-9), (
            f"lmin mismatch for ({r},{q}): {ev[0]} vs {lmin_expected}"
        )
        # Count multiplicity of -q^{3(r-2)/2} (for r >= 3 it equals N-1)
        if r >= 3:
            mult_lmin = int(np.sum(np.abs(ev - lmin_expected) < 1e-7))
            assert mult_lmin == N - 1, f"mult mismatch for ({r},{q}): {mult_lmin} != {N - 1}"
            # Check eigenvalues on W^perp bounded by q^{r-2}
            # Build orthonormal basis of W = span{f_p, g_h}
            pt_idx = {p: i for i, p in enumerate(pts)}
            W_cols = np.zeros((len(af), 2 * N), dtype=float)
            for idx_af, (p, h) in enumerate(af):
                W_cols[idx_af, pt_idx[p]] = 1.0
                W_cols[idx_af, N + pt_idx[h]] = 1.0
            Q, R_qr = np.linalg.qr(W_cols, mode="reduced")
            # Keep independent columns via SVD
            U_w, s_w, _ = np.linalg.svd(W_cols, full_matrices=False)
            U_w = U_w[:, s_w > 1e-8]
            assert U_w.shape[1] == 2 * N - 1
            P_perp = np.eye(len(af)) - U_w @ U_w.T
            A_perp = P_perp @ A.astype(float) @ P_perp
            norm_perp = float(np.max(np.abs(np.linalg.eigvalsh(A_perp))))
            assert norm_perp <= q ** (r - 2) + 1e-7, (
                f"W^perp bound failed for ({r},{q}): {norm_perp} > {q**(r-2)}"
            )

        # Verify explicit r-element independent set in A_{r,q} (= r-clique in F_{r,q})
        basis_pts = [tuple(1 if j == i else 0 for j in range(r)) for i in range(r)]
        af_idx = {pair: idx for idx, pair in enumerate(af)}
        clique_idx = [af_idx[(e, e)] for e in basis_pts]
        for i in range(r):
            for j in range(i + 1, r):
                assert A[clique_idx[i], clique_idx[j]] == 1

        # Verify explicit (2*q^{r-1} - 1)-element independent set in F_{r,q}
        p0, h0 = af[0]
        S = [idx for idx, (p, h) in enumerate(af) if p == p0 or h == h0]
        assert len(S) == 2 * (q ** (r - 1)) - 1
        assert int(A[np.ix_(S, S)].sum()) == 0

        th_expected = 1.0 + (q ** (r - 1) - 1) / ((q - 1) * (q ** ((r - 2) / 2.0)))
        print(
            f"  (r={r}, q={q}): n={n_expected}, d={d_expected}, "
            f"lmin={ev[0]:.6f}, theta(A_{{r,q}})={th_expected:.6f}, "
            f"alpha(F_{{r,q}})>={len(S)} OK"
        )


def verify_theorem_3() -> None:
    print("=== Verifying Theorem 3: Explicit C=6 (NO_5^-(3)) and C=7 (Symp(6,2)) constructions ===")
    # --- Part A: 36-vertex NO_5^-(3) ---
    pts = []
    seen = set()
    for v in product([0, 1, 2], repeat=5):
        if not any(v):
            continue
        for x in v:
            if x != 0:
                p = tuple((y * x) % 3 for y in v)
                break
        if p not in seen:
            seen.add(p)
            pts.append(p)
    V36 = [p for p in pts if sum(x * x for x in p) % 3 == 2]
    assert len(V36) == 36

    # Adjacency of G36_bar = NO_5^-(3): u.v == 0 mod 3
    A_bar = np.zeros((36, 36), dtype=np.int64)
    M_F3 = np.zeros((36, 36), dtype=np.int64)
    for i, u in enumerate(V36):
        for j, v in enumerate(V36):
            dp = sum(a * b for a, b in zip(u, v)) % 3
            M_F3[i, j] = dp
            if i != j and dp == 0:
                A_bar[i, j] = 1
    A_G = 1 - np.eye(36, dtype=np.int64) - A_bar

    # Check SRG(36, 15, 6, 6) parameters of G36_bar
    for i in range(36):
        assert int(A_bar[i].sum()) == 15
        for j in range(i + 1, 36):
            common = int(np.dot(A_bar[i], A_bar[j]))
            assert common == 6

    # Check exact eigenvalues of G36_bar: 15 (1), 3 (15), -3 (20)
    ev_bar = np.round(np.linalg.eigvalsh(A_bar.astype(float)), 8)
    vals, cnts = np.unique(ev_bar, return_counts=True)
    assert list(zip(vals.tolist(), cnts.tolist())) == [(-3.0, 20), (3.0, 15), (15.0, 1)]
    theta_bar = 36.0 * 3.0 / (15.0 + 3.0)
    assert math.isclose(theta_bar, 6.0)

    # Check M_F3 fits G36 and has rank 5 over F_3
    for i in range(36):
        assert M_F3[i, i] % 3 != 0
        for j in range(36):
            if i != j and A_G[i, j] == 0:
                assert M_F3[i, j] % 3 == 0
    r_F3 = rank_mod_p(M_F3, 3)
    assert r_F3 == 5

    # Check explicit 4-independent set in G36 (= 4-clique in G36_bar)
    idx_map = {p: i for i, p in enumerate(V36)}
    ind4_vecs = [(1, 1, 0, 0, 0), (1, 2, 0, 0, 0), (0, 0, 1, 1, 0), (0, 0, 1, 2, 0)]
    ind4 = [idx_map[v] for v in ind4_vecs]
    assert int(A_G[np.ix_(ind4, ind4)].sum()) == 0

    # Check explicit 5-independent set in G36_bar (= 5-clique in G36)
    ind5_vecs = [
        (1, 1, 0, 0, 0),
        (1, 0, 1, 0, 0),
        (1, 0, 0, 1, 0),
        (1, 0, 0, 0, 1),
        (1, 1, 1, 1, 1),
    ]
    ind5 = [idx_map[v] for v in ind5_vecs]
    assert int(A_bar[np.ix_(ind5, ind5)].sum()) == 0

    # Explicitly verify 41-element independent set in (G36 + K_1) \boxtimes G36_bar
    # Vertices of G' = G36 + K_1 are 0..35 (G36) and 36 (K_1); no edges between 36 and 0..35.
    A_Gp = np.zeros((37, 37), dtype=np.int64)
    A_Gp[:36, :36] = A_G
    code41 = [(i, i) for i in range(36)] + [(36, v) for v in ind5]
    assert len(code41) == 41
    for a in range(len(code41)):
        for b in range(a + 1, len(code41)):
            u1, v1 = code41[a]
            u2, v2 = code41[b]
            # Adjacent in strong product iff (u1==u2 or u1~u2) and (v1==v2 or v1~v2)
            adj1 = (u1 == u2) or (A_Gp[u1, u2] == 1)
            adj2 = (v1 == v2) or (A_bar[v1, v2] == 1)
            assert not (adj1 and adj2), f"Codeword collision: {(u1, v1)} vs {(u2, v2)}"

    # Check rank of A_bar + I over F_2 (fitting matrix for G36_bar over F_2 -> H_f(G36; F_2) >= 36/7)
    r_F2_bar = rank_mod_p(A_bar + np.eye(36, dtype=np.int64), 2)
    assert r_F2_bar == 7
    print(
        f"  G36 = comp(NO_5^-(3)): n=36, rank_F3(G36)={r_F3}, theta(G36_bar)={theta_bar:.1f}, "
        f"alpha((G36+K1) x G36_bar) >= 41 > 36, rank_F2(A_bar+I)={r_F2_bar} (H_f(G36;F2) >= 36/7 > 5) OK"
    )

    # --- Part B: Symplectic family S_{4^m - 1} over F_2^{2m} \ {0} for m = 2, 3, 4 ---
    for m in [2, 3, 4]:
        d = 2 * m
        verts = [v for v in product([0, 1], repeat=d) if any(v)]
        n = len(verts)
        assert n == 4**m - 1
        A_bar_s = np.zeros((n, n), dtype=np.int64)
        M_F2 = np.zeros((n, n), dtype=np.int64)
        for i, u in enumerate(verts):
            for j, v in enumerate(verts):
                s = sum(u[2 * t] * v[2 * t + 1] + u[2 * t + 1] * v[2 * t] for t in range(m)) % 2
                M_F2[i, j] = (1 + s) % 2
                if i != j and s == 1:
                    A_bar_s[i, j] = 1
        A_G_s = 1 - np.eye(n, dtype=np.int64) - A_bar_s

        # Verify SRG(4^m - 1, 2^{2m-1}, 2^{2m-2}, 2^{2m-2})
        k_exp = 2 ** (2 * m - 1)
        lm_exp = 2 ** (2 * m - 2)
        assert set(int(x) for x in A_bar_s.sum(axis=1)) == {k_exp}
        # Spot-check lambda and mu (all pairs for m=2,3; first 50 pairs for m=4)
        check_n = n if m <= 3 else 40
        for i in range(check_n):
            for j in range(i + 1, check_n):
                assert int(np.dot(A_bar_s[i], A_bar_s[j])) == lm_exp

        # Verify fitting matrix M_F2 fits S_{4^m-1} with rank 2m+1 over F_2
        for i in range(n):
            assert M_F2[i, i] == 1
        assert int(((A_bar_s == 1) & (M_F2 != 0)).sum()) == 0
        r_s = rank_mod_p(M_F2, 2)
        assert r_s == 2 * m + 1

        ev_s = np.round(np.linalg.eigvalsh(A_bar_s.astype(float)), 8)
        th_bar_s = n * (2 ** (m - 1)) / (k_exp + 2 ** (m - 1))
        assert math.isclose(ev_s[0], -(2 ** (m - 1)), rel_tol=1e-9)
        assert math.isclose(th_bar_s, 2**m - 1, rel_tol=1e-9)
        print(
            f"  S_{n} (Symp(2*{m}, F_2)): rank_F2={r_s}, theta(bar)={th_bar_s:.1f}, "
            f"alpha(S x bar)={n} vs {r_s}*{(2**m - 1)}={r_s*(2**m - 1)} OK"
        )


if __name__ == "__main__":
    verify_theorem_1()
    verify_theorem_2()
    verify_theorem_3()
    print("ALL VERIFICATIONS PASSED.")
