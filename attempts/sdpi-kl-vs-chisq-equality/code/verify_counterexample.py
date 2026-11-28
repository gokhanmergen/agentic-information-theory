#!/usr/bin/env python3
"""
Exact arithmetic certification and independent numerical verification for the disproof
of `InfoTheory.Problems.SdpiKlVsChisqEquality.Statement`.

Counterexample:
  kX = kY = 4, QX = QY = Uniform(Fin 4),
  W = Wrev = circ(23/56, 12/56, 9/56, 12/56)
  (symmetric, doubly stochastic, strictly positive, eigenvalues 1, 1/4, 1/4, 1/7).

Proved properties verified in exact integer/rational arithmetic:
  1. s_chi2(U4, W) = s_chi2(U4, Wrev) = 1/16.
  2. s_KL(U4, W) = s_KL(U4, Wrev) = 1/16, certified via an exact degree-5 polynomial
     with all 6 Bernstein coefficients strictly positive on [0, 1].
  3. At (p, q) = (5/4, 5) (satisfying 1 < p <= q and (p-1)/(q-1) = 1/16 = s_chi2),
     the explicit integer vector f = (7^4, 5^4, 4^4, 5^4) satisfies ||W f||_5^5 > ||f||_{5/4}^5,
     which via an elementary 4-line Gibbs inequality gives an explicit rational joint
     distribution Q_XY violating `inNairRibbon (W.joint QX) (5/4) 5`.

Run with:
  .venv/bin/python3 attempts/sdpi-kl-vs-chisq-equality/code/verify_counterexample.py
"""

from decimal import Decimal, getcontext
from fractions import Fraction
from functools import reduce
from math import comb, gcd, lcm

import numpy as np
from scipy.optimize import minimize

getcontext().prec = 50


def poly_add(p, q):
    n = max(len(p), len(q))
    return [
        (p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0))
        for i in range(n)
    ]


def poly_sub(p, q):
    n = max(len(p), len(q))
    return [
        (p[i] if i < len(p) else Fraction(0)) - (q[i] if i < len(q) else Fraction(0))
        for i in range(n)
    ]


def poly_mul(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_scale(p, s):
    return [a * s for a in p]


def bernstein_coeffs_unnormalized(p_int):
    """Return exact integer coefficients c_k such that
    sum_{j=0}^d p_int[j] x^j == sum_{k=0}^d c_k x^k (1 - x)^{d - k}.
    """
    d = len(p_int) - 1
    c = [
        sum(p_int[j] * comb(d - j, k - j) for j in range(k + 1))
        for k in range(d + 1)
    ]
    # Verify identity by expanding back to monomial basis
    expanded = [0] * (d + 1)
    for k, ck in enumerate(c):
        for m in range(d - k + 1):
            expanded[k + m] += ck * comb(d - k, m) * ((-1) ** m)
    assert expanded == p_int, f"Bernstein expansion mismatch: {expanded} != {p_int}"
    return c


def verify_channel_and_eigenvalues():
    print("=== 1. Channel Definition & Spectral Verification (Exact Rational) ===")
    w0, w1, w2 = Fraction(23, 56), Fraction(12, 56), Fraction(9, 56)
    W = [
        [w0, w1, w2, w1],
        [w1, w0, w1, w2],
        [w2, w1, w0, w1],
        [w1, w2, w1, w0],
    ]
    assert all(W[i][j] > 0 for i in range(4) for j in range(4))
    assert all(W[i][j] == W[j][i] for i in range(4) for j in range(4))
    assert all(sum(row) == 1 for row in W)

    # Check exact eigenvectors & eigenvalues
    evecs = [
        ([1, 1, 1, 1], Fraction(1)),
        ([1, 0, -1, 0], Fraction(1, 4)),
        ([0, 1, 0, -1], Fraction(1, 4)),
        ([1, -1, 1, -1], Fraction(1, 7)),
    ]
    for vec, lam in evecs:
        prod = [sum(W[i][j] * vec[j] for j in range(4)) for i in range(4)]
        assert prod == [lam * v for v in vec], f"Eigenvector failed for {vec}"
    print("  W = circ(23/56, 12/56, 9/56, 12/56): symmetric, strictly positive, doubly stochastic.")
    print("  Exact eigenvalues: 1, 1/4, 1/4, 1/7 => s_chi2(U4, W) = rho^2 = 1/16.")
    return W


def verify_skl_bernstein_certificate():
    print("\n=== 2. Exact Algebraic Proof of s_KL(U4, W) = 1/16 ===")
    rho = Fraction(1, 4)
    lam2 = Fraction(1, 7)

    # Verify c(1)^3 < rho
    c1 = 2 * rho / (1 + lam2)
    assert c1 == Fraction(7, 16)
    assert c1**3 == Fraction(343, 4096) < rho
    print(f"  max_{{x in [0,1]}} c(x) = c(1) = {c1}, c(1)^3 = {c1**3} < 1/4 = rho. [EXACT]")

    D1 = [Fraction(1), lam2]
    Nc = [rho, rho]
    D1_2 = poly_mul(D1, D1)
    D1_3 = poly_mul(D1_2, D1)
    Nc_3 = poly_mul(poly_mul(Nc, Nc), Nc)

    # H(x) = rho * D1^3 + Nc * D1^2 - 2 * Nc^3
    H = poly_sub(poly_add(poly_scale(D1_3, rho), poly_mul(Nc, D1_2)), poly_scale(Nc_3, 2))
    H_clean = [int(a * 32 * (7**3)) for a in H]
    assert H_clean == [5145, 3675, -21, -279]
    c_H = bernstein_coeffs_unnormalized(H_clean)
    assert all(v > 0 for v in c_H)
    print(f"  H_clean(x) = 10976 * H(x) = {H_clean}")
    print(f"  H_clean Bernstein coeffs c_k (sum c_k x^k (1-x)^(3-k)): {c_H} (all > 0) [EXACT]")

    # LHS / x^2 = [3 * rho^3 * (1 - lam2)^2 * (1 + x) * D1] / [4 * H(x)]
    Num_L = poly_scale(poly_mul([Fraction(1), Fraction(1)], D1), 3 * (rho**3) * ((1 - lam2) ** 2))
    Den_L = poly_scale(H, 4)
    R_poly = [(rho**2 - lam2**2) / 2, Fraction(0), (rho**2 - lam2**4) / 12]
    P_poly = poly_sub(poly_mul(R_poly, Den_L), Num_L)

    den = reduce(lcm, [a.denominator for a in P_poly], 1)
    P_int = [int(a * den) for a in P_poly]
    g = reduce(gcd, [abs(v) for v in P_int])
    P_red = [v // g for v in P_int]
    assert P_red == [235298, -523418, 216433, 224371, -1855, -24645]
    c_P = bernstein_coeffs_unnormalized(P_red)
    assert c_P == [235298, 653072, 475741, 86142, 179004, 126184]
    assert all(v > 0 for v in c_P)
    print(f"  Scale factor = {Fraction(den, g)}, P_red(x) = {P_red}")
    print(f"  P_red Bernstein coeffs c_k (sum c_k x^k (1-x)^(5-k)): {c_P} (all > 0) [EXACT]")
    print("  Therefore D(P W || U4) <= (1/16) D(P || U4) for all P in Delta_4. [QED]")


def verify_hc_and_nair_violation(W):
    print("\n=== 3. Exact Integer Witness Violating inNairRibbon at (p, q) = (5/4, 5) ===")
    W_int = [[23, 12, 9, 12], [12, 23, 12, 9], [9, 12, 23, 12], [12, 9, 12, 23]]

    for a, b, c in [(7, 5, 4), (8, 6, 5)]:
        f = [a**4, b**4, c**4, b**4]
        wf = [sum(W_int[y][x] * f[x] for x in range(4)) for y in range(4)]
        S_p = a**5 + 2 * (b**5) + c**5
        lhs = 64 * sum(v**5 for v in wf)
        rhs = (56**5) * (S_p**4)
        assert lhs > rhs

        # Exact rational Q_XY(x, y) = P_XY(x, y) * f(x) * g(y)^4 / Z
        g_frac = [Fraction(v, 56) for v in wf]
        Z_frac = sum(Fraction(1, 4) * (gv**5) for gv in g_frac)
        QXY = [
            [Fraction(1, 4) * W[x][y] * f[x] * (g_frac[y] ** 4) / Z_frac for y in range(4)]
            for x in range(4)
        ]
        assert sum(QXY[x][y] for x in range(4) for y in range(4)) == 1
        assert all(QXY[x][y] > 0 for x in range(4) for y in range(4))

        # Verify Q_Y(y) = (1/4) * g(y)^5 / Z
        QY = [sum(QXY[x][y] for x in range(4)) for y in range(4)]
        QX = [sum(QXY[x][y] for y in range(4)) for x in range(4)]
        for y in range(4):
            assert QY[y] == Fraction(1, 4) * (g_frac[y] ** 5) / Z_frac

        # 50-digit Decimal evaluation of exact Nair ribbon violation in bits
        ln2 = Decimal(2).ln()

        def to_dec(fr):
            return Decimal(fr.numerator) / Decimal(fr.denominator)

        def d_kl_bits(P_vec, Q_vec):
            return sum(to_dec(p) * (to_dec(p) / to_dec(q)).ln() for p, q in zip(P_vec, Q_vec)) / ln2

        PXY_flat = [Fraction(1, 4) * W[x][y] for x in range(4) for y in range(4)]
        QXY_flat = [QXY[x][y] for x in range(4) for y in range(4)]
        U4 = [Fraction(1, 4)] * 4

        D_xy = d_kl_bits(QXY_flat, PXY_flat)
        D_x = d_kl_bits(QX, U4)
        D_y = d_kl_bits(QY, U4)
        viol_bits = Decimal(4) / 5 * D_x + Decimal(4) / 5 * D_y - D_xy
        lb_bits = (Decimal(lhs) / Decimal(rhs)).ln() / (5 * ln2)
        assert viol_bits > lb_bits > 0

        print(f"  Witness (a,b,c)=({a},{b},{c}), f={f}:")
        print(f"    56*Wf = {wf}, sum f^(5/4) = {S_p}")
        print(f"    LHS = {lhs}")
        print(f"    RHS = {rhs}")
        print(f"    LHS - RHS = {lhs - rhs} > 0 [EXACT INTEGER]")
        print(f"    (4/5)D(QX||U4) + (4/5)D(QY||U4) - D(QXY||PXY) = +{viol_bits:.12e} bits")
        print(f"    Gibbs lower bound log2(||Wf||_5 / ||f||_(5/4)) = +{lb_bits:.12e} bits")


def verify_general_4th_order_formula():
    print("\n=== 4. 50-Digit Verification of Multi-Mode 4th-Order Theorem (Theorem 2) ===")
    Q = [Decimal(1) / 12, Decimal(1) / 12, Decimal(1) / 6, Decimal(1) / 6, Decimal(1) / 2]
    e1 = [Decimal(2), Decimal(-2), Decimal(1), Decimal(-1), Decimal(0)]
    e2 = [Decimal(2), Decimal(2), Decimal(-1), Decimal(-1), Decimal(0)]
    e3 = [Decimal(1), Decimal(1), Decimal(1), Decimal(1), Decimal(-1)]
    e4 = [Decimal(1), Decimal(-1), Decimal(-1), Decimal(1), Decimal(0)]

    rho, l2, l3, l4 = Decimal("0.2"), Decimal("0.15"), Decimal("-0.1"), Decimal("0.05")
    W = [
        [
            Q[y] * (1 + rho * e1[x] * e1[y] + l2 * e2[x] * e2[y] + l3 * e3[x] * e3[y] + 2 * l4 * e4[x] * e4[y])
            for y in range(5)
        ]
        for x in range(5)
    ]
    assert all(W[x][y] > 0 for x in range(5) for y in range(5))

    c2, c3, kappa = Decimal(1), Decimal(1), Decimal(3)
    C_KL = (rho**2 / 24) * (
        3 * (rho**2 * (1 - l2) ** 2 / (rho**2 - l2**2) * c2**2 + rho**2 * (1 - l3) ** 2 / (rho**2 - l3**2) * c3**2)
        - 2 * (1 - rho**2) * kappa
    )
    A_th = rho**2 * C_KL
    B_th = (rho**4 / 4) * (
        (l2 - rho**2) * (1 - l2) / (rho**2 - l2**2) * c2**2
        + (l3 - rho**2) * (1 - l3) / (rho**2 - l3**2) * c3**2
    )

    eps = Decimal("1e-8")
    for s_str in ["0.5", "2", "5", "10"]:
        s = Decimal(s_str)
        q = 1 + s
        p = 1 + rho**2 * s
        w2 = (rho**2 * (s * (l2 - rho**2) + (1 - l2)) / (2 * (rho**2 - l2**2))) * c2
        w3 = (rho**2 * (s * (l3 - rho**2) + (1 - l3)) / (2 * (rho**2 - l3**2))) * c3
        f = [1 + eps * e1[x] + (eps**2) * (w2 * e2[x] + w3 * e3[x]) for x in range(5)]
        gf = [sum(W[x][y] * f[y] for y in range(5)) for x in range(5)]
        val = (
            (sum(Q[y] * (gf[y] ** q) for y in range(5)).ln() / q)
            - (sum(Q[x] * (f[x] ** p) for x in range(5)).ln() / p)
        ) / ((q - 1) * (eps**4))
        pred = A_th * (s**2) + B_th * s + C_KL
        rel_err = abs(val - pred) / abs(pred)
        assert rel_err < Decimal("1e-14")
        print(f"  s={s_str:>4}: numeric={float(val):+.12e}, formula={float(pred):+.12e}, rel_err={float(rel_err):.2e}")


def independent_numerical_sanity_check():
    print("\n=== 5. Independent Numerical Sanity Check on Delta_4 & Ribbon Profile ===")
    W_np = np.array([[23, 12, 9, 12], [12, 23, 12, 9], [9, 12, 23, 12], [12, 9, 12, 23]], float) / 56.0
    U4 = np.ones(4) / 4.0

    def kl_nat(p, q):
        m = p > 0
        return np.sum(p[m] * np.log(p[m] / q[m]))

    rng = np.random.default_rng(2026)
    pts = rng.dirichlet([0.5, 0.5, 0.5, 0.5], size=50000)
    diffs = np.array([kl_nat(p @ W_np, U4) - (1 / 16) * kl_nat(p, U4) for p in pts])
    print(f"  50,000 random Dirichlet points max(D(pW||U4) - (1/16)D(p||U4)) = {np.max(diffs):+.4e} (all <= 0)")
    assert np.max(diffs) <= 0.0

    # Check eta_chi2(W) on [0, 1/2, 0, 1/2]
    p_face = np.array([0.5, 0.0, 0.5, 0.0])
    q_face = p_face @ W_np
    M = (np.sqrt(p_face)[:, None] * W_np) / np.sqrt(q_face)[None, :]
    sv = np.linalg.svd(M, compute_uv=False)
    print(f"  Channel-level s_chi2([1/2,0,1/2,0], W) = {sv[1]**2:.8f} = 49/448 = 7/64 > 1/16 (non-concave regime!)")


if __name__ == "__main__":
    W = verify_channel_and_eigenvalues()
    verify_skl_bernstein_certificate()
    verify_hc_and_nair_violation(W)
    verify_general_4th_order_formula()
    independent_numerical_sanity_check()
    print("\nALL CHECKS PASSED SUCCESSFULLY.")
