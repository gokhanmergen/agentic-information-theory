#!/usr/bin/env python3
"""Independent referee checks for 2026-12-05-gemini-4-neon-explicit-dense-frankl.md.

Standard library only (fractions, random, math). Run:
    python3 referee_dense_frankl.py
Exit code 0 means every assertion passed. Runtime ~10-20 s.

Parts
  A. Exhaustive exact check, all union-closed F in 2^[n], n <= 4, |F| >= 2, plus
     random union-closed families for n = 5, 6, 7 (union closures of random
     collections, seed 20261206), of
       - identity (1'): 4(mu - sum D) + 2 sum d(1-2d) + 4 sum_{|S|>=3}(|S|-2) fhat^2
                        = 4 eps + 8 eps^2,
       - sum_i D_i = |C(F)| / 2^n and Karpas's cover bound |C(F)| <= 2^{n-1},
       - the slice-stability lemma (Claim 2) on every coordinate pair.
  B. Re-certification of the Claim 3 / Claim 4(a) constants in exact rational
     arithmetic with explicit outward bounds (no floating point).
  C. The Claim 4(b) gap: alpha = 1/2 - eps exceeds x_+ = (1 + sqrt(1-4R))/4,
     R = 4 eps + 8 eps^2, for every eps in (0, 1/20], so the step
     "delta_i < x_+ for all i" is unsupported; and the residual "bad case"
     forces sum_i D_i > 1/2, i.e. it is exactly what Karpas's cover bound excludes.
"""
from fractions import Fraction as Fr
from itertools import combinations
from math import isqrt
import random

# ---------------------------------------------------------------- helpers

def is_union_closed(mask, N):
    members = [x for x in range(N) if mask >> x & 1]
    for a in members:
        for b in members:
            if not mask >> (a | b) & 1:
                return False
    return True


def wht(vec):
    """Unnormalised Walsh-Hadamard transform on integers; fhat(S) = out[S] / N."""
    v = list(vec)
    h = 1
    while h < len(v):
        for i in range(0, len(v), 2 * h):
            for j in range(i, i + h):
                x, y = v[j], v[j + h]
                v[j], v[j + h] = x + y, x - y
        h *= 2
    return v


def check_family(mask, n):
    """Return (cover size) after asserting identity (1') and the slice lemma."""
    N = 1 << n
    inF = [bool(mask >> x & 1) for x in range(N)]
    sizeF = sum(inF)
    f = [0 if b else 1 for b in inF]          # indicator of complement A
    F_hat = wht(f)                            # N * fhat
    mu = Fr(N - sizeF, N)
    eps = mu - Fr(1, 2)
    D = [0] * n
    U = [0] * n
    cover = set()
    for s in range(N):
        if inF[s]:
            continue
        for i in range(n):
            b = 1 << i
            if s & b and inF[s ^ b]:
                D[i] += 1
                cover.add(s)
            if not s & b and inF[s | b]:
                U[i] += 1
    # each cover set is counted in exactly one D_i (union-closure)
    assert sum(D) == len(cover), (mask, n)
    assert len(cover) <= N // 2, ("Karpas cover bound violated", mask, n)
    delta = [Fr(D[i] - U[i], N) for i in range(n)]
    for i in range(n):
        assert delta[i] == Fr(-F_hat[1 << i], N)
        # delta_i = alpha (1 - 2 p_i)
        c_i = sum(1 for x in range(N) if inF[x] and x >> i & 1)
        assert delta[i] == Fr(sizeF, N) * (1 - 2 * Fr(c_i, sizeF))
    hi = sum((bin(S).count("1") - 2) * Fr(F_hat[S] ** 2, N * N)
             for S in range(N) if bin(S).count("1") >= 3)
    lhs = 4 * (mu - Fr(sum(D), N)) + 2 * sum(d * (1 - 2 * d) for d in delta) + 4 * hi
    assert lhs == 4 * eps + 8 * eps ** 2, (mask, n)
    # slice lemma on every ordered coordinate pair (a, b): F_00 dense, F_11 dense
    hits = 0
    if n >= 3:
        Q = 1 << (n - 2)
        for a, b in combinations(range(n), 2):
            ma, mb = 1 << a, 1 << b
            c00 = sum(1 for x in range(N) if inF[x] and not x & ma and not x & mb)
            c11 = sum(1 for x in range(N) if inF[x] and x & ma and x & mb)
            if 16 * c00 >= 15 * Q and 4 * c11 >= 3 * Q:
                hits += 1
                rest = sum(2 * sum(1 for x in range(N) if inF[x] and x >> j & 1) - sizeF
                           for j in range(n) if j not in (a, b))
                assert rest >= 0, ("slice lemma violated", mask, n, a, b)
    return len(cover), hits


def union_closure(sets, N):
    fam = set(sets)
    frontier = list(fam)
    while frontier:
        new = []
        for x in frontier:
            for y in list(fam):
                z = x | y
                if z not in fam:
                    fam.add(z)
                    new.append(z)
        frontier = new
    mask = 0
    for x in fam:
        mask |= 1 << x
    return mask


def part_A():
    print("=== A. identity (1'), cover bound, slice lemma ===")
    for n in (1, 2, 3, 4):
        N = 1 << n
        cnt = hits = maxc = 0
        for mask in range(1 << N):
            if bin(mask).count("1") < 2 or not is_union_closed(mask, N):
                continue
            c, h = check_family(mask, n)
            cnt += 1
            hits += h
            maxc = max(maxc, c)
        print(f"  n={n}: {cnt} union-closed families (|F|>=2), max |C(F)|={maxc} "
              f"<= {N // 2}, slice-lemma hits={hits}: all OK")
    rng = random.Random(20261206)
    for n, trials in ((5, 3000), (6, 1500), (7, 400)):
        N = 1 << n
        hits = maxc = 0
        for _ in range(trials):
            k = rng.randint(1, 2 * n)
            p = rng.choice((0.2, 0.4, 0.5, 0.7))
            gens = [sum(1 << i for i in range(n) if rng.random() < p) for _ in range(k)]
            if rng.random() < 0.5:
                gens.append(0)
            mask = union_closure(gens, N)
            if bin(mask).count("1") < 2:
                continue
            c, h = check_family(mask, n)
            hits += h
            maxc = max(maxc, c)
        print(f"  n={n}: {trials} random union-closed families, max |C(F)|={maxc} "
              f"<= {N // 2}, slice-lemma hits={hits}: all OK")


# ---------------------------------------------------------------- part B

E_DN, E_UP = Fr(2718281828, 10 ** 9), Fr(2718281829, 10 ** 9)


def sqrt_up(x, prec=10 ** 30):
    """Rational upper bound for sqrt(x), x >= 0 rational."""
    num = x.numerator * prec * prec
    r = isqrt(num // x.denominator) + 1
    return Fr(r, prec)


def sqrt_dn(x, prec=10 ** 30):
    num = x.numerator * prec * prec
    r = isqrt(num // x.denominator)
    return Fr(max(r - 1, 0), prec)


def exp_neg_up(y, terms=400):
    """Upper bound for exp(-y), y > 0: 1 / (partial Taylor sum of e^y)."""
    s, t = Fr(1), Fr(1)
    for k in range(1, terms):
        t = t * y / k
        s += t
    return 1 / s


def part_B():
    print("=== B. rational re-certification of Claim 3 and Claim 4(a) ===")
    eta = Fr(322, 10 ** 12)          # 3.22e-10
    M = Fr(90)
    a_up = E_UP                       # a = e*sqrt(s) <= e, s <= 1
    assert M >= a_up
    # the bracket and exp(-M/a) are increasing in a, so a_up gives an upper bound
    # (to save time the exponent uses a rational lower bound of M/a_up)
    y = Fr(int(M / a_up * 10 ** 12), 10 ** 12)      # <= M / a_up
    tail = exp_neg_up(1 + y) * ((M * M - 1) ** 2
                                + 4 * a_up * (M ** 3 + 3 * a_up * M ** 2 + 6 * a_up ** 2 * M + 6 * a_up ** 3))
    # (the bracket's last term -4a(M+a) is dropped, which only enlarges the bound)
    Delta = (M + 1) ** 2 * eta + tail
    s_dn = 1 - eta
    d1 = s_dn / 3 - Delta / (6 * s_dn)               # lower bound for d_{1,min}
    assert d1 > Fr(2, 7)
    sq_half = sqrt_up(Delta / 2)
    C_cut = 36 * (d1 + sq_half) * Delta / (d1 - Fr(2, 7)) ** 2
    S_Hc = (sqrt_up(Delta) / 2 + C_cut) ** 2 / (d1 - C_cut)
    eta_tot = eta + C_cut + S_Hc
    print(f"  Delta <= {float(Delta):.6e}, d1min >= {float(d1):.7f}, "
          f"C_cut <= {float(C_cut):.6f}, S_Hc <= {float(S_Hc):.6f}")
    print(f"  eta_tot <= {float(eta_tot):.7f} < 1/64 = {1/64}: {eta_tot < Fr(1, 64)}")
    assert eta_tot < Fr(1, 64)
    # Claim 4(a): eta <= 12 eps^2 + 4 x_-(eps)^2 <= 3.22e-10 for 0 < eps <= 5e-6
    eps = Fr(5, 10 ** 6)
    x_minus = 8 * eps ** 2 / (1 + sqrt_dn(1 - 32 * eps ** 2))
    eta_a = 12 * eps ** 2 + 4 * x_minus ** 2
    print(f"  Claim 4(a): eta <= {float(eta_a):.6e} <= 3.22e-10: {eta_a <= eta}")
    assert eta_a <= eta


# ---------------------------------------------------------------- part C

def part_C():
    print("=== C. Claim 4(b) gap ===")
    worst = None
    for k in range(1, 400):
        eps = Fr(1, 20) * Fr(9, 10) ** (k - 1)
        R = 4 * eps + 8 * eps ** 2
        alpha = Fr(1, 2) - eps
        x_plus_up = (1 + sqrt_up(1 - 4 * R)) / 4
        # analytic bound: sqrt(1-t) <= 1 - t/2, so x_+ <= 1/2 - R/2 = 1/2 - 2 eps - 4 eps^2
        assert x_plus_up <= Fr(1, 2) - R / 2 + Fr(1, 10 ** 29)
        assert alpha > x_plus_up, eps
        gap = alpha - x_plus_up
        worst = (eps, gap) if worst is None or gap / eps < worst[1] / worst[0] else worst
    print("  alpha - x_+(eps) > 0 for all 399 tested eps in [0.9^398/20, 1/20]; "
          f"min (alpha - x_+)/eps = {float(worst[1] / worst[0]):.6f}")
    eps = Fr(8, 10 ** 11)
    R = 4 * eps + 8 * eps ** 2
    x_plus_up = (1 + sqrt_up(1 - 4 * R)) / 4
    alpha = Fr(1, 2) - eps
    print(f"  at eps = 8e-11: alpha - x_+ >= {float(alpha - x_plus_up):.4e} > 0")
    # bad case: some delta_i in [x_+, alpha]; min of d(1-2d) there is at alpha:
    #   alpha(1 - 2 alpha) = 2 eps (1/2 - eps) = eps - 2 eps^2,
    # so 4(mu - sum D) <= R - 2(eps - 2 eps^2) = 2 eps + 12 eps^2 and
    #   sum D >= 1/2 + eps/2 - 3 eps^2 > 1/2.
    for eps in (Fr(8, 10 ** 11), Fr(5, 10 ** 6), Fr(1, 20)):
        R = 4 * eps + 8 * eps ** 2
        x_plus_dn = (1 + sqrt_dn(1 - 4 * R)) / 4
        alpha = Fr(1, 2) - eps
        assert x_plus_dn * (1 - 2 * x_plus_dn) >= alpha * (1 - 2 * alpha) - Fr(1, 10 ** 28)
        mu = Fr(1, 2) + eps
        sumD_lb = mu - (R - 2 * alpha * (1 - 2 * alpha)) / 4
        assert sumD_lb == Fr(1, 2) + eps / 2 - 3 * eps ** 2 and sumD_lb > Fr(1, 2)
    print("  bad case => sum_i D_i >= 1/2 + eps/2 - 3 eps^2 > 1/2 (violates Karpas's cover bound)")
    # frequency of the bad coordinate: p_i = (1 - delta_i/alpha)/2 <= (1 - x_+/alpha)/2
    eps = Fr(8, 10 ** 11)
    R = 4 * eps + 8 * eps ** 2
    x_plus_dn = (1 + sqrt_dn(1 - 4 * R)) / 4
    pi_up = (1 - x_plus_dn / (Fr(1, 2) - eps)) / 2
    print(f"  at eps = 8e-11 the bad coordinate has p_i <= {float(pi_up):.6e}")
    # p_i < 2 eps in the bad case for all 0 < eps <= 1/40: x_+ > alpha (1 - 4 eps)
    # reduces to 8 - 208 eps + 384 eps^2 - 256 eps^3 > 0; spot-check exactly
    for k in range(0, 300):
        eps = Fr(1, 40) * Fr(9, 10) ** k
        R = 4 * eps + 8 * eps ** 2
        x_plus_dn = (1 + sqrt_dn(1 - 4 * R)) / 4
        assert x_plus_dn > (Fr(1, 2) - eps) * (1 - 4 * eps), eps
        assert 8 - 208 * eps + 384 * eps ** 2 - 256 * eps ** 3 > 0
    print("  bad coordinate has p_i < 2 eps for all tested eps in (0, 1/40]")


if __name__ == "__main__":
    part_A()
    part_B()
    part_C()
    print("ALL CHECKS PASSED")
