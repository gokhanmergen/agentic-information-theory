#!/usr/bin/env python3
"""Certified (mpmath interval arithmetic) evaluation of maximal-error ray capacities.

Part A (Claims 3-5): for an F_q-linear switching MAC with per-controller-symbol
capacities c_s, the maximal-error ray capacity along (1,1) is
    t* = max_Q min( sum_s Q(s) c_s , H(Q) ),
attained on the Gibbs family Q_lam(s) ~ 2^{lam c_s}, lam >= 0, at the crossing
a(Q_lam) = H(Q_lam).  We enclose t* by interval bisection on lam: the sign of
g(lam) = a(Q_lam) - H(Q_lam) is certified at the two endpoints, and since a(Q_lam)
is increasing in lam, t* lies in [a(Q_lam_lo), a(Q_lam_hi)] (interval-evaluated).

Part B (Claim 6): binary adder MAC, ray (2,1).  The average-error ray capacity is
exactly 1/2.  From Austrin-Kaski-Koivisto-Nederlof (2018, Thm 1, valid for every n):
any UDCP with |A| >= 2^{(1-eps)n}, |B| = 2^{beta n} has beta <= 0.4228 + sqrt(eps).
Hence the maximal-error (= zero-error) ray capacity t satisfies
t <= 0.4228 + sqrt(1 - 2t), i.e. t <= t0 = (1 - u^2)/2, u = sqrt(1.1544) - 1.
We enclose t0 and the gap 1/2 - t0.
"""
from mpmath import iv, mpf

iv.prec = 120


def log2(x):
    return iv.log(x) / iv.log(2)


def gibbs(c, lam):
    w = [iv.mpf(2) ** (lam * cs) for cs in c]
    Z = sum(w)
    return [wi / Z for wi in w]


def a_of(c, Q):
    return sum(qi * cs for qi, cs in zip(Q, c))


def H_of(Q):
    return -sum(qi * log2(qi) for qi in Q)


def ray11(name, c, lam_hi_start=mpf(64), iters=200):
    c = [iv.mpf(x) if not isinstance(x, type(iv.mpf(0))) else x for x in c]
    lo, hi = mpf(0), lam_hi_start
    g = lambda lam: a_of(c, gibbs(c, iv.mpf(lam))) - H_of(gibbs(c, iv.mpf(lam)))
    assert g(lo).b < 0, "g(0) must be certifiably negative"
    assert g(hi).a > 0, "g(hi) must be certifiably positive"
    for _ in range(iters):
        mid = (lo + hi) / 2
        gm = g(mid)
        if gm.b < 0:
            lo = mid
        elif gm.a > 0:
            hi = mid
        else:
            break
    lower = a_of(c, gibbs(c, iv.mpf(lo))).a
    upper = a_of(c, gibbs(c, iv.mpf(hi))).b
    enc = iv.mpf([lower, upper])
    assert enc.delta < mpf('1e-12')
    print(f"[{name}] c = {[iv.nstr(x, 12) for x in c]}")
    print(f"   ray (1,1): t* in {iv.nstr(enc, 15)}  (width < 1e-12)"
          f"   (lam in [{float(lo):.12f}, {float(hi):.12f}])")
    return lower, upper


def h2(p):
    p = iv.mpf(p)
    return -p * log2(p) - (1 - p) * log2(1 - p)


def main():
    print("Part A: maximal-error = average-error ray capacities along (1,1)")
    # Vanroose binary switching MAC: s=0 erases (c=0), s=1 noiseless bit (c=1).
    ray11("binary switching (Vanroose)", [0, 1])
    # Noisy binary switching MAC: s=1 is a BSC(1/10): c = 1 - h(1/10).
    c1 = 1 - h2(iv.mpf(1) / 10)
    ray11("noisy binary switching, BSC(1/10)", [iv.mpf(0), c1])
    # E2: X1 = F_2^2, controller symbols reveal 0, 1, 1, 2 bits.
    ray11("F_2^2 four-symbol controller", [0, 1, 1, 2])
    # Ternary switching: c = (0, log2 3).
    ray11("ternary switching", [iv.mpf(0), log2(iv.mpf(3))])

    print("Part B: binary adder MAC, ray (2,1)")
    k = iv.mpf('0.4228')
    # t = k + sqrt(1-2t); put s = sqrt(1-2t) >= 0: (1-s^2)/2 = k + s  <=>  s^2 + 2s + (2k-1) = 0
    s = -1 + iv.sqrt(1 - (2 * k - 1))
    t0 = (1 - s * s) / 2
    # sanity: residual of the defining equation encloses 0
    resid = t0 - k - iv.sqrt(1 - 2 * t0)
    assert resid.a <= 0 <= resid.b
    gap = iv.mpf(1) / 2 - t0
    print(f"   C_avg ray(2,1) = 1/2 exactly;  C_max ray(2,1) <= t0 in {iv.nstr(t0, 15)}")
    print(f"   certified gap 1/2 - t0 in {iv.nstr(gap, 15)}  (certified > 0.0027: {gap.a > mpf('0.0027')})")
    assert gap.a > mpf('0.0027')

    # Ray (1,1) from the (unrefereed, 2026) sum-rate bound R1+R2 < 1.480063425539 (Yu,
    # arXiv:2609.33625, abstract).  C_avg ray(1,1) = 3/4 exactly.
    s_yu = iv.mpf('1.480063425539')
    t11 = s_yu / 2
    gap11 = iv.mpf(3) / 4 - t11
    print(f"   [conditional on Yu 2026] C_max ray(1,1) <= {iv.nstr(t11, 15)} < 3/4;"
          f" gap in {iv.nstr(gap11, 12)}")
    assert gap11.a > mpf('0.0099')
    print("ALL CERTIFICATES PASSED")


if __name__ == "__main__":
    main()
