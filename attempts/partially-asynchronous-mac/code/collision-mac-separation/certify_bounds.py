"""Certified (exact rationals + mpmath.iv interval arithmetic) check of the
three-way separation for the noiseless collision MAC W_K on the symmetric ray
(w1, w2) = (1, 1).  L = log2 K, 0 < alpha < 1/2.  Proved in the attempt file:

  r_async(K) = 1 + L/4                                       (Claim 4)
  C_ray(W_K, alpha, 1, 1) >= (1/2 - alpha) L                 (Claim 5)
  C_ray(W_K, alpha, 1, 1) <= 1 + L * min(m*(E_alpha), (1+eta(alpha))/4)   (Claims 7-9)
     E_alpha  = 2 * int_0^{1/2} max(1, ceil(x/(2 alpha))) dx      (exact rational)
     m*(E)    = ((2E+1) - sqrt(4E^2+1)) / 2
     eta(alpha) = max(1/2, sin(2 pi alpha)/(2 pi alpha))
  r_sync(K) = log2(K+1)/2  (TDMA midpoint, in conv C_async)
  (L, 0), (0, L) in C_alpha                                  (Claim 6)
Checked:  r_async < lower  and  upper < r_sync  and  upper < L/2.
Deterministic; parameters are in INSTANCES.
"""
from fractions import Fraction
import math
from mpmath import iv

iv.dps = 50

INSTANCES = [  # (L = log2 K, alpha)
    (12, Fraction(3, 20)),
    (12, Fraction(4, 25)),
    (24, Fraction(1, 5)),
    (21, Fraction(1, 5)),
]


def E_alpha(alpha):
    """Exact value of 2*int_0^{1/2} max(1, ceil(x/w)) dx, w = 2 alpha."""
    w = 2 * alpha
    half = Fraction(1, 2)
    tot = Fraction(0)
    k = 1
    while (k - 1) * w < half:
        lo, hi = (k - 1) * w, min(k * w, half)
        tot += k * (hi - lo)
        k += 1
    return 2 * tot


def mstar_iv(E):
    E = iv.mpf(E.numerator) / E.denominator
    return ((2 * E + 1) - iv.sqrt(4 * E * E + 1)) / 2


def eta_iv(alpha):
    x = 2 * iv.pi * iv.mpf(alpha.numerator) / alpha.denominator
    s = iv.sin(x) / x
    return iv.mpf([max(s.a, iv.mpf(0.5).a), max(s.b, iv.mpf(0.5).b)])


def ivmin(x, y):
    return iv.mpf([min(x.a, y.a), min(x.b, y.b)])


def check(L, alpha):
    K = 2 ** L
    r_async = 1 + Fraction(L, 4)
    lower = (Fraction(1, 2) - alpha) * L
    E = E_alpha(alpha)
    ms = mstar_iv(E)
    fo = (1 + eta_iv(alpha)) / 4
    coef = ivmin(ms, fo)
    upper = 1 + L * coef
    r_sync = iv.log(iv.mpf(K + 1), 2) / 2
    ok1 = lower > r_async
    ok2 = upper.b < r_sync.a
    ok3 = upper.b < iv.mpf(L).a / 2
    print(f"L={L} (K=2^{L}={K}), alpha={alpha}:")
    print(f"  r_async = {r_async} = {float(r_async):.6f}")
    print(f"  lower   = {lower} = {float(lower):.6f}")
    print(f"  E_alpha = {E};  m*(E_alpha) in [{float(ms.a):.12f}, {float(ms.b):.12f}]")
    print(f"  Fourier coefficient (1+eta)/4 in [{float(fo.a):.12f}, {float(fo.b):.12f}]")
    print(f"  upper   in [{float(upper.a):.10f}, {float(upper.b):.10f}]")
    print(f"  r_sync  in [{float(r_sync.a):.12f}, {float(r_sync.b):.12f}]")
    print(f"  r_async < lower: {ok1};  upper < r_sync: {ok2};  upper < L/2 (non-convex): {ok3}")
    return ok1 and ok2 and ok3


def En_finite(n, alpha):
    d = (alpha.numerator * n) // alpha.denominator
    tot = 0
    for u in range(n):
        uu = min(u, n - u)
        tot += max(1, -(-uu // (2 * d)))
    return Fraction(tot, n)


def min_L_table():
    print("\nInformational (float, not load-bearing): minimal integer L giving the separation")
    best = None
    for k in range(1, 250):
        a = Fraction(k, 1000)
        E = float(E_alpha(a))
        ms = ((2 * E + 1) - math.sqrt(4 * E * E + 1)) / 2
        x = 2 * math.pi * float(a)
        coef = min(ms, (1 + max(0.5, math.sin(x) / x)) / 4)
        L = 1
        while not ((float(Fraction(1, 2) - a) * L > 1 + L / 4) and
                   (1 + L * coef < (L + math.log2(1 + 2.0 ** (-L))) / 2)):
            L += 1
            if L > 100000:
                break
        if best is None or L < best[0]:
            best = (L, float(a))
        if k % 25 == 0:
            print(f"  alpha={float(a):.3f}: E={E:.4f} coef={coef:.5f} minimal L={L}")
    print(f"  grid minimum: L={best[0]} at alpha={best[1]}")


if __name__ == "__main__":
    allok = True
    for L, a in INSTANCES:
        allok &= check(L, a)
    print("\nALL INSTANCES CERTIFIED:", allok)
    print("\nConvergence E_n -> E_alpha (exact rationals, informational):")
    for a in [Fraction(3, 20), Fraction(1, 5)]:
        print(f"  alpha={a}: E_alpha={E_alpha(a)}; " + ", ".join(
            f"E_{n}={float(En_finite(n, a)):.5f}" for n in [100, 1000, 10000, 100001]))
    min_L_table()
