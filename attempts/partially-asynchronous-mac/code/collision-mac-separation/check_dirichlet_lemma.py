"""Sanity check (not load-bearing; the lemma is proved analytically in Claim 7's
proof) of the Dirichlet-kernel lemma used in the converse:

  For n >= 3, d = floor(alpha n) with m = 2d+1 <= n, and
     phi_n(k) = sin(pi k m / n) / (m sin(pi k / n)),  k = 1..n-1,
  we have  max_k |phi_n(k)| <= max(1/2, phi_n(1)),  and
  phi_n(1) -> sin(2 pi alpha)/(2 pi alpha).

Computed with mpmath at 40 significant digits for every n in [3, NMAX].
"""
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 40
NMAX = 1500
ALPHAS = [Fraction(1, 5), Fraction(19, 100), Fraction(1, 4), Fraction(1, 10),
          Fraction(1, 3), Fraction(9, 20), Fraction(1, 20)]


def phi(n, m, k):
    return mp.sin(mp.pi * k * m / n) / (m * mp.sin(mp.pi * k / n))


worst_violation = mp.mpf(-1)
checked = 0
for a in ALPHAS:
    lim = mp.sin(2 * mp.pi * a.numerator / a.denominator) / (2 * mp.pi * a.numerator / a.denominator)
    maxratio = mp.mpf(0)
    for n in range(3, NMAX + 1):
        d = (a.numerator * n) // a.denominator
        m = 2 * d + 1
        if m > n or d == 0:
            continue
        p1 = phi(n, m, 1)
        bound = max(mp.mpf(1) / 2, p1)
        eta = max(abs(phi(n, m, k)) for k in range(1, n))
        worst_violation = max(worst_violation, eta - bound)
        checked += 1
        if n == NMAX or n == NMAX - 1:
            last = (n, p1)
    print(f"alpha={str(a):6s} limit sinc(2 pi alpha)={float(lim):.10f}  "
          f"phi_n(1) at n={last[0]}: {float(last[1]):.10f}")
print(f"checked (alpha,n) pairs: {checked}")
print(f"max over all of [eta_n - max(1/2, phi_n(1))] = {mp.nstr(worst_violation, 8)} "
      f"(<= 0 means lemma holds)")
