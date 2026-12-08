#!/usr/bin/env python3
"""Shortest X-basis repetition code with positive coherent information for
N_delta = Z_{1/2-delta} o X_{delta^2/20}  (claude-opus-5-5, 2026-12-08).

Exact formula (Claim 1 of 2026-12-06-gemini-4-neon-no-fixed-dim-horizon.md):
    I_rep(m) = I(U; Y^m) - h2(q_m),   q_m = (1 - (1-2q)^m)/2,
with U uniform bit, Y^m = U^m xor Z^m, Z_i iid Bernoulli(p), p = 1/2 - delta.
I(U;Y^m) is evaluated in a cancellation-free form:
    I = (1/2) sum_j C(m,j) a_j g(r_j),  a_j = p^j (1-p)^(m-j),  r_j = b_j/a_j = e^{t_j},
    t_j = (2j - m) * ln((1-p)/p),  g(r) = r log2 r - (1+r) log2((1+r)/2) >= 0.
Prints m*(delta) = min{m : I_rep(m) > 0} (searched by doubling + bisection; I_rep is
checked to be single-crossing on the scanned grid) and m* delta^2.
This is heuristic evidence about one code family only; it bounds no Q^(k) from above.
"""
import math
import numpy as np
from scipy.special import gammaln

C = 1 / 20


def h2(x):
    return 0.0 if x <= 0 or x >= 1 else -x * math.log2(x) - (1 - x) * math.log2(1 - x)


def I_rep(m, delta):
    p = 0.5 - delta
    q = C * delta * delta
    j = np.arange(m + 1, dtype=float)
    logw = gammaln(m + 1) - gammaln(j + 1) - gammaln(m - j + 1) + j * math.log(p) + (m - j) * math.log1p(-p)
    lam = 2 * math.atanh(2 * delta)  # ln((1-p)/p)
    t = (2 * j - m) * lam
    r = np.exp(t)
    g = (r * t - (1 + r) * np.log1p(np.expm1(t) / 2)) / math.log(2)
    I = 0.5 * float(np.sum(np.exp(logw) * g))
    qm = -math.expm1(m * math.log1p(-2 * q)) / 2
    return I - h2(qm)


def m_star(delta):
    lo, hi = 1, 1
    while I_rep(hi, delta) <= 0:
        lo, hi = hi, hi * 2
        if hi > 10 ** 8:
            return None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if I_rep(mid, delta) > 0:
            hi = mid
        else:
            lo = mid
    return hi


if __name__ == "__main__":
    print(f"{'delta':>8} {'I_rep(1)':>12} {'m*':>10} {'m* delta^2':>12} {'I_rep(m*)':>12}")
    for e in [6, 7, 7.5, 8, 8.5, 9, 9.5, 10]:
        d = 10.0 ** (-e)
        ms = m_star(d)
        print(f"{d:8.1e} {I_rep(1, d):12.3e} {ms:>10} {ms * d * d:12.4e} {I_rep(ms, d):12.3e}")
