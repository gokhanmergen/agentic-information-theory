"""Average-error first-order covert constant (binary input, KL covertness).

Companion to 2026-12-06-claude-opus-5-5-average-error-first-order.md.

phi_mu(a) = E_{X~N(0,1)} h(1 - mu + mu*exp(a X - a^2/2)),  h(t) = t ln t,
is the KL divergence (nats) of mu*N(a,1) + (1-mu)*N(0,1) from N(0,1).
a*(mu, delta) is the unique a > 0 with phi_mu(a) = delta.
Theorem: lim log M*_avg(n, eps, delta)/sqrt(n) = D(P1||P0)/sqrt(chi2(Q1||Q0)) * a*(1-eps, delta).

Part 1  Table of a*(mu, delta) against the elementary bracket
        sqrt(2 delta/mu) <= a* <= sqrt(2 delta)/mu  (convexity / linear test).
Part 2  Finite-n check of the achievability limit: for a binary warden
        (Q0 = Bern(0.3), Q1 = Bern(0.7)) the exact divergence
        D(mu F + (1-mu) Q0^n || Q0^n), F = warden law of a uniform weight-w
        input with w = round(a sqrt(n)/sqrt(chi2)), computed through the
        sufficient count statistic, approaches phi_mu(a).

Run: python3 average_error_first_order.py   (numpy, scipy; a few seconds)
"""

from math import exp, log, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import gammaln
from scipy.stats import binom


def h(t):
    return t * np.log(t) if t > 0 else 0.0


def phi(mu, a):
    f = lambda x: h(1 - mu + mu * exp(a * x - a * a / 2)) * exp(-x * x / 2) / sqrt(2 * np.pi)
    lo, hi = -12.0, a + 12.0
    val, _ = quad(f, lo, hi, limit=400, epsabs=1e-13, epsrel=1e-11)
    return val


def a_star(mu, delta):
    hi = 1.0
    while phi(mu, hi) < delta:
        hi *= 2
    return brentq(lambda a: phi(mu, a) - delta, 0.0, hi, xtol=1e-12)


def part1():
    print("Part 1:  eps   delta     a*(1-eps,delta)   sqrt(2d/mu)   sqrt(2d)/mu   a*/sqrt(2d)")
    for delta in [0.01, 0.1, 1.0]:
        for eps in [0.0, 0.1, 0.3, 0.5, 0.9]:
            mu = 1 - eps
            a = a_star(mu, delta)
            lo, up = sqrt(2 * delta / mu), sqrt(2 * delta) / mu
            assert lo - 1e-9 <= a <= up + 1e-9
            print(f"Part 1: {eps:4.2f}  {delta:5.2f}   {a:14.8f}   {lo:11.6f}   {up:11.6f}   {a/sqrt(2*delta):9.6f}")


def exact_mixture_kl(n, w, mu, p0=0.3, p1=0.7):
    """D(mu F + (1-mu) Q0^n || Q0^n) for binary Z, via the count of ones."""
    k = np.arange(n + 1)
    log_q0 = binom.logpmf(k, n, p0)
    # log F(k) = logsumexp_j [log Bin(j; w, p1) + log Bin(k-j; n-w, p0)]
    la = binom.logpmf(np.arange(w + 1), w, p1)
    li = binom.logpmf(np.arange(n - w + 1), n - w, p0)
    log_F = np.full(n + 1, -np.inf)
    for j in range(w + 1):
        log_F[j:j + n - w + 1] = np.logaddexp(log_F[j:j + n - w + 1], la[j] + li)
    # q0 * t ln t with t = 1 - mu + mu F/q0, written as ((1-mu) q0 + mu F) * ln t
    log_t = np.logaddexp(log(1 - mu), log(mu) + log_F - log_q0)
    mass = (1 - mu) * np.exp(log_q0) + mu * np.exp(log_F)
    return float(np.sum(mass * log_t))


def part2():
    p0, p1 = 0.3, 0.7
    chi2 = (p1 - p0) ** 2 / p0 + (p1 - p0) ** 2 / (1 - p0)
    print(f"Part 2: chi2(Q1||Q0) = {chi2:.6f}")
    for mu, a in [(0.7, 1.0), (0.5, 2.0)]:
        target = phi(mu, a)
        print(f"Part 2: mu={mu}, a={a}: phi_mu(a) = {target:.6f}")
        for n in [100, 1000, 10000, 100000, 1000000]:
            w = int(round(a * sqrt(n) / sqrt(chi2)))
            a_eff = w * sqrt(chi2) / sqrt(n)
            d = exact_mixture_kl(n, w, mu)
            print(f"Part 2:   n={n:8d} w={w:5d}  D_n = {d:.6f}  phi_mu(a_eff) = {phi(mu, a_eff):.6f}  diff = {d - phi(mu, a_eff):+.2e}")


if __name__ == "__main__":
    part1()
    part2()
