#!/usr/bin/env python3
"""Independent re-check (claude-opus-5-5, 2026-11-28) of
attempts/renyi-entropy-power-sharp/2026-11-27-gemini-4-neon.md, Claims 2-4.
Written from scratch; does not import the gemini script.

A. c_RS(alpha, t) := max_lam K(lam) t^(1-lam)/(1+t)  (the n = 2 Young+Hoelder bound with the
   optimal exponent; Ram-Sason Thm 2 / Cor 3) versus the d -> infinity limit for
   Unif(B) + Unif(rB), t = r^2, computed by *direct numerical maximisation* of the Laplace
   exponent  max_R [ln R + alpha ln rho_rate(R)]  (no closed forms used).
B. Exact finite-d values of N_a(X+Y)/(N_a(X)+N_a(Y)) for the same pair, from lens volumes
   (cap volumes by log-space quadrature), d = 10 ... 3000, to see the convergence.
C. n-fold balls: L_n from the Gram-matrix large-deviation formula, and the r0-optimisation of
   the factorised lower bound, versus c_*(alpha, n).
D. 1D, alpha = 2: generalized Gaussian (parabola) versus the Jaye-Livshyts-Paouris-Pivovarov
   iterates f2, f3 (arXiv:1904.08038, Sec. 6), i.i.d. summands.
"""
import numpy as np
from scipy.optimize import minimize_scalar
from scipy.signal import fftconvolve


def c_star_n(a, n):
    return a ** (1 / (a - 1)) * (1 - (a - 1) / (n * a)) ** (n * a / (a - 1) - 1)


def c_RS(a, t):
    A = (a - 1) / a
    ap = 1 / A

    def neglog(lam):
        logK = ((ap - lam) * np.log(1 - lam * A) + (ap - 1 + lam) * np.log(1 - (1 - lam) * A)
                - lam * np.log(lam) - (1 - lam) * np.log(1 - lam) - (ap - 1) * np.log(1 - A))
        return -(logK + (1 - lam) * np.log(t) - np.log(1 + t))
    r = minimize_scalar(neglog, bounds=(1e-12, 1 - 1e-12), method='bounded', options={'xatol': 1e-13})
    return float(np.exp(-r.fun))


def ball_limit(a, r):
    t = r * r
    R0 = np.sqrt(1 - t)

    def negexp(R):
        d1 = (R * R + 1 - t) / (2 * R)
        h2 = 1 - d1 * d1
        return -(np.log(R) + a * 0.5 * np.log(h2 / t))
    if r < 1:
        res = minimize_scalar(negexp, bounds=(R0 + 1e-12, 1 + r - 1e-12), method='bounded',
                              options={'xatol': 1e-14})
        best = max(-res.fun, np.log(R0))
    else:
        res = minimize_scalar(negexp, bounds=(1e-9, 2 - 1e-12), method='bounded', options={'xatol': 1e-14})
        best = -res.fun
    return float(np.exp(-2 / (a - 1) * best) / (1 + t))


def finite_d_ratio(a, r, d, nR=200001, ntau=400001):
    """exact (up to quadrature) N_a(U(B)+U(rB)) / (N_a(U(B)) + N_a(U(rB))) in dimension d."""
    tau = np.linspace(-1, 1, ntau)
    with np.errstate(divide='ignore'):
        logw = 0.5 * (d - 1) * np.log1p(-tau * tau)
    dt = tau[1] - tau[0]
    # log of int_x^1 w(tau) dtau, cumulative from the right (left Riemann; fine grid)
    rev = np.logaddexp.accumulate(logw[::-1])[::-1] + np.log(dt)
    logtot = rev[0]
    logq = rev - logtot                        # log cap fraction q(x) = P(tau >= x)

    def lq(x):
        return np.interp(x, tau, logq)
    t = r * r
    R = np.linspace(1e-9, 1 + r - 1e-12, nR)
    d1 = (R * R + 1 - t) / (2 * R)
    d2 = R - d1
    # rho = |B cap (x + rB)| / (r^d |B|) = q(d1)/r^d + q(d2/r), and = 1 if R <= 1 - r
    logrho = np.logaddexp(lq(np.clip(d1, -1, 1)) - d * np.log(r), lq(np.clip(d2 / r, -1, 1)))
    logrho = np.minimum(logrho, 0.0)
    logrho[R <= 1 - r] = 0.0
    logint = (d - 1) * np.log(R) + a * logrho
    m = logint.max()
    I = np.trapezoid(np.exp(logint - m), R)
    logJ = np.log(d) + m + np.log(I)            # ln( |B|^(a-1) int (f*g)^a )
    return float(np.exp(-2 / (d * (a - 1)) * logJ) / (1 + t))


def L_n(n):
    return n ** -0.5 * (1 - 1 / n) ** (-(n - 1) / 2)


def L_n_gram(n):
    # max sqrt(det G), G (n-1)x(n-1) PSD, G_ii <= 1, 1'G1 <= 1; optimum G = (1+1/m) I - (1/m) J
    m = n - 1
    G = (1 + 1 / m) * np.eye(m) - (1 / m) * np.ones((m, m))
    assert abs(np.ones(m) @ G @ np.ones(m) - 1) < 1e-12 and np.allclose(np.diag(G), 1)
    return float(np.sqrt(np.linalg.det(G)))


def nfold_limit(a, n):
    Ln = L_n(n)

    def negexp(r0):
        return -(np.log(n * r0) + 0.5 * (n - 1) * a * np.log(1 - r0 * r0) + a * np.log(Ln))
    res = minimize_scalar(negexp, bounds=(1e-9, 1 - 1e-12), method='bounded', options={'xatol': 1e-14})
    return float(np.exp(2 / (a - 1) * res.fun) / n)


def ratio_1d(f, x, a):
    dx = x[1] - x[0]
    f = f / (f.sum() * dx)
    g = fftconvolve(f, f) * dx
    Nf = (np.sum(f ** a) * dx) ** (-2 / (a - 1))
    Ng = (np.sum(np.maximum(g, 0) ** a) * dx) ** (-2 / (a - 1))
    return Ng / (2 * Nf)


if __name__ == '__main__':
    print("A. c_RS(alpha,t) vs d->inf ball limit (direct Laplace maximisation)")
    worst = 0.0
    for a in [1.05, 1.5, 2.0, 3.0, 5.0, 10.0, 25.0]:
        prev = 2.0
        for r in [0.01, 0.1, 0.3, 0.5, 0.7, 0.85, 0.95, 0.99, 1.0]:
            cr, bl = c_RS(a, r * r), ball_limit(a, r)
            worst = max(worst, abs(cr - bl) / cr)
            assert cr <= prev + 1e-12      # decreasing in t
            prev = cr
        assert abs(c_RS(a, 1.0) - c_star_n(a, 2)) < 1e-10
    print(f"   max relative gap over 63 (alpha, r) pairs: {worst:.2e}")
    for a, r in [(2.0, 1.0), (2.0, 0.5), (3.0, 0.7)]:
        print(f"   alpha={a}, r={r}: c_RS={c_RS(a, r*r):.6f}, ball limit={ball_limit(a, r):.6f}")

    print("B. exact finite-d ratio for Unif(B)+Unif(rB)  (target = c_RS(alpha, r^2))")
    for a, r in [(2.0, 1.0), (2.0, 0.5), (3.0, 0.7)]:
        vals = [finite_d_ratio(a, r, d) for d in [10, 30, 100, 300, 1000, 3000]]
        print(f"   alpha={a}, r={r}: " + ", ".join(f"d={d}:{v:.5f}" for d, v in zip([10, 30, 100, 300, 1000, 3000], vals))
              + f"  -> c_RS={c_RS(a, r*r):.5f}")

    print("C. n-fold balls")
    for n in [3, 4, 5, 10]:
        print(f"   n={n}: L_n closed form={L_n(n):.10f}, Gram-LD={L_n_gram(n):.10f}")
    worst = 0.0
    for n in [2, 3, 4, 5, 10, 20]:
        for a in [1.1, 1.5, 2.0, 3.0, 5.0, 10.0]:
            worst = max(worst, abs(nfold_limit(a, n) - c_star_n(a, n)) / c_star_n(a, n))
    print(f"   max relative gap |factorised-bound limit - c_*(alpha,n)| over 36 pairs: {worst:.2e}")

    print("D. 1D, i.i.d. summands")
    x = np.linspace(-1, 1, 40001)
    for a, quoted in [(1.5, 0.98421), (2.0, 0.95666), (3.0, 0.90309), (5.0, 0.82446)]:
        fb = np.maximum(1 - x * x, 0) ** (1 / (a - 1))
        print(f"   alpha={a}: generalized-Gaussian ratio = {ratio_1d(fb, x, a):.6f} (gemini quotes {quoted})")
    f1 = 1 - x ** 2
    f2 = 1 - 6 * x ** 2 / 5 + x ** 4 / 5
    f3 = 1 - (62325 * x**2 - 12810 * x**4 + 1050 * x**6 - 45 * x**8 + x**10) / 50521
    for name, f in [("f1 = parabola", f1), ("JLPP f2", f2), ("JLPP f3", f3)]:
        print(f"   alpha=2, {name}: ratio = {ratio_1d(f, x, 2.0):.6f}")
    print("   (gemini's 1D optimum quoted at alpha=2: 0.95418)")
