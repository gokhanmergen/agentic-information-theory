"""Floating-point illustration for Table II of the heavy-traffic feedback slope note.

For a service density f on (0, inf), prints
  f(0+)          value of the density at the origin,
  mu(1+D)        lower bound of Theorem 2, D = D(f || Exp(mu)),
  E_q D_W        averaged shift divergence of Theorem 1 (W ~ Exp(mu)),
  kappa (grid)   max of D_w / w over a finite grid of shifts w,
  kappa (exact)  closed form where available.
Here D_w = int_0^inf f(t) log(f(t)/f(t+w)) dt.

Quadrature: trapezoidal rule on [1e-6, 80] with 400001 points. Shifts: 60
points in [0.01, 1] and 400 points in [1, 60]. The average over W ~ Exp(mu)
interpolates D_w linearly on that grid (D_0 = 0) and truncates at w = 60.
All numbers are floating point. They illustrate the bounds and prove nothing;
in particular the grid maximum is only an estimate of the supremum kappa.

Requires numpy (>= 2.0, for numpy.trapezoid) and scipy.
Run: python3 slope_examples.py
"""
import numpy as np
from scipy import stats

T = np.linspace(1e-6, 80.0, 400001)
WGRID = np.concatenate([np.linspace(0.01, 1, 60), np.linspace(1, 60, 400)])


def trap(y, x=T):
    return np.trapezoid(y, x)


def kl_terms(a, b):
    ok = (a > 1e-300) & (b > 1e-300)
    return np.where(ok, a * np.log(np.where(ok, a, 1) / np.where(ok, b, 1)), 0.0)


def report(name, pdf, exact=None):
    f = pdf(T)
    mass = trap(f)
    mean = trap(T * f)
    mu = 1.0 / mean
    q = mu * np.exp(-mu * T)
    D = trap(kl_terms(f, q))
    Dw = np.array([trap(kl_terms(f, pdf(T + w))) for w in WGRID])
    kappa = np.max(Dw / WGRID)
    wq = np.linspace(0.0, 60.0, 6001)
    Dwq = np.interp(wq, np.concatenate([[0.0], WGRID]), np.concatenate([[0.0], Dw]))
    avg = np.trapezoid(mu * np.exp(-mu * wq) * Dwq, wq)
    ex = "-" if exact is None else f"{exact:.4f}"
    f0 = pdf(np.array([1e-9]))[0]
    print(f"{name:30s} mass={mass:.5f} mean={mean:.5f} f(0+)={f0:.4f} "
          f"mu(1+D)={mu * (1 + D):.4f} E_qD_W={avg:.4f} "
          f"kappa_grid={kappa:.4f} kappa_exact={ex}")


if __name__ == "__main__":
    report("Exp(1)", lambda t: np.exp(-t), 1.0)
    report("Gamma(2,2)", lambda t: 4 * t * np.exp(-2 * t), 2.0)
    report("0.5Exp(0.75)+0.5Exp(1.5)",
           lambda t: 0.5 * 0.75 * np.exp(-0.75 * t) + 0.5 * 1.5 * np.exp(-1.5 * t))
    report("0.8Exp(1)+0.2Gamma(10,10)",
           lambda t: 0.8 * np.exp(-t) + 0.2 * stats.gamma.pdf(t, 10, scale=0.1))
    s = 0.5
    report("LogNormal(0.5), mean 1",
           lambda t: stats.lognorm.pdf(t, s, scale=np.exp(-s * s / 2)))
