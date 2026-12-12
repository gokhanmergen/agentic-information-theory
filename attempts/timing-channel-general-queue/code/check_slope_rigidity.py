"""Numerical illustration of the heavy-traffic feedback slope bound (2026-12-11).

For a service density f on (0, inf) with mean 1/mu, compares
  kappa(f)  = sup_{w>0} D(f(.-w) || f) / w          (grid search, w in [0.01, 40])
  B1(f)     = mu * (1 + D(f || Exp(mu)))           (Lean-verified lower bound)
  B2(f)     = mu * (1 + D(f || Exp(mu)) + E_S D(Exp(mu) || R_S))
where R_t is the residual-life law of S at age t (identity in the attempt file).
Pure floating-point quadrature: illustrates, does not prove, anything.
Run: python3 check_slope_rigidity.py   (needs numpy, scipy)
"""
import numpy as np
from scipy import integrate, special, stats

T = np.linspace(1e-6, 80.0, 400001)


def trap(y):
    return np.trapezoid(y, T)


def report(name, pdf, sf):
    f = pdf(T)
    mean = trap(T * f)
    mu = 1.0 / mean
    q = mu * np.exp(-mu * T)
    pos = f > 1e-300
    D = trap(np.where(pos, f * np.log(np.where(pos, f, 1) / q), 0.0))
    # shift divergences
    best = 0.0
    for w in np.concatenate([np.linspace(0.01, 1, 60), np.linspace(1, 40, 200)]):
        fw = pdf(T + w)
        ok = pos & (fw > 1e-300)
        Dw = trap(np.where(ok, f * np.log(np.where(ok, f, 1) / np.where(ok, fw, 1)), 0.0))
        best = max(best, Dw / w)
    # residual term E_S D(Exp(mu) || R_S); R_t density f(t+u)/S(t)
    U = np.linspace(1e-6, 60.0, 6001)
    ts = np.linspace(1e-4, 30.0, 600)
    vals = []
    for t in ts:
        r = pdf(t + U) / sf(t)
        e = mu * np.exp(-mu * U)
        okr = r > 1e-300
        vals.append(np.trapezoid(np.where(okr, e * np.log(e / np.where(okr, r, 1)), 0.0), U))
    R = np.trapezoid(pdf(ts) * np.array(vals), ts)
    print(f"{name:28s} mu={mu:.4f} kappa~{best:.4f}  B1={mu*(1+D):.4f}  B2={mu*(1+D+R):.4f}")


report("Exp(1)", lambda t: np.exp(-t), lambda t: np.exp(-t))
report("Gamma(2,2)", lambda t: 4 * t * np.exp(-2 * t), lambda t: (1 + 2 * t) * np.exp(-2 * t))
report("Gamma(3,3)", lambda t: stats.gamma.pdf(t, 3, scale=1 / 3), lambda t: stats.gamma.sf(t, 3, scale=1 / 3))
report("HyperExp .5Exp(.75)+.5Exp(1.5)",
       lambda t: 0.5 * 0.75 * np.exp(-0.75 * t) + 0.5 * 1.5 * np.exp(-1.5 * t),
       lambda t: 0.5 * np.exp(-0.75 * t) + 0.5 * np.exp(-1.5 * t))
s = 0.5
report("LogNormal(sigma=.5,mean 1)", lambda t: stats.lognorm.pdf(t, s, scale=np.exp(-s * s / 2)),
       lambda t: stats.lognorm.sf(t, s, scale=np.exp(-s * s / 2)))
