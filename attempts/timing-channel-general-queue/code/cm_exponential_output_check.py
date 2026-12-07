"""Numerical sanity check for the completely monotone (mixture-of-exponentials)
exponential-output regime (attempt 2026-12-06-claude-opus-5-5-cm-mixtures).

For a mixing law pi on [a1, infinity) and 0 < lam <= a1, the claim is that the
unique wait W* with W* + S ~ Exp(lam) is a probability measure with
  atom lam/f(0) at zero and a completely monotone density g, and
  e^{lam u} g(u) -> lam / fhat(-lam)   (u -> infinity).
We solve the second-kind Volterra equation
  f(0) g(y) + a0 f'(y) + int_0^y f'(y-u) g(u) du = -lam^2 e^{-lam y}
by the trapezoid rule and report min g, total mass, mean, the tail ratio, and
(for the hyperexponential) the closed-form partial-fraction weights.
This checks the formulas; it proves nothing.
Parameters: grid step 5e-4 on [0, 12]; pi = Uniform[1,3] (200-node
Gauss-Legendre in alpha) and pi = {1:0.3, 2:0.3, 5:0.4}; lam in {0.5, 1.0}.
"""
import numpy as np

def make(alphas, weights):
    alphas = np.asarray(alphas, float); weights = np.asarray(weights, float)
    f = lambda t: np.sum(weights * alphas * np.exp(-np.outer(t, alphas)), axis=1)
    fp = lambda t: -np.sum(weights * alphas**2 * np.exp(-np.outer(t, alphas)), axis=1)
    fhat = lambda s: np.sum(weights * alphas / (alphas + s))
    mean = np.sum(weights / alphas)
    return f, fp, fhat, mean

def solve(alphas, weights, lam, a1, h=5e-4, T=12.0):
    f, fp, fhat, meanS = make(alphas, weights)
    y = np.arange(0.0, T + h / 2, h)
    F0 = f(np.array([0.0]))[0]
    a0 = lam / F0
    fpy = fp(y)
    rhs = -lam**2 * np.exp(-lam * y) - a0 * fpy
    g = np.zeros_like(y)
    g[0] = rhs[0] / F0
    for k in range(1, len(y)):
        # trapezoid: int_0^{y_k} f'(y_k-u) g(u) du
        conv = h * (0.5 * fpy[k] * g[0] + np.dot(fpy[k-1:0:-1], g[1:k]))
        g[k] = (rhs[k] - conv) / (F0 + 0.5 * h * fpy[0])
    mass = a0 + np.trapezoid(g, y)
    mean = np.trapezoid(y * g, y)
    tail = np.exp(lam * y) * g
    return dict(a0=a0, min_g=g.min(), mass=mass, mean=mean, m=1 / lam - meanS,
                tail_at_6=tail[int(6 / h)], tail_at_12=tail[-1],
                tail_limit=lam / fhat(-lam) if lam < a1 else float('nan'))

if __name__ == "__main__":
    xg, wg = np.polynomial.legendre.leggauss(200)
    cont_alpha = 2.0 + xg  # Uniform[1,3]
    cont_w = wg / 2.0
    for name, (al, w, a1) in {"Uniform[1,3] mixture": (cont_alpha, cont_w, 1.0),
                          "hyperexp {1,2,5}": ([1.0, 2.0, 5.0], [0.3, 0.3, 0.4], 1.0)}.items():
        for lam in (0.5, 1.0):
            r = solve(al, w, lam, a1)
            print(name, "lam=", lam, {k: '%.4e' % v for k, v in r.items()})
