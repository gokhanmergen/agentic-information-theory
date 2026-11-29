#!/usr/bin/env python3
"""Independent float64 check (claude-opus-5-5, 2026-11-28) of the log-periodic Cantor MMSE
function Phi_M(g) = lim_k (M^{2k} g) mmse(C_M, M^{2k} g), written without reusing gemini code.

X_{m,r} = sum_{j<m} (M-1) M^j A_j + sum_{l<=r} (M-1) M^{-l} B_l + M^{-r}/2 (2^{m+r} equiprobable
atoms); genie bounds give Phi_M^{(m,r)}(g) = g mmse(X_{m,r}, g) <= Phi_M(g), nondecreasing in m, r.
mmse is the integral of p_Y(y) Var(X | Y=y) over the WHOLE real line (no symmetry trick),
computed by the plain trapezoid rule with log-sum-exp weights and centered posterior variance.

Output (2026-11-28, numpy 2.5.1):
  M= 3 (m=3,r=10): Dlo=0.621113678658 (g=3.485121888) Dhi=0.640873165926 (g=1.141236510)
         mid-dR=+6.366872e-05 logavg-dR=-4.7e-11 slope-sign-changes=2
  M= 4 (m=3,r=8): Dlo=0.464085293968 Dhi=0.538188752202 mid-dR=+1.137023e-03
  M= 5 (m=2,r=7): Dlo=0.347010585424 Dhi=0.514173474371 mid-dR=-8.452818e-05
  M= 6 (m=2,r=6): Dlo=0.268179527318 Dhi=0.502801904650 mid-dR=-1.362091e-03
  M= 8 (m=2,r=6): Dlo=0.173910881962 Dhi=0.492226419383 mid-dR=-2.646827e-04
  M= 9 (m=2,r=6): Dlo=0.144605525062 Dhi=0.489481492218 mid-dR=+1.578632e-03
  M=10 (m=2,r=5): Dlo=0.122251232925 Dhi=0.487544283273 mid-dR=+3.867762e-03
  (the extremal g are flat to ~1e-7, so their last digits vary with the search grid).
  Convergence at g=1.1412365282: Phi^(3,10) = 0.6408731659256 for h=0.02 and h=0.01,
  Phi^(4,9) = 0.6408731658080.
Run time: well under a minute, single core.  Numerical evidence only (not certified).
"""
import math
import numpy as np
from scipy.optimize import minimize_scalar


def atoms(M, m, r):
    x = np.array([0.0])
    for j in range(m):
        x = np.concatenate([x, x + (M - 1.0) * M ** j])
    for l in range(1, r + 1):
        x = np.concatenate([x, x + (M - 1.0) * float(M) ** (-l)])
    return np.sort(x + 0.5 * float(M) ** (-r))


def phi(g, x, h=0.02, pad=11.0):
    """g * mmse(X, g) for X uniform on the atoms x, via trapezoid in y."""
    xc = x - x.mean()
    s = math.sqrt(g)
    sx = s * xc
    ys = np.arange(sx.min() - pad, sx.max() + pad + h, h)
    tot = 0.0
    for i0 in range(0, len(ys), 256):
        y = ys[i0:i0 + 256]
        idx = np.clip(np.searchsorted(sx, y), 1, len(sx) - 1)
        dnear = np.minimum(np.abs(sx[idx] - y), np.abs(y - sx[idx - 1])).max()
        lo = np.searchsorted(sx, y.min() - dnear - 2 * pad)
        hi = np.searchsorted(sx, y.max() + dnear + 2 * pad)
        xs = xc[lo:hi]
        e = -0.5 * (y[:, None] - s * xs[None, :]) ** 2
        mx = e.max(axis=1, keepdims=True)
        w = np.exp(e - mx)
        W = w.sum(axis=1)
        mu = (w @ xs) / W
        var = (w * (xs[None, :] - mu[:, None]) ** 2).sum(axis=1) / W
        p = W * np.exp(mx[:, 0]) / (len(x) * math.sqrt(2 * math.pi))
        tot += float(np.sum(p * var))
    return g * h * tot


def extrema(M, m, r, npts=145):
    x = atoms(M, m, r)
    T = math.log(M * M)
    us = np.linspace(0, T, npts)
    vals = np.array([phi(math.exp(u), x) for u in us])
    i1, i2 = int(np.argmax(vals)), int(np.argmin(vals))
    d = T / (npts - 1)
    rmx = minimize_scalar(lambda u: -phi(math.exp(u), x), bounds=(us[i1] - d, us[i1] + d),
                          method='bounded', options={'xatol': 1e-9})
    rmn = minimize_scalar(lambda u: phi(math.exp(u), x), bounds=(us[i2] - d, us[i2] + d),
                          method='bounded', options={'xatol': 1e-9})
    nloc = int(np.sum(np.sign(np.diff(vals)[1:]) != np.sign(np.diff(vals)[:-1])))
    return -rmx.fun, math.exp(rmx.x), rmn.fun, math.exp(rmn.x), float(np.mean(vals[:-1])), nloc


if __name__ == "__main__":
    for M, m, r in ((3, 3, 10), (4, 3, 8), (5, 2, 7), (6, 2, 6), (8, 2, 6), (9, 2, 6), (10, 2, 5)):
        Dh, gh, Dl, gl, la, nloc = extrema(M, m, r)
        dR = math.log(2) / math.log(M)
        print(f"M={M:2d} (m={m},r={r}): Dlo={Dl:.12f} (g={gl:.9f}) Dhi={Dh:.12f} (g={gh:.9f}) "
              f"mid-dR={(Dh + Dl) / 2 - dR:+.6e} logavg-dR={la - dR:+.1e} slope-sign-changes={nloc}",
              flush=True)
