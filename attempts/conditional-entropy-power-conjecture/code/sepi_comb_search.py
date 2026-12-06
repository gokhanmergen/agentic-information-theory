"""Counterexample search for the unconstrained strong EPI (d = 1):
   N(X+W) N(Y+W) >= N(X+Y+W) N(W) + N(X) N(Y),
with W FROZEN far from Gaussian: a comb of K equal teeth at spacing 1, tooth width sigma (the follow-up suggested in
2026-11-28-claude-opus-5-5-courtade-remark-numerics.md).  X, Y: free 3-component Gaussian mixtures (weights, means,
log-widths), optimized by Powell from random starts, objective gap = LHS/RHS - 1.
Parameters are box-bounded: means in [-5,5], widths in [0.02, 3], so every law stays far inside the periodic grid.
(An unbounded first run let widths reach 403 >> grid, giving wraparound artifacts with spurious negative gaps;
 see sepi_comb_search_unbounded_ARTIFACT.log and sepi_comb_refine.py.)  Grid FFT convolution (2^15 points
on [-L, L)); entropies by Riemann sums.  Not a certified computation."""
import sys, numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
Lh, M = 40.0, 2**15
x = np.linspace(-Lh, Lh, M, endpoint=False); dx = x[1] - x[0]
def mix(w, mu, s):
    w = np.exp(w - w.max()); w /= w.sum()
    f = sum(wi*np.exp(-(x-m)**2/(2*si**2))/np.sqrt(2*np.pi*si**2) for wi, m, si in zip(w, mu, s))
    return f/(f.sum()*dx)
def conv(f, g):
    h = np.fft.irfft(np.fft.rfft(np.fft.ifftshift(f))*np.fft.rfft(np.fft.ifftshift(g)), n=M)*dx
    h = np.fft.fftshift(h); h[h < 0] = 0; return h/(h.sum()*dx)
def N(f):
    m = f > 1e-300; h = -np.sum(f[m]*np.log(f[m]))*dx
    return np.exp(2*h)/(2*np.pi*np.e)
def gap(fx, fy, fw):
    xw, yw = conv(fx, fw), conv(fy, fw); xyw = conv(xw, fy)
    return N(xw)*N(yw)/(N(xyw)*N(fw) + N(fx)*N(fy)) - 1
def unpack(z):
    z = z.copy(); z[3:6] = np.clip(z[3:6], -5, 5); z[12:15] = np.clip(z[12:15], -5, 5)
    z[6:9] = np.clip(z[6:9], np.log(0.02), np.log(3)); z[15:18] = np.clip(z[15:18], np.log(0.02), np.log(3))
    return mix(z[0:3], z[3:6], np.exp(z[6:9])), mix(z[9:12], z[12:15], np.exp(z[15:18]))
best = (np.inf, None)
for K in [2, 3, 5]:
    for sigma in [0.02, 0.05, 0.15]:
        fw = mix(np.zeros(K), np.arange(K) - (K-1)/2, [sigma]*K)
        for _ in range(4):
            z0 = np.r_[rng.normal(size=3), rng.uniform(-1.5, 1.5, 3), np.log(rng.uniform(0.03, 1, 3)),
                       rng.normal(size=3), rng.uniform(-1.5, 1.5, 3), np.log(rng.uniform(0.03, 1, 3))]
            f = lambda z: gap(*unpack(np.clip(z, -6, 6)), fw)
            # report the argmin widths so degenerate solutions are visible
            r = minimize(f, z0, method='Powell', options={'maxfev': 1500, 'xtol': 1e-4, 'ftol': 1e-7})
            zz = r.x; print(f"K={K} sigma={sigma}: min gap {r.fun:+.5e}; X widths {np.round(np.exp(np.clip(zz[6:9], np.log(0.02), np.log(3))),3)}, Y widths {np.round(np.exp(np.clip(zz[15:18], np.log(0.02), np.log(3))),3)}", flush=True)
            if r.fun < best[0]: best = (r.fun, (K, sigma, r.x))
print(f"overall min relative gap {best[0]:+.5e} at K={best[1][0]}, sigma={best[1][1]}")
