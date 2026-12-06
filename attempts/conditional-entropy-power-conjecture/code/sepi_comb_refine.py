"""Diagnose the negative gaps reported by sepi_comb_search.py: rerun the optimizer for one (K, sigma) case, print the
optimizer's parameters, and re-evaluate the gap on finer / wider grids.  A genuine violation must persist under
refinement; a discretization artifact will not."""
import sys, numpy as np
from scipy.optimize import minimize
K, sigma, seed = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
def make(Lh, M):
    x = np.linspace(-Lh, Lh, M, endpoint=False); dx = x[1]-x[0]
    def mix(w, mu, s):
        w = np.exp(w - w.max()); w /= w.sum()
        f = sum(wi*np.exp(-(x-m)**2/(2*si**2))/np.sqrt(2*np.pi*si**2) for wi, m, si in zip(w, mu, s))
        return f/(f.sum()*dx)
    def conv(f, g):
        h = np.fft.irfft(np.fft.rfft(np.fft.ifftshift(f))*np.fft.rfft(np.fft.ifftshift(g)), n=M)*dx
        h = np.fft.fftshift(h); h[h < 0] = 0; return h/(h.sum()*dx)
    def N(f):
        m = f > 1e-300; return np.exp(2*(-np.sum(f[m]*np.log(f[m]))*dx))/(2*np.pi*np.e)
    def gap(z):
        z = np.clip(z, -6, 6)
        fx = mix(z[0:3], z[3:6], np.exp(z[6:9])); fy = mix(z[9:12], z[12:15], np.exp(z[15:18]))
        fw = mix(np.zeros(K), np.arange(K)-(K-1)/2, [sigma]*K)
        xw, yw = conv(fx, fw), conv(fy, fw); xyw = conv(xw, fy)
        return N(xw)*N(yw)/(N(xyw)*N(fw) + N(fx)*N(fy)) - 1
    return gap, dx
rng = np.random.default_rng(seed)
gap0, dx0 = make(40.0, 2**15)
z0 = np.r_[rng.normal(size=3), rng.uniform(-1.5, 1.5, 3), np.log(rng.uniform(0.03, 1, 3)),
           rng.normal(size=3), rng.uniform(-1.5, 1.5, 3), np.log(rng.uniform(0.03, 1, 3))]
r = minimize(gap0, z0, method='Powell', options={'maxfev': 1500, 'xtol': 1e-4, 'ftol': 1e-7})
z = np.clip(r.x, -6, 6)
print(f"K={K} sigma={sigma} seed={seed}: optimizer gap {r.fun:+.4e} (dx={dx0:.4g})")
print("  X widths", np.round(np.exp(z[6:9]), 5), " Y widths", np.round(np.exp(z[15:18]), 5))
for Lh, M in [(40.0, 2**15), (40.0, 2**17), (40.0, 2**19), (160.0, 2**19)]:
    g, dx = make(Lh, M)
    print(f"  grid L={Lh}, M=2^{int(np.log2(M))} (dx={dx:.3g}): gap {g(r.x):+.4e}")
