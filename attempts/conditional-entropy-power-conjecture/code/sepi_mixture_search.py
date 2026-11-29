import numpy as np, sys
from scipy.optimize import minimize
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
k = int(sys.argv[2]) if len(sys.argv) > 2 else 2
ntrial = int(sys.argv[3]) if len(sys.argv) > 3 else 20
rng = np.random.default_rng(seed)
L = 60.0; n = 2**14
x = np.linspace(-L, L, n, endpoint=False); dx = x[1] - x[0]

def mix(p, k):
    w = np.exp(p[:k] - p[:k].max()); w /= w.sum(); m = p[k:2*k]; s = np.exp(p[2*k:3*k])
    f = np.zeros(n)
    for wi, mi, si in zip(w, m, s):
        f += wi * np.exp(-0.5 * ((x - mi) / si)**2) / (si * np.sqrt(2 * np.pi))
    f /= f.sum() * dx
    return f

def conv(f, g):
    h = np.real(np.fft.ifft(np.fft.fft(np.fft.ifftshift(f)) * np.fft.fft(np.fft.ifftshift(g)))) * dx
    h = np.fft.fftshift(h); h = np.maximum(h, 0); h /= h.sum() * dx
    return h

def N(f):
    g = f[f > 1e-300]; h = -np.sum(g * np.log(g)) * dx
    return np.exp(2 * h) / (2 * np.pi * np.e)

def gap(p, k):
    q = 3 * k
    fX = mix(p[:q], k); fY = mix(p[q:2*q], k); fW = mix(p[2*q:], k)
    fXW = conv(fX, fW); fYW = conv(fY, fW); fXYW = conv(fXW, fY)
    l = N(fXW) * N(fYW); r = N(fXYW) * N(fW) + N(fX) * N(fY)
    return l / r - 1

def obj(p):
    P = p.reshape(3, 3 * k)
    if np.any(P[:, 2*k:] < -2.5) or np.any(P[:, 2*k:] > 1.5) or np.any(np.abs(P[:, k:2*k]) > 8):
        return 1.0
    return gap(p, k)

if __name__ == "__main__":
    best = 1e9; bp = None
    for trial in range(ntrial):
        p0 = np.concatenate([np.concatenate([rng.normal(0, 1, k), rng.uniform(-4, 4, k), rng.uniform(-1.5, 0.7, k)]) for _ in range(3)])
        r = minimize(obj, p0, method='Nelder-Mead', options={'maxiter': 1500, 'xatol': 1e-6, 'fatol': 1e-10})
        if r.fun < best:
            best = r.fun; bp = r.x
        print(trial, r.fun, flush=True)
    print("best", best)
    print("params", list(np.round(bp, 4)))
