import numpy as np, itertools
L = 80.0; n = 2**15
x = np.linspace(-L, L, n, endpoint=False); dx = x[1] - x[0]

def gauss(m, s):
    return np.exp(-0.5 * ((x - m) / s)**2) / (s * np.sqrt(2 * np.pi))

def norm(f):
    f = np.maximum(f, 0); return f / (f.sum() * dx)

def conv(f, g):
    h = np.real(np.fft.ifft(np.fft.fft(np.fft.ifftshift(f)) * np.fft.fft(np.fft.ifftshift(g)))) * dx
    return norm(np.fft.fftshift(h))

def N(f):
    g = f[f > 1e-300]; h = -np.sum(g * np.log(g)) * dx
    return np.exp(2 * h) / (2 * np.pi * np.e)

def gap(fX, fY, fW):
    fXW = conv(fX, fW); fYW = conv(fY, fW); fXYW = conv(fXW, fY)
    l = N(fXW) * N(fYW); r = N(fXYW) * N(fW) + N(fX) * N(fY)
    return l / r - 1

def bimodal(m, s, w=0.5):
    return norm(w * gauss(-m, s) + (1 - w) * gauss(m, s))

def unif(a):
    f = ((x >= -a/2) & (x <= a/2)).astype(float); return norm(f)

shapes = {}
for m in [1, 2, 4, 8]:
    for s in [0.1, 0.3, 1.0]:
        for w in [0.5, 0.2]:
            shapes[f"bi(m={m},s={s},w={w})"] = bimodal(m, s, w)
for a in [1, 4]:
    shapes[f"unif({a})"] = unif(a)
worst = []
for name, fW in shapes.items():
    for (kx, ky) in [("g", "g"), ("g", "bi"), ("bi", "bi"), ("u", "u"), ("g", "u")]:
        for a in [0.05, 0.3, 1, 3, 10]:
            for b in [0.05, 0.3, 1, 3, 10]:
                def mk(kind, v):
                    if kind == "g": return norm(gauss(0, np.sqrt(v)))
                    if kind == "bi": return bimodal(2*np.sqrt(v), 0.3*np.sqrt(v))
                    if kind == "u": return unif(np.sqrt(12*v))
                g = gap(mk(kx, a), mk(ky, b), fW)
                worst.append((g, name, kx, ky, a, b))
worst.sort()
for w in worst[:15]:
    print(w)
print("count", len(worst), "min gap", worst[0][0])
