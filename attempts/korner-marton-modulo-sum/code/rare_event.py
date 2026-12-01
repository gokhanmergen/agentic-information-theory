"""'Rare-event revelation' perturbation of Korner-Marton.
Scheme (m-letter AH, V constant): U = X^m if X^m = a^m (all-a block), else U = *.
Per-letter sum-rate  S_m = 2H(Z) + (1/m) [ H(U) - 2 I(Z^m; U) ]
                         = 2H(Z) + (1/m) [ 2 sum_k C(m,k) P_Z(k) h(q_k) - h(p) ],
p = P_X(a)^m, q_k = P(X^m=a^m | Z^m has k ones)  (depends only on weight k).
Heuristic threshold (large m): S_m < 2H(Z) eventually iff
   gamma_X(a) := 2 D(P_{Z|X=a} || P_Z) - log2(1/P_X(a)) > 0.
Same on the Y side with roles swapped."""
import numpy as np
from math import lgamma, log2, log

def h(q):
    return 0.0 if q <= 0 or q >= 1 else -q * log2(q) - (1 - q) * log2(1 - q)

def D(p, q):
    s = 0.0
    for a, b in ((p, q), (1 - p, 1 - q)):
        if a > 0:
            s += a * log2(a / b)
    return s

def side(T):
    """Return list of (a, P_X(a), P(Z=0|X=a), P(Z=0)) for the X side."""
    T = np.asarray(T, float)
    z0 = T[0, 0] + T[1, 1]
    out = []
    for a in (0, 1):
        px = T[a].sum()
        if px == 0: continue
        w0 = T[a, a] / px  # Z=0 iff Y=a
        out.append((a, px, w0, z0))
    return out

def gamma(T):
    g = []
    for TT in (np.asarray(T, float), np.asarray(T, float).T):
        for a, px, w0, z0 in side(TT):
            g.append(2 * D(w0, z0) - log2(1 / px))
    return max(g)

def gain(T, m, a=0, transpose=False):
    """(1/m)[2 I(Z^m;U) - H(U)]: positive means the scheme beats KM (2H(Z))."""
    T = np.asarray(T, float)
    if transpose: T = T.T
    px = T[a].sum(); w0 = T[a, a] / px; z0 = T[0, 0] + T[1, 1]
    p = px ** m
    HUZ = 0.0
    for k in range(m + 1):
        lc = (lgamma(m + 1) - lgamma(k + 1) - lgamma(m - k + 1)) / log(2)
        lPz = (m - k) * log2(z0) + k * log2(1 - z0) if (0 < z0 < 1) else None
        if lPz is None: raise ValueError("degenerate Z")
        if (w0 == 1 and k > 0) or (w0 == 0 and k < m):
            continue  # q_k = 0
        lPe = m * log2(px) + ((m - k) * log2(w0) if m - k > 0 else 0) + (k * log2(1 - w0) if k > 0 else 0)
        q = 2.0 ** (lPe - lPz)
        HUZ += 2.0 ** (lc + lPz) * h(q)
    I = h(p) - HUZ
    return (2 * I - h(p)) / m

if __name__ == "__main__":
    from km_bounds import basic
    rng = np.random.default_rng(3)
    n = cnt = cnt2 = 0
    best = []
    for _ in range(200000):
        T = rng.dirichlet(np.ones(4)).reshape(2, 2)
        t00, t01, t10, t11 = T.ravel()
        reg6 = (t00 - t10) * (t01 - t11) < 0 and (t00 - t01) * (t10 - t11) < 0
        b = basic(T)
        if not reg6 or b["KM"] >= b["SW"]:
            continue
        n += 1
        g = gamma(T)
        if g > 0:
            cnt += 1
            best.append((g, T.ravel(), b["SW"], b["KM"]))
    print("region(6) & KM<SW samples:", n, " with gamma>0:", cnt)
    best.sort(key=lambda r: -r[0])
    for r in best[:8]:
        print("gamma %.4f" % r[0], np.round(r[1], 4), "SW %.4f KM %.4f" % (r[2], r[3]))


def scan_all(N=300000, seed=5):
    """Second check (Claim 5): among all sampled sources with gamma > 0, report max (SW - KM)."""
    from km_bounds import basic
    rng = np.random.default_rng(seed); tot = 0; mx = -9
    for _ in range(N):
        T = rng.dirichlet(np.ones(4) * rng.choice([0.2, 1, 3])).reshape(2, 2)
        if T.min() < 1e-12: continue
        if gamma(T) > 0:
            b = basic(T); tot += 1; mx = max(mx, b["SW"] - b["KM"])
    print("gamma>0 count", tot, " max (SW-KM) among them", mx)

# run with:  python -c "import rare_event; rare_event.scan_all()"
