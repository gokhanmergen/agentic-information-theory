#!/usr/bin/env python3
"""Checks for attempts/ceo-problem-general/2026-12-08-claude-opus-5-5-weighted-faces.md.

1. Coefficient lemma: theta*(1-r2^{2m}) >= (1-r1^{2m})*(r2/r1)^{2m} for all m>=1 when
   theta=(mu-r2^2)/(1-r2^2) and mu >= (r2/r1)^2 (exact Fractions on a rational grid).
2. End-to-end chain of Claim 1 on random deterministic block codes (n=2,3), at mu=(r2/r1)^2:
   H(M1)+mu*H(M2) >= I(X;M1M2)+I(Y1;M1|X)+theta*I(Y2;M2|X) >= n*R_one(p1, dbar).
3. Thresholds table: (r2/r1)^2, the Claim-3 threshold nu(D), the time-sharing-hull threshold
   mu_TS(D), and the 2026-11-26 decoupling threshold mu_OB(D).
4. Berger-Tung vs single-sensor time sharing, Lagrangian dual, |U1|=|U2|=3 (heuristic).
Run: python3 verify_weighted_faces_ceo.py   (about 2-4 minutes; exits 0 on success)
"""
import itertools, math, sys
from fractions import Fraction as F
import numpy as np
from scipy.optimize import minimize, minimize_scalar

def hb(x):
    return 0.0 if x <= 0 or x >= 1 else -x*math.log2(x)-(1-x)*math.log2(1-x)
def Rone(p, D):
    return 1-hb((D-p)/(1-2*p)) if D >= p else math.inf
def H(a):
    a = np.asarray(a, float).ravel(); a = a[a > 1e-300]; return float(-(a*np.log2(a)).sum())

ok = True
# ---------- 1. coefficient lemma -------------------------------------------------
cnt = 0
for a in range(1, 20):
    for b in range(1, a):
        r1, r2 = F(a, 20), F(b, 20)
        mu = (r2/r1)**2
        theta = (mu-r2**2)/(1-r2**2)
        for m in range(1, 41):
            if theta*(1-r2**(2*m)) < (1-r1**(2*m))*(r2/r1)**(2*m):
                ok = False; print("coef lemma FAIL", r1, r2, m)
            cnt += 1
print(f"[1] coefficient lemma checked exactly on {cnt} (r1,r2,m) triples: {'ok' if ok else 'FAIL'}")

# ---------- 2. end-to-end chain on random codes ----------------------------------
rng = np.random.default_rng(7)
def check_code(n, p1, p2, e1, e2):
    r1, r2 = 1-2*p1, 1-2*p2
    mu = (r2/r1)**2; theta = (mu-r2**2)/(1-r2**2)
    K1, K2 = max(e1)+1, max(e2)+1
    seqs = list(itertools.product([0, 1], repeat=n))
    def w(x, y, p):
        d = sum(a != b for a, b in zip(x, y)); return p**d*(1-p)**(n-d)
    W1 = np.array([[w(x, y, p1) for y in seqs] for x in seqs])
    W2 = np.array([[w(x, y, p2) for y in seqs] for x in seqs])
    A = np.zeros((len(seqs), K1)); B = np.zeros((len(seqs), K2))
    for i in range(len(seqs)):
        A[i, e1[i]] = 1; B[i, e2[i]] = 1
    PxM1 = (W1 @ A)/2**n; PxM2 = (W2 @ B)/2**n          # P(x, m_j)
    PxM1M2 = PxM1[:, :, None]*PxM2[:, None, :]*2**n      # M1 indep M2 given X
    HM1, HM2 = H(PxM1.sum(0)), H(PxM2.sum(0))
    IXM = n + H(PxM1M2.sum(0)) - H(PxM1M2)
    IXM2 = n + HM2 - H(PxM2)
    IY1 = HM1 - (n + HM1 - H(PxM1))                      # I(Y1;M1|X)=H(M1)-I(X;M1)
    IY2 = HM2 - IXM2
    # MAP distortion per coordinate
    dsum = 0.0
    for i in range(n):
        P = np.zeros((2, K1, K2))
        for xi, x in enumerate(seqs):
            P[x[i]] += PxM1M2[xi]
        dsum += 1-np.maximum(P[0], P[1]).sum()
    dbar = dsum/n
    lhs = HM1 + mu*HM2
    mid = IXM + IY1 + theta*IY2
    rhs = n*Rone(p1, min(max(dbar, p1), 0.5))
    return lhs, mid, rhs, dbar
fails = 0; tot = 0; minslack = 1e9
for trial in range(300):
    n = int(rng.choice([2, 3]))
    p1 = float(rng.uniform(0.02, 0.4)); p2 = float(rng.uniform(p1, 0.49))
    k1, k2 = int(rng.integers(1, 2**n+1)), int(rng.integers(1, 2**n+1))
    e1 = list(rng.integers(0, k1, 2**n)); e2 = list(rng.integers(0, k2, 2**n))
    lhs, mid, rhs, dbar = check_code(n, p1, p2, e1, e2)
    tot += 1
    if not (lhs >= mid-1e-9 and mid >= rhs-1e-9):
        fails += 1; print("chain FAIL", n, p1, p2, lhs, mid, rhs, dbar)
    minslack = min(minslack, lhs-rhs)
print(f"[2] end-to-end chain on {tot} random codes: {fails} failures, min slack {minslack:.3e}")
ok &= fails == 0

# ---------- 3. thresholds ---------------------------------------------------------
def nu(p1, p2, D):
    r1, r2 = 1-2*p1, 1-2*p2; q2 = (D-p2)/r2
    return r2*math.log((1-D)/D)/(r1**2*math.log((1-q2)/q2))
def muOB(p1, p2, D):
    r1, r2 = 1-2*p1, 1-2*p2; q1 = (D-p1)/r1
    return r2**2*math.log((1-q1)/q1)/(r1*math.log((1-D)/D))
def muTS(p1, p2, D, N=4000):
    # corner (R_one(p1,D),0) optimal in the single-sensor time-sharing hull iff
    # mu*R_one(p2,d) >= R_one(p1,D)+R_one'(p1,D)(d-D) for all d in [p2,1/2]
    eps = 1e-7
    s = (Rone(p1, D+eps)-Rone(p1, D-eps))/(2*eps)
    best = 0.0
    for d in np.linspace(p2, 0.5-1e-9, N):
        t = Rone(p1, D)+s*(d-D)
        if t > 0: best = max(best, t/Rone(p2, d))
    return best
print("[3] thresholds:  p1   p2    D   (r2/r1)^2  nu(D)  mu_TS(D)  mu_OB(D)")
for p1, p2 in [(0.1, 0.2), (0.05, 0.3), (0.2, 0.3)]:
    for D in [p2+0.02, 0.35, 0.4, 0.45, 0.49]:
        if D <= p2: continue
        print(f"     {p1:.2f} {p2:.2f} {D:.2f}   {((1-2*p2)/(1-2*p1))**2:.4f}   {nu(p1,p2,D):.4f}  {muTS(p1,p2,D):.4f}   {muOB(p1,p2,D):.4f}")

# ---------- 4. BT vs time sharing (heuristic numerics) ----------------------------
def stats(p1, p2, A, B):
    P = np.zeros((2, 2, 2, A.shape[1], B.shape[1]))
    for x in range(2):
        for y1 in range(2):
            for y2 in range(2):
                P[x, y1, y2] = 0.5*(p1 if y1 != x else 1-p1)*(p2 if y2 != x else 1-p2)*np.outer(A[y1], B[y2])
    Pxu = P.sum((1, 2)); D = 1-np.maximum(Pxu[0], Pxu[1]).sum()
    I1 = H(P.sum((0, 2, 3))) + H(P.sum((0, 1, 2))) - H(P.sum((0, 1, 2, 3))) - H(P.sum((0, 2)))
    I2 = 1 + H(P.sum((0, 1, 2, 3))) - H(P.sum((0, 1, 3)))
    return D, I1, I2
def sm(z, k):
    z = z.reshape(2, k); e = np.exp(z-z.max(1, keepdims=True)); return e/e.sum(1, keepdims=True)
def GTS(p1, p2, mu, lam):
    best = lam*0.5
    for p, w in [(p1, 1.0), (p2, mu)]:
        r = minimize_scalar(lambda d: w*Rone(p, d)+lam*d, bounds=(p, 0.5), method='bounded', options={'xatol': 1e-12})
        best = min(best, r.fun, w+lam*p)
    return best
def GBT(p1, p2, mu, lam, k=3, restarts=12):
    best = math.inf
    for _ in range(restarts):
        z0 = rng.normal(size=4*k)*rng.uniform(0.5, 6)
        f = lambda z: (lambda s: s[1]+mu*s[2]+lam*s[0])(stats(p1, p2, sm(z[:2*k], k), sm(z[2*k:], k)))
        res = minimize(f, z0, method='Nelder-Mead', options={'maxiter': 6000, 'xatol': 1e-10, 'fatol': 1e-13})
        best = min(best, res.fun)
    return best
worst = -1
for p1, p2 in [(0.1, 0.2), (0.15, 0.25)]:
    for mu in [0.3, 0.45, 0.6]:
        for lam in [1.5, 2.5, 4]:
            g, b = GTS(p1, p2, mu, lam), GBT(p1, p2, mu, lam)
            worst = max(worst, g-b)
print(f"[4] max (G_TS - G_BT) over 18 (p,mu,lambda) cases, |U|=3: {worst:+.2e} (positive would mean BT beats time sharing)")
print("ALL OK" if ok else "SOME CHECK FAILED")
sys.exit(0 if ok else 1)
