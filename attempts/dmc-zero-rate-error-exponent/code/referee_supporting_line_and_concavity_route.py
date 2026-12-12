"""Referee checks for the rho = 1 supporting-line theorem (gemini attempt, Claim 1)
and a test of its extension to every rho_0 (global concavity of A_W).

Attempt: attempts/dmc-zero-rate-error-exponent/2026-12-11-claude-opus-5-5-supporting-line-referee.md
Requires numpy, scipy, sympy, mpmath.  Runtime: a few minutes on a laptop.
Run: python3 referee_supporting_line_and_concavity_route.py

Part A  symbolic and 50-digit checks of Lemma 2 (derivative formula and the
        hyperbolic identity) and of Lemma 1's integral representation.
Part B  floating-point check of inequality (5) and of the supporting line
        A_W(rho) <= a_z + (rho-1) t* on random binary-input channels, and a
        finite-difference check of A_W'(1) = t*.
Part C  the canonical Hoelder certificate at a general rho_0:
        C1  random channels: how often the certificate reaches the tangent bound;
        C2  50-digit counterexample where it does not (the tangent bound still holds);
        C3  same point: the two-parameter weight family recovers the true value;
        C4  without the normalisation constraint E[a^{s0}] = E[b^{s0}] the
            certificate inequality fails already for two-point laws.
"""
import numpy as np
import sympy as sp
import mpmath as mp
from scipy.optimize import minimize_scalar

# ---------------------------------------------------------------- Part A
t, r, y, x, uu = sp.symbols('t r y x u', positive=True)
lnhu = sp.log((1 + t)**r + (1 - t)**r) + r / (2 - r) * sp.log(((1 + t)**r - (1 - t)**r) / t)
dlnhu = sp.diff(lnhu, t)
Phi = (2 - r) * (x**(r - 1) - 1) / (x**r + 1) + r * (x**(r - 1) + 1) / (x**r - 1) - 2 / (x - 1)
claimed = (r * (x + 1) / (2 * (2 - r)) * Phi).subs(x, (1 + t) / (1 - t))
mp.mp.dps = 50
rng = np.random.default_rng(20261211)
worstA = 0
for _ in range(200):
    tv = mp.mpf(rng.uniform(0.01, 0.99)); rv = mp.mpf(rng.uniform(0.02, 1.98))
    a1 = sp.N(dlnhu.subs({t: tv, r: rv}), 40); a2 = sp.N(claimed.subs({t: tv, r: rv}), 40)
    worstA = max(worstA, abs(a1 - a2) / (1 + abs(a1)))
    yv = mp.mpf(rng.uniform(0.01, 5))
    lhs = mp.e**yv * Phi.subs({x: sp.exp(2 * yv), r: rv}) * mp.sinh(rv * yv) * mp.cosh(rv * yv) * mp.sinh(yv)
    rhs = ((rv - 1) * mp.sinh(2 * yv) - mp.sinh(2 * (rv - 1) * yv)) / 2
    worstA = max(worstA, abs(sp.N(lhs, 40) - rhs) / (1 + abs(rhs)))
    # Lemma 1: ((1+t)^r-(1-t)^r)/t = r * int_0^1 ((1+ut)^{r-1}+(1-ut)^{r-1}) du
    I = rv * mp.quad(lambda w: (1 + w * tv)**(rv - 1) + (1 - w * tv)**(rv - 1), [0, 1])
    worstA = max(worstA, abs(((1 + tv)**rv - (1 - tv)**rv) / tv - I))
print("A: max relative discrepancy in Lemma 1/2 identities (200 random points, 40 digits):", sp.N(worstA, 3))
th = sp.symbols('theta'); k = sp.symbols('k', integer=True, positive=True)
ser = sp.series(th * sp.sinh(x) - sp.sinh(th * x), x, 0, 12).removeO()
coeffs = [sp.factor(ser.coeff(x, j)) for j in range(0, 12)]
print("A: Taylor coefficients of theta*sinh(x)-sinh(theta*x):", coeffs[:8])

# ---------------------------------------------------------------- Part B
def E0(P0, P1, rho, q):
    s = 1 + rho
    return -np.log2(np.sum((q * P0**(1 / s) + (1 - q) * P1**(1 / s))**s))

def A(P0, P1, rho):
    res = minimize_scalar(lambda q: -E0(P0, P1, rho, q), bounds=(0, 1), method='bounded',
                          options={'xatol': 1e-13})
    return max(-res.fun, E0(P0, P1, rho, 0.5))

def h2(p):
    p = np.clip(p, 1e-300, 1)
    q = np.clip(1 - p, 1e-300, 1)
    return -(p * np.log2(p) + q * np.log2(q))

viol5 = violL = 0; worst_fd = 0; nB = 0
for it in range(600):
    kk = int(rng.integers(2, 7))
    P0 = rng.dirichlet(np.ones(kk) * rng.uniform(0.1, 3)); P1 = rng.dirichlet(np.ones(kk) * rng.uniform(0.1, 3))
    z = np.sum(np.sqrt(P0 * P1)); az = -np.log2((1 + z) / 2)
    Q = (np.sqrt(P0) + np.sqrt(P1))**2 / (2 * (1 + z)); al = np.sqrt(P0) / (np.sqrt(P0) + np.sqrt(P1))
    tstar = 1 - Q @ h2(al)
    for rho in [0.01, 0.2, 0.5, 0.9, 1.1, 1.7, 3, 6, 15]:
        s = 1 + rho
        bound5 = az + (rho - 1) - s * (Q @ np.log2(al**(2 / s) + (1 - al)**(2 / s)))
        for q in np.linspace(0, 1, 41):
            nB += 1
            if E0(P0, P1, rho, q) > bound5 + 1e-11: viol5 += 1
        if bound5 > az + (rho - 1) * tstar + 1e-11: violL += 1
        if A(P0, P1, rho) > az + (rho - 1) * tstar + 1e-11: violL += 1
    hstep = 1e-5
    fd = (A(P0, P1, 1 + hstep) - A(P0, P1, 1 - hstep)) / (2 * hstep)
    worst_fd = max(worst_fd, abs(fd - tstar))
print(f"B: {nB} (channel,rho,q) checks of (5): {viol5} violations; supporting-line violations: {violL};"
      f" max |finite-difference A'(1) - t*| = {worst_fd:.2e}")

# ---------------------------------------------------------------- Part C
def tilt(P0, P1, s0):
    res = minimize_scalar(lambda q: np.sum((q * P0**(1 / s0) + (1 - q) * P1**(1 / s0))**s0),
                          bounds=(0, 1), method='bounded', options={'xatol': 1e-14})
    q0 = res.x
    m = q0 * P0**(1 / s0) + (1 - q0) * P1**(1 / s0)
    return q0, m**s0 / np.sum(m**s0), q0 * P0**(1 / s0) / m

def cert_gap(al, w, q0, s0, s, c=0.0):
    """ln(E[g u]/||g||_{s'}) + (s-s0)/s E[D(al||q0)]  (>= 0 means the certificate proves the tangent bound)."""
    rr = s0 / s; a = al / q0; b = (1 - al) / (1 - q0); spp = s / (s - 1)
    with np.errstate(all='ignore'):
        D = np.where(al > 0, al * np.log(al / q0), 0) + np.where(al < 1, (1 - al) * np.log((1 - al) / (1 - q0)), 0)
        num = (a - b) + c * (a**s0 - b**s0); den = a**rr - b**rr
        g = np.where(np.abs(a - b) > 1e-10, num / den, (1 + c * s0) / rr)
    u = q0 * a**rr + (1 - q0) * b**rr
    return np.log(w @ (g * u)) - np.log(w @ g**spp) / spp + (s - s0) / s * (w @ D)

cnt = fail = 0
for it in range(2000):
    kk = int(rng.integers(2, 6))
    P0 = rng.dirichlet(np.ones(kk) * rng.uniform(0.2, 2)); P1 = rng.dirichlet(np.ones(kk) * rng.uniform(0.2, 2))
    s0 = 1 + rng.uniform(0.05, 5)
    q0, w, al = tilt(P0, P1, s0)
    if not (1e-3 < q0 < 1 - 1e-3): continue
    for s in [1.05, 1.5, 2.5, 5, 10]:
        if abs(s - s0) < 1e-2: continue
        cnt += 1
        if cert_gap(al, w, q0, s0, s) < -1e-9: fail += 1
print(f"C1: canonical certificate fails in {fail} of {cnt} random (channel, rho0, rho) cases")

mp.mp.dps = 40
P0 = [0.06939623741857344, 0.46530188103665787, 0.46530188103665787, 5.081108477108278e-10]
P1 = [1.6991026854749523e-11, 0.5016124938237719, 0.49774565641988716, 0.0006418497393497345]
P0 = [mp.mpf(v) for v in P0]; P1 = [mp.mpf(v) for v in P1]
P0 = [v / sum(P0) for v in P0]; P1 = [v / sum(P1) for v in P1]
s0 = mp.mpf('1.4533645059385398'); s = mp.mpf('1.0003572544749855')

def argminZ(S):
    lo, hi = mp.mpf(0), mp.mpf(1)
    der = lambda q: mp.fsum([(q * p**(1 / S) + (1 - q) * v**(1 / S))**(S - 1) * (p**(1 / S) - v**(1 / S)) for p, v in zip(P0, P1)])
    for _ in range(150):
        mid = (lo + hi) / 2
        if der(mid) > 0: hi = mid
        else: lo = mid
    return (lo + hi) / 2

Zm = lambda S, q: mp.fsum([(q * p**(1 / S) + (1 - q) * v**(1 / S))**S for p, v in zip(P0, P1)])
q0 = argminZ(s0); Z0 = Zm(s0, q0)
mm = [q0 * p**(1 / s0) + (1 - q0) * v**(1 / s0) for p, v in zip(P0, P1)]
w = [mi**s0 / Z0 for mi in mm]; al = [q0 * p**(1 / s0) / mi for p, mi in zip(P0, mm)]
a = [v / q0 for v in al]; b = [(1 - v) / (1 - q0) for v in al]
rr = s0 / s; spp = s / (s - 1)
t0 = mp.fsum([wi * (v * mp.log(v / q0) + (1 - v) * mp.log((1 - v) / (1 - q0))) for wi, v in zip(w, al)])
u = [q0 * ai**rr + (1 - q0) * bi**rr for ai, bi in zip(a, b)]
target = -(s - s0) / s * t0

def gapc(c):
    g = [((ai - bi) + c * (ai**s0 - bi**s0)) / (ai**rr - bi**rr) for ai, bi in zip(a, b)]
    if min(g) <= 0: return None
    return mp.log(mp.fsum([wi * gi * ui for wi, gi, ui in zip(w, g, u)])) - mp.log(mp.fsum([wi * gi**spp for wi, gi in zip(w, g)])) / spp - target

true_gap = mp.log(Zm(s, argminZ(s)) / Z0) / s - target
print("C2: q0 =", mp.nstr(q0, 12), " canonical certificate gap =", mp.nstr(gapc(0), 10),
      " true tangent gap =", mp.nstr(true_gap, 10))
best = max((gapc(sg * mp.mpf(10)**(e / 20.)), sg * mp.mpf(10)**(e / 20.)) for e in range(-60, 61) for sg in (1, -1)
           if gapc(sg * mp.mpf(10)**(e / 20.)) is not None)
print("C3: best two-parameter certificate gap =", mp.nstr(best[0], 10), "at c =", mp.nstr(best[1], 6))

worst = 1e9
for it in range(100000):
    q0f = rng.uniform(0.01, 0.99); x1 = rng.uniform(0, q0f); x2 = rng.uniform(q0f, 1)
    lam = (x2 - q0f) / (x2 - x1)
    s0f = 1 + rng.exponential(2); sf = 1 + rng.exponential(3)
    if abs(sf - s0f) < 1e-6: continue
    with np.errstate(all='ignore'):
        v = cert_gap(np.array([x1, x2]), np.array([lam, 1 - lam]), q0f, s0f, sf)
    if np.isfinite(v) and v < worst: worst = v; wc = (q0f, x1, x2, s0f, sf)
print("C4: two-point laws with mean q0 only: min certificate gap =", round(worst, 4), "at (q0,x1,x2,s0,s) =",
      tuple(round(float(v), 4) for v in wc))
