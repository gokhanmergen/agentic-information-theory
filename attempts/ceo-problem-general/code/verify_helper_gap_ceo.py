"""Verification for attempts/ceo-problem-general/2026-12-12-claude-opus-5-5-helper-gap.md

[1] Rigorous (Decimal, 50 digits, margins >= 1e-2) explicit instance of Claim 1:
    p1=1/10, p2=1/5, mu=1/10, D=0.102.  A Berger-Tung point at distortion p1 has
    R1+mu*R2 < a lower bound on the single-sensor time-sharing face S_TS(mu,D).
[2] Lagrangian scan (heuristic): G_TS(mu,lam) - G_BT(mu,lam) with |U1|=|U2|=3,
    for mu on both sides of (rho1*rho2)^2.
[3] Claim 3 table: new lower bound S*(mu) - h((D-p1)/m) on the face S_op(mu,D)
    versus the best previously recorded lower bound (sum rate + decoupling region),
    and versus the Berger-Tung upper bound S*(mu).
Run: python3 verify_helper_gap_ceo.py   (about 2 minutes; exits 0 iff checks pass)
"""
import math, sys
from decimal import Decimal as Dm, getcontext
import numpy as np
from scipy.optimize import minimize, minimize_scalar, brentq
getcontext().prec = 50
ok = True

# ---------------- [1] rigorous instance ------------------------------------------
def hD(x):
    x = Dm(x)
    if x <= 0 or x >= 1: return Dm(0)
    return -(x*x.ln() + (1-x)*(1-x).ln()) / Dm(2).ln()
def starD(a, b): return a + b - 2*a*b
p1, p2, mu = Dm(1)/10, Dm(1)/5, Dm(1)/10
r1, r2 = 1-2*p1, 1-2*p2
q = starD(p1, p2)                      # crossover of Y1 vs Y2 = 0.26
a = Dm(3)/100                          # helper test-channel crossover U2 = Y2 xor Bern(a)
R1h = hD(starD(q, a))                  # I(Y1;U1|U2) with U1 = Y1 : H(Y1|U2)
R2h = 1 - hD(a)                        # I(Y2;U2|U1) <= I(Y2;U2); sum = H(Y1)+... see md
c = R1h + mu*R2h
print(f"[1] (rho1 rho2)^2 = {float((r1*r2)**2):.4f} > mu = {float(mu)}")
print(f"    helper point at D=p1: R1={float(R1h):.6f} R2={float(R2h):.6f}  R1+mu R2 = {float(c):.6f}")
D = Dm(102)/1000
lam_min = 1 - (D-p1)/(p2-p1)
D1max = p1 + (D-p1)/lam_min
TSlb = lam_min*(1 - hD((D1max-p1)/r1))
print(f"    D={float(D)}: lambda_min={float(lam_min):.4f}, D1<= {float(D1max):.6f}, S_TS lower bound = {float(TSlb):.6f}")
margin = TSlb - c
print(f"    margin S_TS_lb - (R1+mu R2) = {float(margin):.6f}")
ok &= margin > Dm(1)/100
# BT rate check of the helper point directly from the joint law (float, independent code path)
def H(v):
    v = v[v > 1e-300]; return float(-(v*np.log2(v)).sum())
def stats(p1, p2, A, B):
    P = np.zeros((2, 2, 2, A.shape[1], B.shape[1]))
    for x in range(2):
        for y1 in range(2):
            for y2 in range(2):
                P[x, y1, y2] = 0.5*(p1 if y1 != x else 1-p1)*(p2 if y2 != x else 1-p2)*np.outer(A[y1], B[y2])
    Pxu = P.sum((1, 2)); Dd = 1-np.maximum(Pxu[0], Pxu[1]).sum()
    # I(Y1;U1|U2), I(Y2;U2|U1), I(Y1Y2;U1U2)
    PY1U1U2 = P.sum((0, 2)); PU1U2 = P.sum((0, 1, 2)); PU2 = P.sum((0, 1, 2, 3)); PY1U2 = P.sum((0, 2, 3))
    I1 = H(PY1U2) + H(PU1U2) - H(PU2) - H(PY1U1U2)
    PY2U1U2 = P.sum((0, 1)); PU1 = P.sum((0, 1, 2, 4)); PY2U1 = P.sum((0, 1, 4))
    I2 = H(PY2U1) + H(PU1U2) - H(PU1) - H(PY2U1U2)
    Is = H(P.sum((0, 3, 4))) + H(PU1U2) - H(P.sum(0))
    return Dd, I1, I2, Is
A = np.eye(2); af = 0.03; B = np.array([[1-af, af], [af, 1-af]])
Dd, I1, I2, Is = stats(0.1, 0.2, A, B)
print(f"    joint-law check: D={Dd:.6f} I(Y1;U1|U2)={I1:.6f} I(Y2;U2|U1)={I2:.6f} I(Y1Y2;U1U2)={Is:.6f}")
# BT constraints for (R1h,R2h): R1>=I1, R2>=I2, R1+R2>=Is
ok &= abs(Dd-0.1) < 1e-12 and float(R1h) >= I1-1e-12 and float(R2h) >= I2-1e-12 and float(R1h+R2h) >= Is-1e-12

# ---------------- [2] Lagrangian scan -------------------------------------------
rng = np.random.default_rng(7)
def hb(x):
    if x <= 0 or x >= 1: return 0.0
    return -x*math.log2(x)-(1-x)*math.log2(1-x)
def Rone(p, D):
    return 0.0 if D >= 0.5 else 1-hb((D-p)/(1-2*p))
def sm(z, k):
    z = z.reshape(2, k); e = np.exp(z-z.max(1, keepdims=True)); return e/e.sum(1, keepdims=True)
def GTS(p1, p2, mu, lam):
    best = lam*0.5
    for p, w in [(p1, 1.0), (p2, mu)]:
        r = minimize_scalar(lambda d: w*Rone(p, d)+lam*d, bounds=(p, 0.5), method='bounded', options={'xatol': 1e-12})
        best = min(best, r.fun, w+lam*p)
    return best
def GBT(p1, p2, mu, lam, k=3, restarts=10):
    best, arg = math.inf, None
    for _ in range(restarts):
        z0 = rng.normal(size=4*k)*rng.uniform(0.5, 6)
        f = lambda z: (lambda s: s[1]+mu*(s[3]-s[1])+lam*s[0])(stats(p1, p2, sm(z[:2*k], k), sm(z[2*k:], k)))
        res = minimize(f, z0, method='Nelder-Mead', options={'maxiter': 8000, 'xatol': 1e-10, 'fatol': 1e-13})
        if res.fun < best: best, arg = res.fun, res.x
    return best, stats(p1, p2, sm(arg[:2*k], k), sm(arg[2*k:], k))
print("[2] Lagrangian G = min R1 + mu R2 + lam D  (corner R1=I(Y1;U1|U2), R2=I(Y2;U2))")
for (pp1, pp2), mus, lams in [((0.1, 0.2), [0.1, 0.2, 0.225, 0.235, 0.3], [10, 20]),
                             ((0.05, 0.3), [0.05, 0.1, 0.2], [3, 6, 10])]:
    print(f"    p=({pp1},{pp2})  (rho1 rho2)^2 = {((1-2*pp1)*(1-2*pp2))**2:.4f}")
    for m_ in mus:
        for l_ in lams:
            g = GTS(pp1, pp2, m_, l_); b, s = GBT(pp1, pp2, m_, l_)
            print(f"      mu={m_:<6} lam={l_:<3} G_TS-G_BT={g-b:+.3e}   BT optimizer D={s[0]:.4f} R1={s[1]:.4f} R2={s[3]-s[1]:.4f}")

# ---------------- [3] Claim 3 table ---------------------------------------------
def hinv(u):
    if u <= 0: return 0.0
    if u >= 1: return 0.5
    return brentq(lambda x: hb(x)-u, 0, 0.5, xtol=1e-15)
def st(a, b): return a+b-2*a*b
def F(t, q): return hb(st(q, hinv(1-min(t, 1.0))))
def fp(R, p): return 1-hb(st(p, hinv(1-min(R, 1.0))))
def Sstar(mu, q, N=4000):
    return min(F(t, q)+mu*t for t in np.linspace(0, 1, N+1))
def prev_lb(p1, p2, mu, D, N=1500):
    # min R1+mu R2 over {R1+R2 >= R_one(p1,D), f_p1(R1)+f_p2(R2) >= 1-h(D), R >= 0}
    target, Rs = 1-hb(D), Rone(p1, D)
    best = math.inf
    for R2 in np.linspace(0, 1, N+1):
        need = target - fp(R2, p2)
        if need <= 0: R1 = 0.0
        elif need > fp(1.0, p1): continue
        else: R1 = brentq(lambda r: fp(r, p1)-need, 0, 1, xtol=1e-13)
        R1 = max(R1, Rs-R2)
        best = min(best, R1+mu*R2)
    return best
print("[3] face S_op(mu,D): previous lower bound | new lower bound S*-h((D-p1)/m) | BT upper S*")
for pp1, pp2 in [(0.1, 0.2), (0.05, 0.3)]:
    qq = st(pp1, pp2); m = min((pp2-pp1)/qq, (1-pp1-pp2)/(1-qq))
    print(f"    p=({pp1},{pp2}) q={qq:.4f} m={m:.4f}")
    for m_ in [0.05, 0.1, 0.2]:
        S = Sstar(m_, qq)
        for dD in [0.0005, 0.001, 0.002, 0.005]:
            D = pp1+dD
            new = S - hb(min(dD/m, 0.5)); old = prev_lb(pp1, pp2, m_, D)
            print(f"      mu={m_:<5} D={D:.4f}: prev {old:.4f} | new {new:.4f} | BT upper {S:.4f}")
            ok &= new <= S + 1e-12
print("ALL OK" if ok else "SOME CHECK FAILED")
sys.exit(0 if ok else 1)
