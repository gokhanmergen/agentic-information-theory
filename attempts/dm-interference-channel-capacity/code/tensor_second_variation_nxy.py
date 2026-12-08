"""Local tensorization (second-variation) test vs. global two-letter TIN gain on the NXY channel.

Channel: Pr(Y=0 | T=t, S=s) = [[1, 1/2], [1, 0]] (rows t, cols s); receiver 2 sees S.
Objective (nats inside, bits printed): Phi_k = lam*I(T^k;Y^k) + H(S^k), s_k = max Phi_k / k.

(1) One-letter optimizer (p*, q*) = (P(T=0), P(S=0)) by multistart L-BFGS-B.
(2) Analytic 2x2 Hessian of Phi_2 at P*xP* in the two inter-letter correlating directions
    P_T2 = p*(x)p* + a g(x)g,  P_S2 = q*(x)q* + b f(x)f,  f = g = (1,-1):
        d2/da2  = -lam*alpha^2,      alpha = ||W_g q||^2_{P_Y},   W_g = sum_t g(t) W_t
        d2/dadb = -lam*beta^2,       beta  = <W_g q, Wbar f>_{P_Y}
        d2/db2  = -n^2 - lam*m^2 + lam*c^2,
           n = ||f||^2_{P_S}, m = ||Wbar f||^2_{P_Y}, c = sum_t P_T(t) ||W_t f||^2_{P_{Y|t}}
    (gradient in these directions is 0).  Checked against central finite differences.
(3) lam_loc: root of det(Hessian) = 0 (largest eigenvalue turns positive).
(4) Repetition branch R(lam) = max over P_T2 on {00,11} and arbitrary P_S2 of Phi_2/2;
    lam2* = root of R(lam) = s_1(lam).  Full 2-letter multistart optimum for comparison.
(5) One-letter HK support for lam >= 1 (CZI reduction): max lam*I(T;Y|U) + H(S) - I(U;S|Y), |U| = 3.
Seeds fixed; scipy >= 1.10, numpy >= 1.24.
"""
import itertools, numpy as np
from scipy.optimize import minimize, brentq
LN2 = np.log(2)
A = np.array([[1.0, 0.5], [1.0, 0.0]])
Wa = np.array([[[A[t, s], 1 - A[t, s]] for s in range(2)] for t in range(2)])  # [t,s,y]
def H(p):
    p = np.asarray(p).ravel(); p = p[p > 1e-300]; return -np.sum(p*np.log(p))
def obj1(p, q, lam):
    PT = np.array([p, 1-p]); PS = np.array([q, 1-q])
    PYt = np.einsum('s,tsy->ty', PS, Wa); PY = PT @ PYt
    return lam*(H(PY) - sum(PT[t]*H(PYt[t]) for t in range(2))) + H(PS)
def opt1(lam):
    best = None
    for p0 in np.linspace(0.05, 0.95, 7):
        for q0 in np.linspace(0.05, 0.95, 7):
            r = minimize(lambda z: -obj1(z[0], z[1], lam), [p0, q0], bounds=[(1e-9, 1-1e-9)]*2,
                         method='L-BFGS-B', options={'ftol': 1e-15, 'gtol': 1e-12})
            if best is None or r.fun < best.fun: best = r
    return best.x, -best.fun
def forms(p, q):
    PT = np.array([p, 1-p]); PS = np.array([q, 1-q]); f = np.array([1., -1.]); g = f
    PYt = np.einsum('s,tsy->ty', PS, Wa); PY = PT @ PYt
    nrm = lambda v, P: np.sum(v**2/P); ip = lambda u, v, P: np.sum(u*v/P)
    Wf = np.einsum('s,tsy->ty', f, Wa); Mf = PT @ Wf
    n = nrm(f, PS); c = sum(PT[t]*nrm(Wf[t], PYt[t]) for t in range(2)); m = nrm(Mf, PY)
    G = g @ PYt
    return n, c, m, nrm(G, PY), ip(G, Mf, PY)
def hess(p, q, lam):
    n, c, m, al, be = forms(p, q)
    return np.array([[-lam*al**2, -lam*be**2], [-lam*be**2, -n*n - lam*m*m + lam*c*c]])
def obj2(PT2, PS2, lam):
    W2 = np.einsum('asy,btz->abstyz', Wa, Wa)          # [t1,t2,s1,s2,y1,y2]
    PYgT = np.einsum('st,abstyz->abyz', PS2, W2)
    PY = np.einsum('ab,abyz->yz', PT2, PYgT)
    HYT = sum(PT2[a, b]*H(PYgT[a, b]) for a in range(2) for b in range(2))
    return lam*(H(PY) - HYT) + H(PS2)
sm = lambda z: np.exp(z - z.max())/np.exp(z - z.max()).sum()
def rep(lam, starts=8):
    rng = np.random.default_rng(0); best = None
    def f(z):
        a = 1/(1+np.exp(-z[0])); return -obj2(np.array([[a, 0], [0, 1-a]]), sm(z[1:]).reshape(2, 2), lam)/2
    for _ in range(starts):
        r = minimize(f, rng.normal(size=5), method='BFGS', options={'gtol': 1e-12})
        if best is None or r.fun < best.fun: best = r
    return -best.fun, best
def full2(lam, starts=40):
    rng = np.random.default_rng(1); best = None
    f = lambda z: -obj2(sm(z[:4]).reshape(2, 2), sm(z[4:]).reshape(2, 2), lam)/2
    for _ in range(starts):
        r = minimize(f, rng.normal(size=8)*2, method='L-BFGS-B', options={'ftol': 1e-14, 'gtol': 1e-10, 'maxiter': 5000})
        if best is None or r.fun < best.fun: best = r
    return -best.fun, sm(best.x[:4]), sm(best.x[4:])
def hkobj(PT, PUS, lam):
    J = np.einsum('t,us,tsy->utsy', PT, PUS, Wa)
    PU = PUS.sum(1); PS = PUS.sum(0); PUY = J.sum((1, 2)); PUTY = J.sum(2)
    PSY = J.sum((0, 1)); PUSY = J.sum(1); PY = J.sum((0, 1, 2))
    ITYgU = (H(PUY) - H(PU)) - (H(PUTY) - H(PUTY.sum(2)))
    IUSgY = H(PUY) + H(PSY) - H(PUSY) - H(PY)
    return lam*ITYgU + H(PS) - IUSgY
def hk1(lam, nu=3, starts=30):
    rng = np.random.default_rng(0); best = None
    f = lambda z: -hkobj(sm(z[:2]), sm(z[2:]).reshape(nu, 2), lam)
    for _ in range(starts):
        r = minimize(f, rng.normal(size=2+2*nu)*2, method='BFGS', options={'gtol': 1e-11})
        if best is None or r.fun < best.fun: best = r
    return -best.fun
if __name__ == "__main__":
    print("== (2) analytic Hessian vs finite differences ==")
    for lam in [2.0, 2.5]:
        (p, q), v = opt1(lam); PT = np.array([p, 1-p]); PS = np.array([q, 1-q]); gg = np.outer([1, -1], [1, -1])
        F = lambda a, b: obj2(np.outer(PT, PT) + a*gg, np.outer(PS, PS) + b*gg, lam); e = 1e-4; F0 = F(0, 0)
        fd = np.array([[(F(e, 0)-2*F0+F(-e, 0))/e**2, (F(e, e)-F(e, -e)-F(-e, e)+F(-e, -e))/(4*e*e)],
                       [0, (F(0, e)-2*F0+F(0, -e))/e**2]]); fd[1, 0] = fd[0, 1]
        print(f"lam={lam}: |Phi2(P*xP*) - 2 Phi1(P*)| = {abs(F0-2*v):.1e}; max|analytic-FD| = {np.abs(fd-hess(p, q, lam)).max():.1e}")
    print("== (2)-(3) local test along the one-letter optimizer ==")
    for lam in [1.2, 1.5, 1.8, 1.8344, 2.0, 2.2, 2.4, 2.5, 3.0]:
        (p, q), v = opt1(lam); Hm = hess(p, q, lam); n, c, m, al, be = forms(p, q)
        print(f"lam={lam:6.4f} p*={p:.6f} q*={q:.6f} s1={v/LN2:.7f} c/n={c/n:.4f} m/n={m/n:.4f} "
              f"Hbb={Hm[1,1]:+.3f} maxeig={np.linalg.eigvalsh(Hm).max():+.4e}")
    det = lambda lam: np.linalg.det(hess(*opt1(lam)[0], lam))
    print(f"lam_loc = {brentq(det, 2.2, 2.5, xtol=1e-10):.8f}")
    print("== (4) repetition branch vs one-letter, and full two-letter optimum ==")
    g = lambda lam: rep(lam)[0] - opt1(lam)[1]
    for lam in [1.8, 1.83, 1.835, 1.84]: print(f"lam={lam}: (R - s1) = {g(lam)/LN2:+.4e} bits")
    print(f"lam2* = {brentq(g, 1.83, 1.84, xtol=1e-9):.7f}")
    for lam in [1.84, 2.0, 2.5]:
        v2, PT2, PS2 = full2(lam); v1 = opt1(lam)[1]; vr = rep(lam)[0]
        print(f"lam={lam}: s2-s1={(v2-v1)/LN2:+.4e}  R-s1={(vr-v1)/LN2:+.4e}  P_T2={np.round(PT2,5)}  P_S2={np.round(PS2,5)}")
    print("== (5) one-letter HK (|U|=3) vs one-letter TIN ==")
    for lam in [1.5, 1.8, 1.9, 2.0, 2.2]:
        print(f"lam={lam}: hk1-s1 = {(hk1(lam)-opt1(lam)[1])/LN2:+.2e} bits")
