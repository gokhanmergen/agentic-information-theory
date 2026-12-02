"""
Independent numerical re-check (claude-opus-5-5, 2026-12-02) of the gemini-4-neon attempt
2026-12-01-gemini-4-neon-disproof-nair-el-gamal-prop5.md.

Written from scratch: it does NOT import the attempt's code or code/ne_region_check.py.
Every information quantity is recomputed from the full joint pmf of
(U1, U2, U3, X, Y1, Y2, Y3) built from the channel matrix.

Parts
  A. Rate expressions of P* on W_{1/16}: the 10 strict inequalities of Claim 1, the literal
     10 Nair-El Gamal (NE) Prop. 5 inequalities, and the 8-inequality region of Claim 2.
  B. Float re-evaluation of T2(s), T1(s) (Claim 3/4) by dense grid + local refinement, and
     the best dual slope s.
  C. Multi-start optimisation of the literal NE-10 region on W_{1/16} at lambda = 4/3
     (lower estimates of sup over NE; must stay <= the certified 1.550733).
  D. Consistency checks that would break the achievability claim if violated:
     D1. degradedness: W_{1/16} is a degraded version of W_0 (Y1 = X), whose capacity equals
         NE(W_0) (multilevel, NE Thm. 1); the Claim-3 bound at e = 0 upper-bounds C(W_0);
         the claimed point must lie below it.
     D2. the 8-inequality region (Claim 5, general) at e = 0 must never exceed C(W_0):
         multi-start maximisation of lambda*R0+R1 over the 8-ineq region at e = 0 versus the
         e = 0 Claim-3 upper bound, for several lambda.
     D3. NE Prop. 6 outer bound evaluated at P*: the claimed point must satisfy it for SOME law
         (we check P* itself).
Run:  python3 audit_recheck.py      (numpy, scipy; parts A,B,E ~20 s; C,D ~15 min single core)
"""
import itertools, math, sys, functools
print = functools.partial(print, flush=True)
import numpy as np
from scipy.optimize import linprog, minimize, minimize_scalar

rng = np.random.default_rng(20261202)
LOG2 = math.log(2)

def H(p):
    p = np.asarray(p, float).ravel()
    p = p[p > 1e-300]
    return float(-(p * np.log2(p)).sum())

def marg(J, keep):
    axes = tuple(i for i in range(J.ndim) if i not in keep)
    M = J.sum(axis=axes)
    return M

def Hm(J, keep):
    return H(marg(J, tuple(sorted(keep))))

def I(J, A, B, C=()):
    A, B, C = set(A), set(B), set(C)
    return Hm(J, A | C) + Hm(J, B | C) - Hm(J, A | B | C) - (Hm(J, C) if C else 0.0)

# ---- channel W_e:  X in {0,1,2}; Y1 = BEC_e(X) in {0,1,2,E=3}; Y2 = 1[X=2]; Y3 = 1[X=1]
def channel(e):
    W1 = np.zeros((3, 4)); W2 = np.zeros((3, 2)); W3 = np.zeros((3, 2))
    for x in range(3):
        W1[x, x] = 1 - e; W1[x, 3] = e
        W2[x, 1 if x == 2 else 0] = 1
        W3[x, 1 if x == 1 else 0] = 1
    return W1, W2, W3

# axes: 0 U1, 1 U2, 2 U3, 3 X, 4 Y1, 5 Y2, 6 Y3
U1, U2, U3, X, Y1, Y2, Y3 = range(7)

def joint(P, e):
    W1, W2, W3 = channel(e)
    return np.einsum('abcx,xi,xj,xk->abcxijk', P, W1, W2, W3)

def quantities(P, e):
    J = joint(P, e)
    V2, V3 = (U1, U2), (U1, U3)
    q = dict(
        I2=I(J, V2, (Y2,)), I3=I(J, V3, (Y3,)), I23=I(J, V2, V3, (U1,)),
        K=I(J, (X,), (Y1,)), L1=I(J, (X,), (Y1,), (U1,)),
        L2=I(J, (X,), (Y1,), V2), L3=I(J, (X,), (Y1,), V3),
        L23=I(J, (X,), (Y1,), (U1, U2, U3)),
        IU1Y1=I(J, (U1,), (Y1,)),
        IV2Y1gU1=I(J, V2, (Y1,), (U1,)), IV3Y1gU1=I(J, V3, (Y1,), (U1,)),
        IV2V3gU1Y1=I(J, V2, V3, (U1, Y1)),
    )
    return q

def ne10(q):
    """literal 10 Lean/NE inequalities as rows a*R0 + b*R1 <= c."""
    I2, I3, I23, K, L1, L2, L3, L23 = (q[k] for k in ('I2', 'I3', 'I23', 'K', 'L1', 'L2', 'L3', 'L23'))
    return [(1, 0, I2), (1, 0, I3), (2, 0, I2 + I3 - I23), (0, 1, L2 + L3), (0, 1, L1),
            (1, 1, K), (1, 1, I2 + L2), (1, 1, I3 + L3), (2, 1, I2 + I3 + L23 - I23),
            (2, 2, I2 + L2 + I3 + L3 - I23)]

def eight(q):
    rows = ne10(q)
    return [r for i, r in enumerate(rows) if i not in (3, 9)]

def lp_max(rows, lam):
    A = np.array([[r[0], r[1]] for r in rows], float); b = np.array([r[2] for r in rows], float)
    if (b < -1e-12).any():
        return -np.inf
    res = linprog([-lam, -1.0], A_ub=A, b_ub=np.maximum(b, 0), bounds=[(0, None), (0, None)], method='highs')
    return -res.fun if res.status == 0 else -np.inf

# ------------------------------------------------------------------ Part A
def Pstar():
    P = np.zeros((2, 2, 2, 3))
    # (u1,u2,u3,x)
    P[0, 0, 0, 0] = P[1, 0, 0, 0] = 3 / 20
    P[0, 1, 0, 2] = P[1, 0, 1, 1] = 6 / 20
    P[0, 0, 1, 1] = P[1, 1, 0, 2] = 1 / 20
    return P

def partA():
    print("=== A. rate expressions at P* on W_{1/16} (recomputed from full joint pmf) ===")
    e = 1 / 16
    q = quantities(Pstar(), e)
    for k, v in q.items():
        print(f"  {k:12s} = {v:.12f}")
    R0, S2, S3, B2, B3 = 0.2545, 0.6072, 0.6072, 0.0723, 0.0723
    R1, T2, T3 = S2 + S3, S2 + B2, S3 + B3
    checks = [("B2+B3 > I23", B2 + B3 - q['I23']), ("B2 < I23", q['I23'] - B2),
              ("R0+T2 < I2", q['I2'] - R0 - T2), ("R0+T3 < I3", q['I3'] - R0 - T3),
              ("R0+R1 < K", q['K'] - R0 - R1), ("R1 < L1", q['L1'] - R1),
              ("S3-B2 < L2", q['L2'] - (S3 - B2)), ("S2-B3 < L3", q['L3'] - (S2 - B3))]
    for n, m in checks:
        print(f"  {'OK ' if m > 0 else 'FAIL'} {n:14s} margin {m:+.3e}")
    lam = 4 / 3
    print(f"  claimed point 4/3 R0 + R1 = {lam*R0+R1:.12f}")
    print(f"  NE-10 (literal) max 4/3R0+R1 at P*  = {lp_max(ne10(q), lam):.10f}")
    print(f"  8-ineq max 4/3R0+R1 at P*           = {lp_max(eight(q), lam):.10f}")
    # co-information identity check
    lhs = q['L23'] - q['I23']; rhs = q['L2'] + q['L3'] - q['L1'] - q['IV2V3gU1Y1']
    print(f"  identity L23-I23 = L2+L3-L1-I(V2;V3|U1,Y1): {lhs:.12f} vs {rhs:.12f}")
    # NE Prop. 6 outer bound at P* (D3)
    ob_R0 = min(q['IU1Y1'], q['I2'] - q['IV2Y1gU1'], q['I3'] - q['IV3Y1gU1'])
    print(f"  D3: NE Prop.6 outer bound at P*: R0 <= {ob_R0:.6f} (need 0.2545), R1 <= {q['L1']:.6f} (need 1.2144)")
    return q

# ------------------------------------------------------------------ Part B
def hb(x):
    if x <= 0 or x >= 1:
        return 0.0
    return -(x * math.log2(x) + (1 - x) * math.log2(1 - x))

def Hv(*ps):
    return sum(-p * math.log2(p) for p in ps if p > 0)

def psi(p1, p2, cH, cI):
    if p1 <= 0 or p2 <= 0:
        return 0.0
    p0 = 1 - p1 - p2
    def g(mu):
        IZ = hb(p1) + hb(p2) - Hv(p0 + mu, p2 - mu, p1 - mu, mu)
        return 4 * cH * mu + cI * IZ
    r = minimize_scalar(g, bounds=(0, p1 * p2), method='bounded', options={'xatol': 1e-14})
    return min(r.fun, g(0.0), g(p1 * p2))

def F(p1, p2, e, lam, s):
    cH = lam / 2 * e; cI = 1 - lam / 2 + (lam - 1) * e
    p0 = 1 - p1 - p2
    if p0 < -1e-15 or p1 < 0 or p2 < 0:
        return -np.inf
    p0 = max(p0, 0.0)
    return (1 - e) * (Hv(p0, p1, p2) - lam / 2 * hb(p1) - lam / 2 * hb(p2)) - psi(p1, p2, cH, cI) - s * (p1 + p2)

def T2(lam, s):
    r = minimize_scalar(lambda x: -(lam * hb(x) + 2 * s * x), bounds=(0, 0.5), method='bounded',
                        options={'xatol': 1e-14})
    return max(-r.fun, 0.0, lam * 1 + s)

def T1(e, lam, s, N=400, verbose=False):
    best = -np.inf; pts = []
    for i in range(N + 1):
        for j in range(N + 1 - i):
            p1, p2 = i / N, j / N
            v = F(p1, p2, e, lam, s)
            pts.append((v, p1, p2))
    pts.sort(reverse=True)
    for v, p1, p2 in pts[:12]:
        r = minimize(lambda z: -F(z[0], z[1], e, lam, s), [p1, p2], method='Nelder-Mead',
                     options={'xatol': 1e-12, 'fatol': 1e-14, 'maxiter': 4000})
        cand = max(v, -r.fun)
        if cand > best:
            best = cand; arg = r.x if -r.fun >= v else (p1, p2)
    if verbose:
        print(f"    T1 argmax ~ p1={arg[0]:.6f}, p2={arg[1]:.6f}")
    return best

def partB():
    print("\n=== B. float re-evaluation of the Claim-3 bound on W_{1/16}, lambda = 4/3 ===")
    e, lam, s = 1 / 16, 4 / 3, -0.591
    t2 = T2(lam, s); t1 = T1(e, lam, s, N=300, verbose=True)
    print(f"  s=-0.591: T2 = {t2:.12f} (claimed <= 0.831728634184), T1 = {t1:.12f} (claimed <= 0.719004669679)")
    print(f"  T1+T2 = {t1+t2:.12f}  vs certified UB 1.550733303863 and claimed ACH 1.553733333333")
    # scan s
    best = (np.inf, None)
    for s_ in np.linspace(-0.66, -0.52, 15):
        v = T2(lam, s_) + T1(e, lam, s_, N=120)
        best = min(best, (v, s_))
    print(f"  best coarse dual slope: s = {best[1]:.4f}, bound = {best[0]:.9f}")
    return t1 + t2

# ------------------------------------------------------------------ Parts C/D helpers
def rand_law(k1, k2, k3, theta):
    w = np.exp(theta.reshape(k1, k2, k3, 3))
    return w / w.sum()

def opt_region(e, lam, region, shapes, starts, maxfev=2500):
    best = -np.inf
    for (k1, k2, k3) in shapes:
        n = k1 * k2 * k3 * 3
        for _ in range(starts):
            th0 = rng.normal(scale=2.5, size=n)
            f = lambda th: -max(lp_max(region(quantities(rand_law(k1, k2, k3, th), e)), lam), -10.0)
            r = minimize(f, th0, method='Powell', options={'maxfev': maxfev, 'xtol': 1e-5, 'ftol': 1e-9})
            r2 = minimize(f, r.x, method='Nelder-Mead', options={'maxfev': maxfev, 'xatol': 1e-7, 'fatol': 1e-11})
            best = max(best, -r.fun, -r2.fun)
    return best

def partC():
    print("\n=== C. multi-start optimisation of literal NE-10 on W_{1/16}, lambda=4/3 (lower estimates) ===")
    v = opt_region(1 / 16, 4 / 3, ne10, [(2, 2, 2), (3, 2, 2), (2, 3, 3), (1, 3, 3), (3, 1, 3)], starts=6)
    print(f"  best NE-10 value found = {v:.9f}  (certified sup <= 1.550733303863)")
    v8 = opt_region(1 / 16, 4 / 3, eight, [(2, 2, 2), (3, 2, 2)], starts=6)
    print(f"  best 8-ineq value found = {v8:.9f}  (claimed achievable 1.553733)")

def bound_e(e, lam):
    best = (np.inf, None)
    for s_ in np.linspace(-1.2, 0.0, 25):
        v = T2(lam, s_) + T1(e, lam, s_, N=100)
        best = min(best, (v, s_))
    s0 = best[1]
    for s_ in np.linspace(s0 - 0.05, s0 + 0.05, 11):
        v = T2(lam, s_) + T1(e, lam, s_, N=250)
        best = min(best, (v, s_))
    return best

def partD():
    print("\n=== D. consistency checks (would refute achievability if violated) ===")
    lam = 4 / 3
    ub0, s0 = bound_e(0.0, lam)
    print(f"  D1: Claim-3 bound at e=0, lambda=4/3: C(W_0) <= {ub0:.9f} (s={s0:.3f}); claimed point 1.553733 "
          f"{'OK (below)' if 1.553733334 < ub0 else 'VIOLATES degradedness'}")
    for lam in (1.2, 4 / 3, 1.5, 1.75):
        ub, _ = bound_e(0.0, lam)
        v8 = opt_region(0.0, lam, eight, [(2, 2, 2), (3, 2, 2), (2, 3, 3)], starts=4)
        print(f"  D2: e=0 lambda={lam:.3f}: max 8-ineq found = {v8:.9f}, upper bound on C(W_0) = {ub:.9f} "
              f"-> {'consistent' if v8 <= ub + 1e-7 else 'VIOLATION'}")

def partE(n=4000):
    """Claim 2: projection of the collision-discounted code system onto (R0,R1) equals the
    8 inequalities. Random nonneg. info-vectors with L23 <= min(L2,L3) <= max(L2,L3) <= L1,
    random (R0,R1); feasibility LP in (S1,S2,S3,T2,T3) vs. membership in 8-ineq."""
    print("\n=== E. Claim 2 (FM projection) random LP check ===")
    bad = 0; inside = 0
    for _ in range(n):
        I2, I3, I23 = rng.uniform(0, 2), rng.uniform(0, 2), rng.uniform(0, 1)
        L1 = rng.uniform(0, 2); L2, L3 = rng.uniform(0, L1), rng.uniform(0, L1)
        L23 = rng.uniform(0, min(L2, L3)); K = L1 + rng.uniform(0, 1)
        R0, R1 = rng.uniform(0, 1.2), rng.uniform(0, 2.5)
        q = dict(I2=I2, I3=I3, I23=I23, K=K, L1=L1, L2=L2, L3=L3, L23=L23)
        in8 = all(a * R0 + b * R1 <= c + 1e-12 for a, b, c in eight(q))
        # variables S1,S2,S3,T2,T3 >= 0
        A = [[0, 1, 1, -1, -1], [0, 1, 0, -1, 0], [0, 0, 1, 0, -1], [0, 0, 0, -1, 0], [0, 0, 0, 0, -1],
             [1, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]
        b = [-I23, 0, 0, -(R1 - L2), -(R1 - L3), L23, I2 - R0, I3 - R0]
        Aeq = [[1, 1, 1, 0, 0]]; beq = [R1]
        ok_scalar = (R0 + R1 <= K + 1e-12) and (R1 <= L1 + 1e-12)
        res = linprog(np.zeros(5), A_ub=A, b_ub=np.array(b) + 1e-10, A_eq=Aeq, b_eq=beq,
                      bounds=[(0, None)] * 5, method='highs')
        feas = (res.status == 0) and ok_scalar
        inside += in8
        bad += (feas != in8)
    print(f"  {n} samples, {inside} inside 8-ineq, mismatches = {bad}")

if __name__ == '__main__':
    partE()
    partA()
    partB()
    partC()
    partD()
