"""Binary CEO, Hamming distortion: Berger-Tung sum rate via bias calculus.
Attempt: attempts/ceo-problem-general/2026-12-01-claude-opus-5-5-bt-sumrate-reduction.md

Usage:
  python bt_sumrate_bias_calculus.py direct   # Claim 1/5: direct 2-atom BT search vs single-sensor rate
  python bt_sumrate_bias_calculus.py lemma    # Claim 4: 60-digit grid check of inequality (E)
  python bt_sumrate_bias_calculus.py c2       # Claim 3(c): tau^2 coefficient check
Needs numpy, scipy, mpmath.  Runtime: direct ~2 min, lemma ~1 min, c2 instant.
"""
import sys
import numpy as np
import mpmath as mp

# ---------------- float helpers (bits) ----------------
def xlog(x):
    x = np.asarray(x, float); return np.where(x > 0, x * np.log2(np.where(x > 0, x, 1)), 0.0)
def psi(s):  # 1 - h((1+s)/2) = I(Y;U) contribution of posterior Y-bias s
    return 1 + xlog((1 + s) / 2) + xlog((1 - s) / 2)
def phi(t):  # (1+t)log2(1+t) - t/ln2
    return xlog(1 + t) - t / np.log(2)
def h(x): return -xlog(x) - xlog(1 - x)
def R1(p, D):  # single-sensor noisy RD function
    q = np.clip((D - p) / (1 - 2 * p), 0, 0.5); return 1 - h(q)

def atoms(a, b):  # mean-zero law: a w.p. b/(a+b), -b w.p. a/(a+b)
    if a + b < 1e-15: return np.array([0.0]), np.array([1.0])
    return np.array([a, -b]), np.array([b / (a + b), a / (a + b)])

def bt_point(a1, b1, a2, b2, p1, p2):
    """Exact BT sum rate I(Y1Y2;U1U2) and optimal Hamming distortion for binary U_i
    whose posterior Y_i-bias laws are the 2-atom laws atoms(a_i,b_i) (Claim 1)."""
    r1, r2 = 1 - 2 * p1, 1 - 2 * p2
    s1, w1 = atoms(a1, b1); s2, w2 = atoms(a2, b2)
    W = np.outer(w1, w2); S1 = s1[:, None]; S2 = s2[None, :]
    R = (w1 * psi(s1)).sum() + (w2 * psi(s2)).sum() - (W * phi(r1 * r2 * S1 * S2)).sum()
    T = (W * np.abs(r1 * S1 + r2 * S2)).sum()
    return R, (1 - T) / 2

def bt_point_bruteforce(a1, b1, a2, b2, p1, p2):
    """Same quantity from the joint pmf (independent check of the bias calculus)."""
    def chan(a, b):  # P(u|y): posterior Y-bias a (u=0) / -b (u=1), Y uniform
        s, w = atoms(a, b)
        # P(y=1|u) = (1+s)/2 ; P(u|y) = P(y|u)P(u)/P(y)
        return np.array([[w[u] * (1 - s[u]) / 2 * 2 for u in range(len(s))],
                         [w[u] * (1 + s[u]) / 2 * 2 for u in range(len(s))]])  # [y,u]
    C1, C2 = chan(a1, b1), chan(a2, b2)
    J = np.zeros((2, 2, 2, C1.shape[1], C2.shape[1]))
    for x in range(2):
        for y1 in range(2):
            for y2 in range(2):
                pr = 0.5 * (p1 if y1 != x else 1 - p1) * (p2 if y2 != x else 1 - p2)
                J[x, y1, y2] = pr * np.outer(C1[y1], C2[y2])
    PY = J.sum(axis=(0, 3, 4)); PU = J.sum(axis=(0, 1, 2)); PYU = J.sum(axis=0)
    m = PYU > 0
    I = (PYU[m] * np.log2(PYU[m] / (PY[:, :, None, None] * PU[None, None])[m])).sum()
    D = J.sum(axis=(1, 2)).min(axis=0).sum()
    return I, D

def direct(seed=0):
    from scipy.optimize import minimize
    rng = np.random.default_rng(seed)
    # consistency check of the bias calculus
    for _ in range(200):
        x = rng.random(4); p1, p2 = rng.random(2) * 0.49 + 0.005
        A = bt_point(*x, p1, p2); B = bt_point_bruteforce(*x, p1, p2)
        assert abs(A[0] - B[0]) < 1e-9 and abs(A[1] - B[1]) < 1e-12, (A, B)
    print('bias calculus matches brute-force joint pmf on 200 random instances')
    worst_all = 9
    pairs = [(p, p) for p in (0.02, 0.1, 0.2, 0.25, 0.3, 0.35, 0.4, 0.45, 0.49)] + \
            [(0.1, 0.2), (0.2, 0.3), (0.3, 0.35), (0.05, 0.45), (0.4, 0.45), (0.2, 0.21)]
    for p1, p2 in pairs:
        gap = lambda x: (lambda RD: RD[0] - R1(min(p1, p2), RD[1]))(bt_point(*np.clip(x, 0, 1), p1, p2))
        best = 9
        for _ in range(3000):
            best = min(best, gap(rng.random(4)))
        for _ in range(150):
            r = minimize(gap, rng.random(4), method='Nelder-Mead',
                         options={'xatol': 1e-10, 'fatol': 1e-14, 'maxiter': 4000})
            best = min(best, r.fun)
        worst_all = min(worst_all, best)
        print(f'p1={p1} p2={p2}: min over 2-atom BT pairs of [R_sum - R_1agent(p_min,D)] = {best:.3e}')
    print('overall min', worst_all)

# ---------------- high-precision objects for Lemma L / inequality (E) (nats) ----------------
def psin(s): return ((1 + s) * mp.log(1 + s) + (1 - s) * mp.log(1 - s)) / 2 if s < 1 else mp.log(2)
def parts(tau, rho):
    b1 = (tau + rho) / (1 + rho * tau); b0 = (rho - tau) / (1 - rho * tau)
    P1 = (1 + rho * tau) / 2; return b0, b1, 1 - P1, P1
def Dclosed(tau, rho, k):  # psi(tau/rho) + [dual lower bound on V^B(tau)] - V(0), both-tight dual point
    b0, b1, P0, P1 = parts(tau, rho)
    return (psin(tau / rho) - psin(rho * tau) + mp.log(2) + P0 * mp.log(mp.sinh(k * b0 / 2))
            + P1 * mp.log(mp.sinh(k * b1 / 2)) - mp.log(mp.sinh(k * (b0 + b1) / 2)) + mp.log(mp.cosh(k * rho / 2)))
def zr(tau, rho, k):  # <=0 : zero-rate dual point feasible (region (i)); >0 : region (ii)
    b0, b1, P0, P1 = parts(tau, rho); return P0 * mp.exp(k * b0) + P1 * mp.exp(-k * b1) - 1
def c2(rho, k):
    e = 1 - rho ** 2
    return (1 / rho ** 2 - rho ** 2) / 2 - e ** 2 * k ** 2 / 8 / mp.sinh(k * rho / 2) ** 2 + rho * e * k * mp.coth(k * rho)

def lemma():
    mp.mp.dps = 60
    mn = (mp.inf, None); cnt = 0
    rhos = [mp.mpf(i) / 50 for i in range(1, 50)] + [mp.mpf('0.001'), mp.mpf('0.995'), mp.mpf('0.999')]
    ks = [mp.mpf(10) ** (mp.mpf(j) / 8) for j in range(-32, 25)]   # k = kappa*ln2 in [1e-4, 1e3]
    for rho in rhos:
        for k in ks:
            lo, hi = mp.mpf(0), rho * (1 - mp.mpf(10) ** -30)
            for _ in range(200):   # tau_s = boundary of region (ii) (zr>0 on (0,tau_s))
                mid = (lo + hi) / 2
                if zr(mid, rho, k) > 0: lo = mid
                else: hi = mid
            ts = lo
            taus = [ts * mp.mpf(i) / 40 for i in range(1, 41)] + [ts * mp.mpf(10) ** (-j) for j in (3, 6, 10)]
            for t in taus:
                if zr(t, rho, k) <= 0: continue
                v = Dclosed(t, rho, k) / t ** 2; cnt += 1
                if v < mn[0]: mn = (v, (float(rho), float(k), float(t / ts)))
    print('points in region (ii):', cnt)
    print('min Delta_closed/tau^2 =', mp.nstr(mn[0], 10), 'at (rho,k,tau/tau_s) =', mn[1])

def c2check():
    mp.mp.dps = 60
    for r in ['0.05', '0.3', '0.6', '0.95']:
        for k in ['0.01', '1', '30']:
            r_, k_ = mp.mpf(r), mp.mpf(k); t = mp.mpf('1e-12')
            print(r, k, 'Delta/tau^2 =', mp.nstr(Dclosed(t, r_, k_) / t ** 2, 12),
                  ' c2 formula =', mp.nstr(c2(r_, k_), 12), ' 2(1-rho^2) =', mp.nstr(2 * (1 - r_ ** 2), 6))

if __name__ == '__main__':
    {'direct': direct, 'lemma': lemma, 'c2': c2check}[sys.argv[1] if len(sys.argv) > 1 else 'c2']()
