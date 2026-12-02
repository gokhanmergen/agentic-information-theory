"""Independent referee checks (claude-opus-5-5, 2026-12-02) for
attempts/correlated-sources-over-mac/2026-12-01-gemini-4-neon-reverse-hypercontractivity-outer-bound.md

Run:  PYTHONDONTWRITEBYTECODE=1 .venv/bin/python attempts/correlated-sources-over-mac/code/audit-2026-12-02/audit_revhc.py
(numpy + mpmath only; floating point -- these are sanity / falsification checks, not certificates.)

A. Validity of the cell bound L_r (Claim 2(a)) against exhaustive non-interactive simulations
   X1 = f(U^k), X2 = g(V^k) from DSBS(p)^k, k = 1, 2, 3 (all Boolean f, g) and random
   stochastic encoders; all four cells, plus Kang-Ulukus (Pearson <= r).
B. Claim 2(b) L_r > K_r on a dense grid, and the derivative formulas g', g'', g''' (finite diff).
C. Aloha MAC: dense-grid estimate of sup I(X1,X2;Y) over the region the B&B uses
   (KU + L_r on cells (1,1),(0,0)), versus (i) the certified targets, (ii) achievable
   points (k=1 stochastic encoders, k=2 deterministic encoders, independent inputs),
   which must lie inside the outer bound.
D. Wyner/dependence-balance lower bounds: the file's 2-state witnesses are evaluated for the
   single symmetric Wyner T only.  Here we evaluate them (and a numerically optimised witness)
   along the family T ~ Bern(1/2), U = T+E1, V = T+E2, E1~Bern(al1), E2~Bern(al2),
   which runs from T = U (al1 = 0) through Wyner's T (al1 = al2) to T = V (al1 = p).
E. Claim 4(b): max H(X1+X2) over binary Q with |Pearson| <= r (grid), vs the closed form.
"""
import itertools
import math

import numpy as np

LOG3 = math.log2(3.0)
rng = np.random.default_rng(20261202)


def h2(x):
    x = np.clip(np.asarray(x, dtype=float), 0.0, 1.0)
    with np.errstate(divide="ignore", invalid="ignore"):
        v = -x * np.log2(np.where(x > 0, x, 1)) - (1 - x) * np.log2(np.where(x < 1, 1 - x, 1))
    return v


def ent(*ps):
    t = 0.0
    for p in ps:
        p = np.asarray(p, dtype=float)
        t = t + np.where(p > 0, -p * np.log2(np.where(p > 0, p, 1)), 0.0)
    return t


def L_r(a, b, r):
    a = np.asarray(a, float)
    b = np.asarray(b, float)
    x = (1 - a) * (1 - b) / (a * b)
    return (1 - a - b) / (x ** (1.0 / (1.0 - r)) - 1.0)


def K_r(a, b, r):
    return np.maximum(0.0, a * b - r * np.sqrt(a * (1 - a) * b * (1 - b)))


def dsbs_k(p, k):
    P1 = np.array([[(1 - p) / 2, p / 2], [p / 2, (1 - p) / 2]])
    P = np.array([[1.0]])
    for _ in range(k):
        P = np.kron(P, P1)
    return P


def cell_violation(a, b, c, r, tol=1e-12):
    """Return min slack over the four cells of Q(x1,x2) - L_r(Q1(x1),Q2(x2)) where applicable,
    and min KU slack r*sd - |c-ab|."""
    q = {(1, 1): c, (1, 0): a - c, (0, 1): b - c, (0, 0): 1 - a - b + c}
    m1 = {1: a, 0: 1 - a}
    m2 = {1: b, 0: 1 - b}
    worst = np.full(np.shape(a), np.inf)
    for (x1, x2), qv in q.items():
        A, B = m1[x1], m2[x2]
        ok = (A > 1e-12) & (B > 1e-12) & (A + B < 1 - 1e-12)
        with np.errstate(all="ignore"):
            Lv = np.where(ok, L_r(np.where(ok, A, 0.25), np.where(ok, B, 0.25), r), -np.inf)
        worst = np.minimum(worst, np.where(ok, qv - Lv, np.inf))
    ku = r * np.sqrt(a * (1 - a) * b * (1 - b)) - np.abs(c - a * b)
    return worst, ku


def part_A():
    print("=== A. Validity of L_r against exhaustive NIS (all Boolean f,g on k bits) ===")
    for p in [0.05, 0.14, 0.25, 0.4]:
        r = 1 - 2 * p
        for k in [1, 2, 3]:
            P = dsbs_k(p, k)
            n = 2 ** k
            F = np.array(list(itertools.product([0, 1], repeat=n)), dtype=float)  # 2^(2^k) x 2^k
            pu = P.sum(1)
            pv = P.sum(0)
            a = F @ pu
            b = F @ pv
            C = F @ P @ F.T
            A = np.repeat(a[:, None], len(F), 1)
            B = np.repeat(b[None, :], len(F), 0)
            w, ku = cell_violation(A, B, C, r)
            print(f"  p={p:.2f} k={k}: #pairs={C.size:6d}  min cell slack={np.min(w):+.3e}  min KU slack={np.min(ku):+.3e}")
            assert np.min(w) > -1e-12 and np.min(ku) > -1e-12
        # random stochastic encoders
        for k in [1, 2, 3]:
            P = dsbs_k(p, k)
            n = 2 ** k
            F = rng.random((4000, n)) ** rng.uniform(0.2, 5, (4000, 1))
            G = rng.random((4000, n)) ** rng.uniform(0.2, 5, (4000, 1))
            a = F @ P.sum(1)
            b = G @ P.sum(0)
            c = np.einsum("in,nm,im->i", F, P, G)
            w, ku = cell_violation(a, b, c, r)
            assert np.min(w) > -1e-12 and np.min(ku) > -1e-12
        # tightness: closest approach for k=1 noisy encoders
        print(f"  p={p:.2f}: random stochastic encoders (k<=3, 12000 pairs): no violation")


def part_B():
    print("\n=== B. Claim 2(b): L_r > K_r on a grid; derivative formulas ===")
    worst = np.inf
    worst_rel = np.inf
    for r in np.linspace(0.01, 0.99, 99):
        g = np.linspace(1e-3, 1 - 1e-3, 400)
        A, B = np.meshgrid(g, g)
        m = A + B < 1 - 1e-6
        d = L_r(A[m], B[m], r) - K_r(A[m], B[m], r)
        worst = min(worst, d.min())
    print(f"  min (L_r - K_r) over grid = {worst:.3e}  (>0 expected, ->0 at a+b->1)")
    # derivative formulas
    maxerr = 0.0
    for _ in range(200):
        m = rng.uniform(1.05, 6)
        t = rng.uniform(1.01, 3)
        g = lambda t: m * (t * t - 1) - (m - (m - 1) * t) * (t ** (2 * m) - 1)
        g1 = 2 * m * t - (m - 1) + (2 * m + 1) * (m - 1) * t ** (2 * m) - 2 * m * m * t ** (2 * m - 1)
        g2 = 2 * m * (1 + t ** (2 * m - 2) * ((2 * m + 1) * (m - 1) * t - m * (2 * m - 1)))
        g3 = 2 * m * (2 * m - 1) * (m - 1) * t ** (2 * m - 3) * ((2 * m + 1) * t - 2 * m)
        e = 1e-4
        fd1 = (g(t + e) - g(t - e)) / (2 * e)
        fd2 = (g(t + e) - 2 * g(t) + g(t - e)) / e ** 2
        fd3 = (g(t + 2 * e) - 2 * g(t + e) + 2 * g(t - e) - g(t - 2 * e)) / (2 * e ** 3)
        maxerr = max(maxerr, abs(fd1 - g1) / (1 + abs(g1)), abs(fd2 - g2) / (1 + abs(g2)),
                     abs(fd3 - g3) / (1 + abs(g3)))
    print(f"  max rel. error of stated g', g'', g''' vs finite differences: {maxerr:.2e}")


def aloha_I12(a, b, c):
    return ent(1 - a - b + 4 * c / 3, a - 2 * c / 3, b - 2 * c / 3) - c * LOG3


def region_sup(p, N=1200, four_cells=False):
    """Dense grid sup of I12 over {KU, L_r on (1,1) & (0,0)} (the B&B region)."""
    r = 1 - 2 * p
    g = (np.arange(N) + 0.5) / N
    A, B = np.meshgrid(g, g, indexing="ij")
    sd = np.sqrt(A * (1 - A) * B * (1 - B))
    lo = np.maximum.reduce([np.zeros_like(A), A + B - 1, A * B - r * sd])
    hi = np.minimum.reduce([A, B, A * B + r * sd])
    with np.errstate(all="ignore"):
        m11 = A + B < 1
        lo = np.where(m11, np.maximum(lo, L_r(np.where(m11, A, .25), np.where(m11, B, .25), r)), lo)
        m00 = A + B > 1
        lo = np.where(m00, np.maximum(lo, A + B - 1 + L_r(np.where(m00, 1 - A, .25), np.where(m00, 1 - B, .25), r)), lo)
    best = -1.0
    arg = None
    # I12 is concave in c for fixed (a,b) (entropy of affine map minus linear): scan c
    for t in np.linspace(0, 1, 41):
        C = lo + t * np.maximum(hi - lo, 0)
        v = np.where(hi >= lo, aloha_I12(A, B, C), -1)
        i = np.unravel_index(np.argmax(v), v.shape)
        if v[i] > best:
            best, arg = v[i], (A[i], B[i], C[i])
    return best, arg


def nis_k1_sup(p, trials=20000):
    """Achievable-side check: max I12 over k=1 stochastic encoders (a valid NIS)."""
    P = dsbs_k(p, 1)
    F = rng.random((trials, 2))
    G = rng.random((trials, 2))
    # include extreme points
    E = np.array(list(itertools.product([0, 1, 0.5], repeat=2)), float)
    best = -1
    arg = None
    for _ in range(3):
        a = F @ P.sum(1)
        b = G @ P.sum(0)
        c = np.einsum("in,nm,im->i", F, P, G)
        v = aloha_I12(a, b, c)
        i = np.argmax(v)
        if v[i] > best:
            best, arg = v[i], (F[i].copy(), G[i].copy())
        # local refinement around the best
        F = np.clip(arg[0] + rng.normal(0, 0.05, (trials, 2)), 0, 1)
        G = np.clip(arg[1] + rng.normal(0, 0.05, (trials, 2)), 0, 1)
    return best, arg


def nis_k2_det_sup(p):
    P = dsbs_k(p, 2)
    F = np.array(list(itertools.product([0, 1], repeat=4)), float)
    a = F @ P.sum(1)
    b = F @ P.sum(0)
    C = F @ P @ F.T
    v = aloha_I12(a[:, None] + 0 * C, b[None, :] + 0 * C, C)
    return v.max()


def indep_sup():
    g = np.linspace(0, 1, 2001)
    A, B = np.meshgrid(g, g)
    v = aloha_I12(A, B, A * B)
    return v.max()


def part_C():
    print("\n=== C. Aloha MAC: region sup vs certified targets and achievable points ===")
    targets = {0.12: None, 0.123: None, 0.1395: 1.5819, 0.14: 1.5817, 0.2: 1.5685, 0.25: 1.5494, 0.3: 1.5205}
    ind = indep_sup()
    for p, T in targets.items():
        hj = 1 + float(h2(p))
        s, arg = region_sup(p)
        k1, _ = nis_k1_sup(p)
        k2 = nis_k2_det_sup(p)
        line = (f"  p={p:<6} H(U,V)={hj:.5f}  grid sup_R I12={s:.5f} at (a,b,c)=({arg[0]:.3f},{arg[1]:.3f},{arg[2]:.4f})"
                f"  | achievable-side: k=1 NIS {k1:.5f}, k=2 det {k2:.5f}, indep {ind:.5f}")
        print(line)
        assert k1 <= s + 1e-6 and k2 <= s + 1e-6 and ind <= s + 1e-6, "achievable point outside outer bound!"
        if T is not None:
            print(f"           certified target {T}: grid sup < target? {s < T}; implied rho_revHC ~ {s / hj:.5f}")
            assert s < T
    # CES operating point at p = 0.123 must be in the region
    p, sfr = 0.123, 0.681
    r = 1 - 2 * p
    a = b = sfr / 2
    c = p / 2 * sfr ** 2
    print(f"  CES point p=0.123: c={c:.5f} >= L_r(a,b)={float(L_r(a, b, r)):.5f}; I12={float(aloha_I12(a, b, c)):.6f} vs H(U,V)={1 + float(h2(p)):.6f}")


# ---------- D. dependence-balance witnesses over a family of T ----------

def comp_terms(w, ps, qs):
    """S-mixture with X1~Bern(ps), X2~Bern(qs) independent given S.  Returns the six Aloha
    quantities (I12, I1|X2, I2|X1, I12|S, I1|X2S, I2|X1S)."""
    w = np.asarray(w, float)
    ps = np.asarray(ps, float)
    qs = np.asarray(qs, float)

    def per(pq, qq):
        q00 = (1 - pq) * (1 - qq); q10 = pq * (1 - qq); q01 = (1 - pq) * qq; q11 = pq * qq
        return q00, q10, q01, q11

    def terms(q00, q10, q01, q11):
        I12 = ent(q00 + q11 / 3, q10 + q11 / 3, q01 + q11 / 3) - q11 * LOG3
        b = q01 + q11
        a = q10 + q11
        # I(X1;Y|X2): X2=0 -> Y=X1 ; X2=1 -> Y in {2 (x1=0), unif (x1=1)}
        with np.errstate(all="ignore"):
            t0 = np.where(1 - b > 0, (1 - b) * h2(np.where(1 - b > 0, q10 / np.where(1 - b > 0, 1 - b, 1), 0)), 0)
            g = np.where(b > 0, q11 / np.where(b > 0, b, 1), 0)
            t1 = b * (ent(g / 3, g / 3, 1 - 2 * g / 3) - g * LOG3)
            u0 = np.where(1 - a > 0, (1 - a) * h2(np.where(1 - a > 0, q01 / np.where(1 - a > 0, 1 - a, 1), 0)), 0)
            g2 = np.where(a > 0, q11 / np.where(a > 0, a, 1), 0)
            u1 = a * (ent(g2 / 3, g2 / 3, 1 - 2 * g2 / 3) - g2 * LOG3)
        return I12, t0 + t1, u0 + u1

    cs = per(ps, qs)
    I12s, I1s, I2s = terms(*cs)
    Q = [np.sum(w * x) for x in cs]
    I12, I1, I2 = terms(*Q)
    return np.array([I12, I1, I2, np.sum(w * I12s), np.sum(w * I1s), np.sum(w * I2s)])


def T_family(p, al1):
    al2 = (p - al1) / (1 - 2 * al1)
    hu, hv = float(h2(al1)), float(h2(al2))
    return np.array([1 + float(h2(p)), float(h2(p)), float(h2(p)), hu + hv, hu, hv])


def rho_of(vecs, betas, D):
    v = np.tensordot(betas, vecs, axes=1)
    m = D > 1e-12
    return np.min(v[m] / D[m])


def best_witness(D, nQ=2, nS=3, iters=4000, seeds=6):
    """Random-restart hill climbing for a lower bound on the DB bound at fixed T
    (Q time-sharing with nQ parts, each an nS-state S-mixture)."""
    best = -1
    for sd in range(seeds):
        th = rng.random((nQ, 3 * nS)) * 2 - 1
        bt = np.ones(nQ)
        sc = 0.5

        def ev(th, bt):
            vecs = []
            for qi in range(nQ):
                w = np.exp(th[qi, :nS]); w /= w.sum()
                ps = 1 / (1 + np.exp(-4 * th[qi, nS:2 * nS]))
                qs = 1 / (1 + np.exp(-4 * th[qi, 2 * nS:]))
                vecs.append(comp_terms(w, ps, qs))
            b = np.exp(bt); b /= b.sum()
            return rho_of(np.array(vecs), b, D)

        cur = ev(th, bt)
        for it in range(iters):
            th2 = th + rng.normal(0, sc, th.shape)
            bt2 = bt + rng.normal(0, sc, bt.shape)
            v = ev(th2, bt2)
            if v > cur:
                th, bt, cur = th2, bt2, v
            if it % 500 == 499:
                sc *= 0.6
        best = max(best, cur)
    return best


def part_D():
    print("\n=== D. Wyner/DB lower bounds: dependence on the auxiliary T ===")
    cases = {0.14: ((2 / 3, 0.0), 0.998397456), 0.2: ((16 / 25, 1 / 200), 0.910897502),
             0.25: ((3 / 5, 1 / 50), 0.855418049)}
    for p, ((p1, q1), revhc) in cases.items():
        vec = comp_terms([0.5, 0.5], [p1, q1], [q1, p1])
        al_w = (1 - math.sqrt(1 - 2 * p)) / 2
        print(f"  p={p}: revHC upper bound on rho* = {revhc}")
        for al1 in [0.0, al_w / 2, al_w, (al_w + p) / 2, p]:
            D = T_family(p, al1)
            r_file = rho_of(vec[None, :], np.array([1.0]), D)
            r_opt = best_witness(D)
            tag = "Wyner T (file)" if abs(al1 - al_w) < 1e-12 else ("T=U" if al1 == 0 else ("T=V" if al1 == p else ""))
            print(f"    al1={al1:.4f} ({tag:14s}) H(U|T)={D[4]:.4f} H(V|T)={D[5]:.4f}: "
                  f"file witness rho>={r_file:.5f}; best found witness rho>={r_opt:.5f}"
                  f"  {'(> revHC)' if r_opt > revhc else '(NOT above revHC)'}")


def part_E():
    print("\n=== E. Claim 4(b): max H(X1+X2) under |Pearson| <= r (grid) ===")
    N = 600
    g = (np.arange(N + 1)) / N
    for p in [0.2, 0.3, 0.35, 0.4, 0.45]:
        r = 1 - 2 * p
        best = -1
        for a in g[1:-1:2]:
            B = g[1:-1]
            sd = np.sqrt(a * (1 - a) * B * (1 - B))
            lo = np.maximum.reduce([np.zeros_like(B), a + B - 1, a * B - r * sd])
            hi = np.minimum.reduce([np.full_like(B, a), B, a * B + r * sd])
            for t in np.linspace(0, 1, 61):
                c = lo + t * np.maximum(hi - lo, 0)
                v = ent(1 - a - B + c, a + B - 2 * c, c)
                best = max(best, v.max())
        closed = LOG3 if r >= 1 / 3 else float(h2(p)) + 1 - p
        print(f"  p={p}: grid max H(Y)={best:.6f}, claimed closed form {closed:.6f}")


if __name__ == "__main__":
    part_A()
    part_B()
    part_C()
    part_D()
    part_E()
