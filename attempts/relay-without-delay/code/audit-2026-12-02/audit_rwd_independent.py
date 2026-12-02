"""
Independent adversarial re-check (claude-opus-5-5, 2026-12-02) of
attempts/relay-without-delay/2026-12-02-gemini-4-neon-shannon-strategy-cm-suboptimality-and-cutset-gap.md

Written from scratch (no code reused from code/wave3-nit/). Requires numpy + mpmath only.
Run:  .venv/bin/python attempts/relay-without-delay/code/audit-2026-12-02/audit_rwd_independent.py

Channel W_CSI(eps,k):  X=(B,M) in {0,1} x Z_k, relay obs Y1=(Bt,N), Bt=BEC_eps(B), N~Unif(Z_k),
relay input R in {0,1}, destination Y=(B+R over the integers, M+N mod k, E=1{Bt=e}).
K_BEC(eps): k=2 and E dropped from Y.

Sections
  1. Sum-entropy lemma H(B+R) <= 1 + h(p)/4 + h(q)/4 (dense grid, integer sum).
  2. Claim 1 upper bound: numerically MAXIMISE the Chong-Motani c3 constraint alone (V const,
     which maximises c3) over |S|,|U| in {1,2,3}, all 64 Shannon strategies on Lift(W_CSI(eps,2)),
     multi-start exponentiated-gradient. Must never exceed (1-eps)log2 3 + 1.5 eps.
  3. Claim 2(b): exact Fraction enumeration of the two deterministic 2-use relays on W_CSI(4/5,6),
     full 144x1296 induced DMC, mpmath 50 digits; causality check; Blahut-Arimoto capacity of
     the induced DMC.
  4. Claim 2(c): 9-strategy 2-use CF witness on W_CSI(4/5,2), CF constraints recomputed.
  5. Claim 3(a): O^CSI(4/5) and eps_crit recomputed (mpmath, golden-section/bisection).
  6. Claim 3(b): dual function for O(1/2) maximised on a dense 4-D grid + local refinement;
     primal lower estimate of O(1/2) with |S|=2.
  7. Claim 3(b) hybrid witness on K_BEC(1/100): CM constraints recomputed.
  8. Multi-letter converse inequalities on random n=2 and n=3 RWD codes (both channels).
"""
import itertools
import math
from collections import defaultdict
from fractions import Fraction

import numpy as np
import mpmath as mp

mp.mp.dps = 50
LOG2_3 = math.log2(3)


def H(p):
    p = np.asarray(p, dtype=float).ravel()
    p = p[p > 1e-300]
    return float(-(p * np.log2(p)).sum())


def hb(x):
    if x <= 0 or x >= 1:
        return 0.0
    return -x * math.log2(x) - (1 - x) * math.log2(1 - x)


# ---------------------------------------------------------------------------
# 1. Lemma
# ---------------------------------------------------------------------------
def sec1():
    g = np.linspace(0, 1, 1001)
    P, Q = np.meshgrid(g, g, indexing="ij")
    d0, d2 = (1 - P) * (1 - Q), P * Q
    d1 = 1 - d0 - d2

    def ent(*ds):
        out = np.zeros_like(P)
        for d in ds:
            with np.errstate(divide="ignore", invalid="ignore"):
                out -= np.where(d > 0, d * np.log2(np.where(d > 0, d, 1)), 0)
        return out
    hP = ent(P, 1 - P)
    hQ = ent(Q, 1 - Q)
    viol = ent(d0, d1, d2) - (1 + hP / 4 + hQ / 4)
    i = np.unravel_index(np.argmax(viol), viol.shape)
    print(f"[1] max_(p,q) H(B+R) - 1 - h(p)/4 - h(q)/4 = {viol.max():.3e} at p={g[i[0]]}, q={g[i[1]]}")
    assert viol.max() <= 1e-12


# ---------------------------------------------------------------------------
# 2. Maximise c3 on Lift(W_CSI(eps, 2))
# ---------------------------------------------------------------------------
Y1S = [(bt, n) for bt in (0, 1, 2) for n in (0, 1)]          # bt=2 means erasure
STRATS = list(itertools.product((0, 1), repeat=6))             # t[y1 index] -> r
XS = [(b, m) for b in (0, 1) for m in (0, 1)]


def lift_tables(eps):
    W1 = np.zeros((4, 6))
    for xi, (b, m) in enumerate(XS):
        for yi, (bt, n) in enumerate(Y1S):
            if bt == b:
                W1[xi, yi] = (1 - eps) / 2
            elif bt == 2:
                W1[xi, yi] = eps / 2
    # y index = (b+r)*4 + (m^n)*2 + e
    yidx = np.zeros((4, 64, 6), dtype=int)
    for xi, (b, m) in enumerate(XS):
        for ti, t in enumerate(STRATS):
            for yi, (bt, n) in enumerate(Y1S):
                r = t[yi]
                yidx[xi, ti, yi] = (b + r) * 4 + (m ^ n) * 2 + (1 if bt == 2 else 0)
    onehot = np.zeros((4 * 64 * 6, 12))
    onehot[np.arange(4 * 64 * 6), yidx.ravel()] = 1.0
    return W1, onehot


def c3_value(psu, pxsu, pts, W1, onehot):
    """c3 with V const = I(X,T;Y|S,U) + I(U;Y1|S,T); T indep (U,X) given S."""
    S, U = psu.shape
    tot = 0.0
    for s in range(S):
        ps = psu[s].sum()
        if ps <= 0:
            continue
        pu_s = psu[s] / ps
        # I(U;Y1|S=s)  (= I(U;Y1|S=s,T) since T indep (U,Y1) given S)
        py1_su = pxsu[s] @ W1                       # (U,6)
        py1_s = pu_s @ py1_su
        iu = H(py1_s) - sum(pu_s[u] * H(py1_su[u]) for u in range(U))
        ixt = 0.0
        for u in range(U):
            j = (pxsu[s, u][:, None, None] * pts[s][None, :, None] * W1[:, None, :]).reshape(-1)
            py = j @ onehot
            # H(Y|S,U,X,T) = H(N,E) = 1 + h(eps) exactly; compute it generically anyway
            jx = j.reshape(4, 64, 6)
            hyxt = 0.0
            for xi in range(4):
                for ti in range(64):
                    w = jx[xi, ti].sum()
                    if w > 1e-300:
                        hyxt += w * H((jx[xi, ti] / w) @ onehot[(xi * 64 + ti) * 6:(xi * 64 + ti + 1) * 6])
            ixt += pu_s[u] * (H(py) - hyxt)
        tot += ps * (ixt + iu)
    return tot


def c3_fast(psu, pxsu, pts, W1, onehot, hne):
    S, U = psu.shape
    tot = 0.0
    for s in range(S):
        ps = psu[s].sum()
        if ps <= 0:
            continue
        pu_s = psu[s] / ps
        py1_su = pxsu[s] @ W1
        iu = H(pu_s @ py1_su) - sum(pu_s[u] * H(py1_su[u]) for u in range(U))
        ixt = 0.0
        for u in range(U):
            j = (pxsu[s, u][:, None, None] * pts[s][None, :, None] * W1[:, None, :]).reshape(-1)
            ixt += pu_s[u] * (H(j @ onehot) - hne)
        tot += ps * (ixt + iu)
    return tot


def softmax(z, axis=-1):
    z = z - z.max(axis=axis, keepdims=True)
    e = np.exp(z)
    return e / e.sum(axis=axis, keepdims=True)


def sec2(rng):
    for eps in (0.8, 0.9, 1.0):
        W1, onehot = lift_tables(eps)
        hne = 1 + hb(eps)
        closed = (1 - eps) * LOG2_3 + 1.5 * eps
        best = -1
        for (S, U) in [(1, 1), (1, 2), (2, 2), (3, 3)]:
            for start in range(6 if S * U <= 4 else 3):
                z1 = rng.normal(size=(S, U)) * 2
                z2 = rng.normal(size=(S, U, 4)) * 2
                z3 = rng.normal(size=(S, 64)) * 2
                params = [z1, z2, z3]

                def f(ps):
                    psu = softmax(ps[0].ravel()).reshape(S, U)
                    return c3_fast(psu, softmax(ps[1]), softmax(ps[2]), W1, onehot, hne)
                val = f(params)
                lr = 2.0
                for it in range(120):
                    grads = []
                    for P in params:
                        g = np.zeros_like(P)
                        it_ = np.nditer(P, flags=["multi_index"])
                        for _ in it_:
                            idx = it_.multi_index
                            old = P[idx]
                            P[idx] = old + 1e-5
                            g[idx] = (f(params) - val) / 1e-5
                            P[idx] = old
                        grads.append(g)
                    new = [P + lr * g for P, g in zip(params, grads)]
                    nv = f(new)
                    if nv > val:
                        params, val = new, nv
                        lr *= 1.2
                    else:
                        lr *= 0.5
                        if lr < 1e-6:
                            break
                # verify with the slow generic evaluator
                psu = softmax(params[0].ravel()).reshape(S, U)
                vslow = c3_value(psu, softmax(params[1]), softmax(params[2]), W1, onehot)
                assert abs(vslow - val) < 1e-9
                best = max(best, val)
        print(f"[2] eps={eps}: max c3 found = {best:.12f}, closed form = {closed:.12f}, excess = {best - closed:.3e}")
        assert best <= closed + 1e-9


# ---------------------------------------------------------------------------
# 3. Deterministic two-use relays on W_CSI(4/5, 6)
# ---------------------------------------------------------------------------
def f1(bt, n):
    return int(n % 6 < {0: 2, 1: 4, 2: 3}[bt])


def f2_override(bt1, n1, bt2, n2):
    r1 = f1(bt1, n1)
    if bt2 == 2 and bt1 == 0 and r1 == 1:
        return 1
    if bt2 == 2 and bt1 == 1 and r1 == 0:
        return 0
    return f1(bt2, n2)


D_REFINED = {(0, 0, 0): 5, (0, 1, 0): 5, (1, 0, 0): 3, (1, 1, 0): 10, (2, 0, 0): 4, (2, 1, 0): 8,
             (0, 0, 1): 14, (0, 1, 1): 9, (1, 0, 1): 7, (1, 1, 1): 19, (2, 0, 1): 10, (2, 1, 1): 14,
             (0, 0, 2): 11, (0, 1, 2): 12, (1, 0, 2): 0, (1, 1, 2): 13, (2, 0, 2): 8, (2, 1, 2): 10}


def f2_refined(bt1, n1, bt2, n2):
    r1 = f1(bt1, n1)
    lst = [n for n in range(6) if f1(bt1, n) == r1]
    return int(6 * lst.index(n1) + n2 < D_REFINED[(bt1, r1, bt2)])


def induced_dmc(eps, f2, k=6):
    """Exact W(y^2|x^2) of the 2-use super-channel with relay maps (f1, f2); rows as dicts."""
    xs = [(b1, m1, b2, m2) for b1 in (0, 1) for m1 in range(k) for b2 in (0, 1) for m2 in range(k)]
    rows = []
    for (b1, m1, b2, m2) in xs:
        row = defaultdict(Fraction)
        for e1, pe1 in ((0, 1 - eps), (1, eps)):
            for e2, pe2 in ((0, 1 - eps), (1, eps)):
                bt1 = 2 if e1 else b1
                bt2 = 2 if e2 else b2
                for n1 in range(k):
                    for n2 in range(k):
                        r1 = f1(bt1, n1)           # depends on current y1 only
                        r2 = f2(bt1, n1, bt2, n2)  # depends on y1_1, y1_2 (causal)
                        y = (b1 + r1, (m1 + n1) % k, e1, b2 + r2, (m2 + n2) % k, e2)
                        row[y] += pe1 * pe2 * Fraction(1, k * k)
        assert sum(row.values()) == 1
        rows.append(row)
    return xs, rows


def mi_exact(px, rows):
    py = defaultdict(Fraction)
    for p, row in zip(px, rows):
        for y, w in row.items():
            py[y] += p * w
    def Hm(vals):
        return -sum(mp.mpf(v.numerator) / v.denominator * mp.log(mp.mpf(v.numerator) / v.denominator, 2)
                    for v in vals if v)
    hy = Hm(py.values())
    hyx = sum(mp.mpf(p.numerator) / p.denominator * Hm(row.values()) for p, row in zip(px, rows) if p)
    return hy - hyx, len(py)


def blahut_arimoto(Wmat, iters=3000):
    n = Wmat.shape[0]
    p = np.full(n, 1.0 / n)
    for _ in range(iters):
        q = p @ Wmat
        with np.errstate(divide="ignore", invalid="ignore"):
            D = np.where(Wmat > 0, Wmat * np.log2(np.where(Wmat > 0, Wmat, 1) / np.where(q > 0, q, 1)), 0).sum(1)
        p = p * np.exp2(D)
        p /= p.sum()
    q = p @ Wmat
    with np.errstate(divide="ignore", invalid="ignore"):
        D = np.where(Wmat > 0, Wmat * np.log2(np.where(Wmat > 0, Wmat, 1) / np.where(q > 0, q, 1)), 0).sum(1)
    return float(p @ D), float(D.max())   # lower bound, upper bound on capacity


def sec3():
    eps = Fraction(4, 5)
    base = mp.mpf(1) / 5 * mp.log(3, 2) + mp.mpf(6) / 5
    print(f"[3] R_CM^SS(W_CSI(4/5,k)) closed form = {mp.nstr(base, 20)}")
    for name, f2, a in (("B1 override", f2_override, Fraction(19, 80)), ("B2 refined", f2_refined, Fraction(3, 14))):
        xs, rows = induced_dmc(eps, f2)
        pB = {(0, 0): a, (1, 1): a, (0, 1): Fraction(1, 2) - a, (1, 0): Fraction(1, 2) - a}
        px = [pB[(b1, b2)] / 36 for (b1, m1, b2, m2) in xs]
        I, ny = mi_exact(px, rows)
        print(f"    {name}: |Y^2|={ny}, (1/2) I(X^2;Y^2) = {mp.nstr(I / 2, 20)}, gap = {mp.nstr(I / 2 - base, 12)}")
        assert I / 2 - base > mp.mpf("1e-4")
        ys = sorted({y for r in rows for y in r})
        yi = {y: i for i, y in enumerate(ys)}
        Wm = np.zeros((len(xs), len(ys)))
        for i, r in enumerate(rows):
            for y, w in r.items():
                Wm[i, yi[y]] = float(w)
        lo, hi = blahut_arimoto(Wm)
        print(f"    {name}: induced-DMC capacity / 2 in [{lo / 2:.10f}, {hi / 2:.10f}] (Blahut-Arimoto)")
    # perturbation family R(delta) of Claim 2(a), exact via the H(Ya^2|E^2) shortcut, eps=4/5
    def R_of(delta):
        a = Fraction(1, 4) - delta
        xs, rows = induced_dmc(eps, f2_override)
        pB = {(0, 0): a, (1, 1): a, (0, 1): Fraction(1, 2) - a, (1, 0): Fraction(1, 2) - a}
        return mi_exact([pB[(x[0], x[2])] / 36 for x in xs], rows)[0] / 2
    d = Fraction(1, 10 ** 6)
    deriv = (R_of(d) - R_of(-d)) / (2 * mp.mpf(d.numerator) / d.denominator)
    print(f"    Claim 2(a) at eps=4/5: R'(0) ~ {mp.nstr(deriv, 10)} vs eps(1-eps)/3 = {mp.nstr(mp.mpf(4) / 75, 10)}")


# ---------------------------------------------------------------------------
# 4. 9-strategy two-use CF witness on W_CSI(4/5,2): recompute CF constraints
# ---------------------------------------------------------------------------
def Hd(d):
    return -sum(mp.mpf(v.numerator) / v.denominator * mp.log(mp.mpf(v.numerator) / v.denominator, 2)
                for v in d.values() if v)


def marg(atoms, idx):
    out = defaultdict(Fraction)
    for k_, v in atoms.items():
        out[tuple(k_[i] for i in idx)] += v
    return out


def cmi(atoms, A, B, C):
    return Hd(marg(atoms, A + C)) + Hd(marg(atoms, B + C)) - Hd(marg(atoms, C)) - Hd(marg(atoms, A + B + C))


def sec4():
    eps = Fraction(4, 5)
    a = Fraction(19, 80)

    def s1(i, bt, n):
        if bt == 2:
            return n
        return (0, bt, 1)[i]

    atoms = defaultdict(Fraction)   # (x2, t2, y2, y12)
    for b1, b2 in itertools.product((0, 1), repeat=2):
        pb = a if b1 == b2 else Fraction(1, 2) - a
        for m1, m2 in itertools.product((0, 1), repeat=2):
            for i, j in itertools.product(range(3), repeat=2):
                for e1, e2 in itertools.product((0, 1), repeat=2):
                    pe = (eps if e1 else 1 - eps) * (eps if e2 else 1 - eps)
                    bt1, bt2 = (2 if e1 else b1), (2 if e2 else b2)
                    for n1, n2 in itertools.product((0, 1), repeat=2):
                        r1 = s1(i, bt1, n1)
                        if bt2 == 2 and bt1 == 0 and r1 == 1:
                            r2 = 1
                        elif bt2 == 2 and bt1 == 1 and r1 == 0:
                            r2 = 0
                        else:
                            r2 = s1(j, bt2, n2)
                        y = (b1 + r1, m1 ^ n1, e1, b2 + r2, m2 ^ n2, e2)
                        atoms[((b1, m1, b2, m2), (i, j), y, (bt1, n1, bt2, n2))] += pb / 4 * Fraction(1, 9) * pe / 4
    assert sum(atoms.values()) == 1
    # CF (Cover-El Gamal Thm 6) with V = Y1^(2):
    #   R <= I(X,T;Y) - I(Y1;V|X,T,Y) = I(X,T;Y) - H(Y1|X,T,Y),   R <= I(X;Y,Y1|T)
    pen = Hd(marg(atoms, [0, 1, 2, 3])) - Hd(marg(atoms, [0, 1, 2]))
    c1 = cmi(atoms, [0, 1], [2], []) - pen
    c2 = cmi(atoms, [0], [2, 3], [1])
    print(f"[4] CF witness: pen={mp.nstr(pen, 5)}, c1/2={mp.nstr(c1 / 2, 18)}, c2/2={mp.nstr(c2 / 2, 18)}")
    # the 9 super-strategies are causal: x1_1 depends on y1_1 only (s1(i, bt1, n1)); checked by construction


# ---------------------------------------------------------------------------
# 5. O^CSI(eps)
# ---------------------------------------------------------------------------
def g_mp(v):
    if v <= 0:
        return mp.mpf(0)
    if v >= mp.mpf(1) / 4:
        return mp.mpf(1)
    p = (1 - mp.sqrt(1 - 4 * v)) / 2
    return -p * mp.log(p, 2) - (1 - p) * mp.log(1 - p, 2)


def G_mp(alpha, eps):
    lo, hi = max(mp.mpf(0), alpha - mp.mpf(1) / 4), min(mp.mpf(1) / 4, alpha)
    f = lambda v: g_mp(v) + eps * g_mp(alpha - v)
    # dense scan + golden refinement (F is concave if g is)
    vs = [lo + (hi - lo) * i / 400 for i in range(401)]
    i = max(range(401), key=lambda i: f(vs[i]))
    a, b = vs[max(i - 1, 0)], vs[min(i + 1, 400)]
    for _ in range(80):
        c, d = a + (b - a) * 0.382, a + (b - a) * 0.618
        if f(c) < f(d):
            a = c
        else:
            b = d
    return f((a + b) / 2)


def h_mp(x):
    return -x * mp.log(x, 2) - (1 - x) * mp.log(1 - x, 2)


def sec5():
    # concavity of g on [0,1/4] (numerical second differences)
    vs = np.linspace(1e-6, 0.25 - 1e-6, 20001)
    gv = np.array([hb((1 - math.sqrt(1 - 4 * v)) / 2) for v in vs])
    print(f"[5] max second difference of g on [0,1/4] = {np.max(np.diff(gv, 2)):.3e} (<=0 means concave)")
    eps = mp.mpf(4) / 5
    b1 = lambda a: (1 - eps) * mp.log(3, 2) + eps * (h_mp(a) + 1 - a)
    b2 = lambda a: (1 - eps) + G_mp(a, eps)
    lo, hi = mp.mpf(1) / 3, mp.mpf(1) / 2
    for _ in range(60):
        m = (lo + hi) / 2
        if b1(m) > b2(m):
            lo = m
        else:
            hi = m
    print(f"    alpha* = {mp.nstr(lo, 16)}, O^CSI(4/5) = {mp.nstr(b1(lo), 16)}, log2(3) - O = {mp.nstr(mp.log(3, 2) - b1(lo), 10)}")
    # direct scan of max_alpha min(b1,b2) over [0,1] as a cross-check of the [1/3,1/2] restriction
    best = max(min(b1(mp.mpf(i) / 400 + mp.mpf(1) / 800), b2(mp.mpf(i) / 400 + mp.mpf(1) / 800)) for i in range(400))
    print(f"    coarse scan over alpha in (0,1): max min = {mp.nstr(best, 12)}")
    lo, hi = mp.mpf("0.70"), mp.mpf("0.80")
    for _ in range(50):
        m = (lo + hi) / 2
        if (1 - m) + G_mp(mp.mpf(1) / 3, m) > mp.log(3, 2):
            lo = m
        else:
            hi = m
    print(f"    eps_crit = {mp.nstr(lo, 14)}")


# ---------------------------------------------------------------------------
# 6. O(1/2) on K_BEC(1/2): dual function and primal estimate
# ---------------------------------------------------------------------------
def per_state_terms(p, a0, a1, ae, eps=0.5):
    """Return (mu (law of B+R given s), pen_lower, bound2) for one state s.
    a_x = P(T(x,N)=1 | s), x in {0,1,e}. B indep (T,N) given s."""
    q0 = (1 - eps) * a0 + eps * ae          # P(R=1 | B=0, s)
    q1 = (1 - eps) * a1 + eps * ae
    mu = np.array([(1 - p) * (1 - q0), (1 - p) * q0 + p * (1 - q1), p * q1])
    pen = hb(eps) * ((1 - p) * abs(a0 - ae) + p * abs(a1 - ae))   # H(R|B,N,T,S=s) >= this (= with comonotone coupling)
    b2 = hb(p) + (1 - eps) * ((1 - p) * hb(a0) + p * hb(a1)) + eps * hb(ae)
    return mu, pen, b2


def sec6(rng):
    theta = 54366 / 1e6
    r1 = 362366 / 1e6
    r0 = (1 - r1) / 2
    l = np.array([-math.log2(r0), -math.log2(r1), -math.log2(r0)])

    # vectorised dual Phi = (1-theta)*(cross-entropy - pen) + theta*bound2
    def phi_vec(p, a0, a1, ae):
        def hv(x):
            with np.errstate(divide="ignore", invalid="ignore"):
                return np.where((x > 0) & (x < 1), -x * np.log2(np.clip(x, 1e-300, 1)) - (1 - x) * np.log2(np.clip(1 - x, 1e-300, 1)), 0.0)
        q0 = 0.5 * a0 + 0.5 * ae
        q1 = 0.5 * a1 + 0.5 * ae
        mu0, mu2 = (1 - p) * (1 - q0), p * q1
        mu1 = 1 - mu0 - mu2
        ce = mu0 * l[0] + mu1 * l[1] + mu2 * l[2]
        pen = (1 - p) * np.abs(a0 - ae) + p * np.abs(a1 - ae)
        b2 = hv(p) + 0.5 * ((1 - p) * hv(a0) + p * hv(a1)) + 0.5 * hv(ae)
        return (1 - theta) * (ce - pen) + theta * b2
    g = np.linspace(0, 1, 61)
    best, arg = -1, None
    for p in g:
        A0, A1, AE = np.meshgrid(g, g, g, indexing="ij")
        v = phi_vec(np.full_like(A0, p), A0, A1, AE)
        i = np.unravel_index(np.argmax(v), v.shape)
        if v[i] > best:
            best, arg = v[i], (p, A0[i], A1[i], AE[i])
    # local refinement (coordinate pattern search)
    x = np.array(arg, dtype=float)
    step = 1 / 60
    f = lambda z: float(phi_vec(*[np.array(c) for c in z]))
    fx = f(x)
    while step > 1e-10:
        improved = False
        for d in range(4):
            for sgn in (1, -1):
                z = x.copy()
                z[d] = min(1, max(0, z[d] + sgn * step))
                fz = f(z)
                if fz > fx:
                    x, fx, improved = z, fz, True
        if not improved:
            step /= 2
    print(f"[6] dual max of Phi over [0,1]^4 ~ {fx:.10f} at (p,a0,a1,ae)={np.round(x, 6)}; claimed certificate 1.5822700")
    # primal estimate of O(1/2) with |S|=2 (random search + pattern search)
    def primal(z):
        w = 1 / (1 + math.exp(-z[0]))
        mus, pens, b2s = [], [], []
        for s in range(2):
            p, a0, a1, ae = [1 / (1 + math.exp(-c)) for c in z[1 + 4 * s: 5 + 4 * s]]
            mu, pen, b2 = per_state_terms(p, a0, a1, ae)
            mus.append(mu); pens.append(pen); b2s.append(b2)
        ws = (w, 1 - w)
        mu = ws[0] * mus[0] + ws[1] * mus[1]
        bnd1 = H(mu) - (ws[0] * pens[0] + ws[1] * pens[1])
        bnd2 = ws[0] * b2s[0] + ws[1] * b2s[1]
        return min(bnd1, bnd2)
    pbest = -1
    for _ in range(30):
        z = rng.normal(size=9) * 2
        fz = primal(z)
        st = 1.0
        while st > 1e-7:
            imp = False
            for d in range(9):
                for sgn in (1, -1):
                    zz = z.copy(); zz[d] += sgn * st
                    v = primal(zz)
                    if v > fz:
                        z, fz, imp = zz, v, True
            if not imp:
                st /= 2
        pbest = max(pbest, fz)
    print(f"    primal estimate of O(1/2) with |S|=2: {pbest:.10f} (must be <= dual {fx:.10f}); log2 3 = {LOG2_3:.10f}")
    assert pbest <= fx + 1e-9


# ---------------------------------------------------------------------------
# 7. Hybrid witness on K_BEC(1/100)
# ---------------------------------------------------------------------------
def sec7():
    eps = Fraction(1, 100)
    atoms = defaultdict(Fraction)  # (s,u,x,t,y,y1,v)
    def app(t, bt):
        return {0: 0, 1: 1, 2: int(bt == 1), 3: int(bt != 0)}[t]
    for s in (0, 1):
        pb1 = Fraction(47, 200) if s == 0 else Fraction(153, 200)
        tl = [(0, Fraction(142, 200)), (1, Fraction(47, 200)), (2, Fraction(11, 200))] if s == 0 else \
             [(0, Fraction(47, 200)), (1, Fraction(142, 200)), (3, Fraction(11, 200))]
        for b in (0, 1):
            pb = pb1 if b else 1 - pb1
            for m in (0, 1):
                for t, pt in tl:
                    for e in (0, 1):
                        bt = 2 if e else b
                        r = app(t, bt)
                        for n in (0, 1):
                            atoms[(s, b, (b, m), t, (b + r, m ^ n), (bt, n), n)] += \
                                Fraction(1, 2) * pb * Fraction(1, 2) * pt * (eps if e else 1 - eps) * Fraction(1, 2)
    assert sum(atoms.values()) == 1
    S, U, X, T, Y, Y1, V = [[i] for i in range(7)]
    pen = cmi(atoms, Y1, V, S + U + X + T + Y)
    c1 = cmi(atoms, X + T, Y, []) - pen
    c2 = cmi(atoms, X, V + Y, S + U + T) + cmi(atoms, U, Y1, S + T)
    c3 = cmi(atoms, X, Y, S + U + T) + cmi(atoms, U, Y1, S + T) + cmi(atoms, T, Y, S + U) - pen
    print(f"[7] K_BEC(1/100) hybrid: c1={mp.nstr(c1, 14)} c2={mp.nstr(c2, 14)} c3={mp.nstr(c3, 14)} pen={mp.nstr(pen, 4)}")
    # Wave-1 number C_RC(K) claimed = 1.582264980469 (UNVERIFIED Wave-1 converse); recompute its formula
    lo, hi = mp.mpf("0.3"), mp.mpf("0.45")
    f1_ = lambda a: h_mp(a) + 1 - a
    G_ = lambda a: 2 * h_mp((1 - mp.sqrt(1 - 2 * a)) / 2)
    for _ in range(100):
        m = (lo + hi) / 2
        if f1_(m) > G_(m):
            lo = m
        else:
            hi = m
    print(f"    Wave-1 claimed C_RC(K) formula value = {mp.nstr(f1_(lo), 14)}")


# ---------------------------------------------------------------------------
# 8. multi-letter converse inequalities on random small RWD codes
# ---------------------------------------------------------------------------
def sec8(rng):
    for chan in ("CSI", "BEC"):
        for n in (2, 3):
            eps = 0.8 if chan == "CSI" else 0.5
            worst = [-9.0, -9.0, -9.0]
            for trial in range(150 if n == 2 else 40):
                nW = int(rng.integers(2, 9))
                Bc = rng.integers(0, 2, size=(nW, n))
                Mc = rng.integers(0, 2, size=(nW, n))
                # relay map phi_i: (bt^i, n^i) -> r, random table
                phi = [dict() for _ in range(n)]
                def relay(i, bts, ns):
                    key = (tuple(bts[:i + 1]), tuple(ns[:i + 1]))
                    if key not in phi[i]:
                        phi[i][key] = int(rng.integers(0, 2))
                    return phi[i][key]
                pWY = defaultdict(float)
                pB = defaultdict(float); pBtR = defaultdict(float); pBt = defaultdict(float)
                pYaE = [defaultdict(float) for _ in range(n)]
                pYa = [defaultdict(float) for _ in range(n)]
                pRBNT = [defaultdict(float) for _ in range(n)]
                pBNT = [defaultdict(float) for _ in range(n)]
                for w in range(nW):
                    for es in itertools.product((0, 1), repeat=n):
                        pe = np.prod([eps if e else 1 - eps for e in es])
                        bts = [2 if es[i] else int(Bc[w, i]) for i in range(n)]
                        for ns in itertools.product((0, 1), repeat=n):
                            pr = pe / nW / 2 ** n
                            rs = [relay(i, bts, ns) for i in range(n)]
                            ya = tuple(int(Bc[w, i]) + rs[i] for i in range(n))
                            yb = tuple(int(Mc[w, i]) ^ ns[i] for i in range(n))
                            y = (ya, yb, es) if chan == "CSI" else (ya, yb)
                            pWY[(w, y)] += pr
                            pB[tuple(Bc[w])] += pr
                            pBtR[(tuple(bts), tuple(rs))] += pr
                            pBt[tuple(bts)] += pr
                            for i in range(n):
                                pYaE[i][(ya[i], es[i])] += pr
                                pYa[i][ya[i]] += pr
                                # T_i = strategy phi_i(bt^{i-1}, ., n^{i-1}, .) as a full table
                                Ti = tuple(relay(i, bts[:i] + [b], list(ns[:i]) + [nn]) for b in (0, 1, 2) for nn in (0, 1))
                                pRBNT[i][(rs[i], int(Bc[w, i]), ns[i], Ti)] += pr
                                pBNT[i][(int(Bc[w, i]), ns[i], Ti)] += pr
                py = defaultdict(float)
                for (w, y), v in pWY.items():
                    py[y] += v
                I = H(list(py.values())) + math.log2(nW) - H(list(pWY.values()))
                def condH(joint_d, marg_d):
                    return H(list(joint_d.values())) - H(list(marg_d.values()))
                sum_cond = 0.0
                for i in range(n):
                    pE = defaultdict(float)
                    for (ya, e), v in pYaE[i].items():
                        pE[e] += v
                    sum_cond += condH(pYaE[i], pE)
                bnd2 = H(list(pB.values())) + condH(pBtR, pBt)
                bnd1bec = sum(H(list(pYa[i].values())) for i in range(n)) - sum(condH(pRBNT[i], pBNT[i]) for i in range(n))
                if chan == "CSI":
                    worst[0] = max(worst[0], I - sum_cond)
                else:
                    worst[2] = max(worst[2], I - bnd1bec)
                worst[1] = max(worst[1], I - bnd2)
            print(f"[8] {chan} n={n}: max violations  bound1(CSI)={worst[0]:.3e}  bound2={worst[1]:.3e}  bound1(BEC)={worst[2]:.3e}")
            assert max(worst) <= 1e-9


if __name__ == "__main__":
    rng = np.random.default_rng(20261202)
    sec1()
    sec3()
    sec4()
    sec5()
    sec7()
    sec8(rng)
    sec6(rng)
    sec2(rng)
    print("AUDIT SCRIPT FINISHED")
