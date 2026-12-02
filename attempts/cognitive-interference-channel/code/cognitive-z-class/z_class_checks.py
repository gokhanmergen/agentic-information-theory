#!/usr/bin/env python3
"""Floating-point sanity checks (NOT proofs) for the attempt
attempts/cognitive-interference-channel/2026-12-01-claude-opus-5-5-cognitive-z-class.md

Indexing is the Lean one: transmitter 1 primary (knows M1), transmitter 2 cognitive.
A "cognitive Z channel" is one whose Y1-marginal W1(y1|x1,x2) does not depend on x2.

Pentagons used below (for a joint pmf p(v,u,x1,x2) and the channel):
  A_X = I(U;Y2|V) - I(U;X1|V),   A_Y = I(U;Y2|V) - I(U;Y1|V),
  T   = I(X1;Y1),
  P_in(p)  = {R >= 0 : R2 <= A_X, R1 <= T, R1+R2 <= I(X1;Y1|V) + I(V;Y2) + A_X}
  P_out(p) = {R >= 0 : R2 <= A_Y, R1 <= T, R1+R2 <= I(X1;Y1|V) + I(V;Y2) + A_Y}
  rect(p)  = {R >= 0 : R2 <= A_X, R1 <= I(X1;Y1|V) + min(I(V;Y1), I(V;Y2))}  (LMGS Thm 2 form)

Checks (seed 20261201; run: python3 z_class_checks.py; needs numpy, scipy):
  Z1  Claim 1 (frozen <= union P_in): on random Z channels and random full Lean
      configurations, the literal Lean polytope lies inside P_in(V=(Q,U0), U=(U2c,U2p)).
  Z2  Claim 1 (union P_in <= frozen): the embedding Q=U1p=U2c=const, U0=V, U2p=U,
      R'2p = I(U;X1|V) gives a Lean polytope equal to P_in(p).
  Z3  Claim 3 (Lemma A): on random Z* channels, P_out(p) <= P_in(q),
      q = p(v,u,a,x2) p(x1|a).
  Z4  Claim 4 (Lemma B): for q of the Z* product form, P_in(q) lies in the convex hull of
      rect(q) U rect(q~) U rect(q0), q~: V const, U'=(V,U);  q0: V,U const.
  Z5  Claim 2 (second part): P_in(p) <= P_out(p) on random (noisy) Z channels.
"""
import numpy as np
from scipy.optimize import linprog

TOL = 1e-9
LAMS = np.linspace(0.0, 1.0, 41)


def H(p, axes):
    axes = sorted(set(axes))
    other = tuple(i for i in range(p.ndim) if i not in axes)
    m = p.sum(axis=other) if other else p
    m = m[m > 0]
    return float(-(m * np.log2(m)).sum())


def cmi(p, A, B, C):
    return H(p, A + C) + H(p, B + C) - H(p, A + B + C) - H(p, C)


def rand_joint(rng, kv, ku, nx1, nx2):
    """Random p(v,u,x1,x2). Half of the time U is nearly independent of X1 given V
    (so that A_X >= 0 and the pentagons are non-empty); otherwise fully random."""
    if rng.random() < 0.5:
        return rand_simplex(rng, (kv, ku, nx1, nx2))
    pv = rand_simplex(rng, (kv,))
    px1 = rand_simplex(rng, (kv, nx1)); px1 /= np.maximum(px1.sum(1, keepdims=True), 1e-300)
    pu = rand_simplex(rng, (kv, ku)); pu /= np.maximum(pu.sum(1, keepdims=True), 1e-300)
    for v in range(kv):
        if px1[v].sum() == 0: px1[v] = 1.0 / nx1
        if pu[v].sum() == 0: pu[v] = 1.0 / ku
    alpha = 0.2 * rng.random()
    pux = (1 - alpha) * pu[:, :, None] + alpha * rand_simplex(rng, (kv, ku, nx1)) * ku * nx1
    pux /= pux.sum(axis=1, keepdims=True)
    # X2: mostly a deterministic function of (u, x1), with some randomness
    f = rng.integers(0, nx2, size=(ku, nx1))
    px2 = np.full((ku, nx1, nx2), 0.0)
    for u in range(ku):
        for x in range(nx1):
            px2[u, x, f[u, x]] = 1.0
    beta = 0.3 * rng.random()
    px2 = (1 - beta) * px2 + beta / nx2
    p = pv[:, None, None, None] * px1[:, None, :, None] * pux.transpose(0, 1, 2)[:, :, :, None] * px2[None]
    return p / p.sum()


def rand_simplex(rng, shape):
    a = rng.exponential(size=shape)
    if rng.random() < 0.5:                       # sometimes sparse
        a *= (rng.random(shape) > 0.4)
        if a.sum() == 0:
            a.flat[0] = 1.0
    return a / a.sum()


# ---------------------------------------------------------------- Lean transcription
def lean_terms(p):
    """p over axes 0:Q 1:U0 2:U1p 3:U2c 4:U2p 5:X1 6:X2 7:Y1 8:Y2 (Lean tuple order)."""
    Q, U0, U1p, U2c, U2p, X1, X2, Y1, Y2 = range(9)
    t = {}
    t['bin2c'] = cmi(p, [U2c], [X1], [U0, Q])
    t['bin2p'] = cmi(p, [U2p], [X1], [U0, U2c, Q])
    t['bin12p'] = cmi(p, [U1p], [U2p], [U0, X1, U2c, Q])
    t['bin2cp'] = cmi(p, [U2c, U2p], [X1], [U0, Q])
    t['bin12cp'] = cmi(p, [U1p], [U2c, U2p], [U0, X1, Q])
    t['pen1'] = cmi(p, [X1, U1p], [U2c], [U0, Q])
    t['c6'] = cmi(p, [X1, U1p], [Y1], [U0, U2c, Q]) + t['pen1']
    t['c7'] = cmi(p, [X1, U1p, U2c], [Y1], [U0, Q]) + t['pen1']
    t['c8'] = cmi(p, [U0, X1, U1p, U2c], [Y1], [Q]) + t['pen1']
    t['c9'] = cmi(p, [U2p], [Y2], [U0, U2c, Q])
    t['c10'] = cmi(p, [U2c, U2p], [Y2], [U0, Q])
    t['c11'] = cmi(p, [U0, U2c, U2p], [Y2], [Q])
    return t


def lean_lp(t):
    # variables r1c r1p r2c r2p rp1p rp2c rp2p
    A, b = [], []
    def le(c, r): A.append(c); b.append(r)
    def ge(c, r): A.append([-x for x in c]); b.append(-r)
    ge([0, 0, 0, 0, 0, 1, 0], t['bin2c'])
    ge([0, 0, 0, 0, 0, 0, 1], t['bin2p'])
    ge([0, 0, 0, 0, 1, 1, 0], t['pen1'])
    ge([0, 0, 0, 0, 1, 0, 1], t['bin2p'] + t['bin12p'])
    ge([0, 0, 0, 0, 1, 1, 1], t['bin2cp'] + t['bin12cp'])
    le([0, 1, 0, 0, 1, 0, 0], t['c6'])
    le([0, 1, 1, 0, 1, 1, 0], t['c7'])
    le([1, 1, 1, 0, 1, 1, 0], t['c8'])
    le([0, 0, 0, 1, 0, 0, 1], t['c9'])
    le([0, 0, 1, 1, 0, 1, 1], t['c10'])
    le([1, 0, 1, 1, 0, 1, 1], t['c11'])
    return np.array(A, float), np.array(b, float)


def lean_support(t, lam):
    A, b = lean_lp(t)
    c = -np.array([lam, lam, 1 - lam, 1 - lam, 0, 0, 0])
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)] * 7, method='highs')
    return -res.fun if res.status == 0 else -np.inf


def poly_support(cons, lam):
    A = np.array([[a1, a2] for a1, a2, _ in cons], float)
    b = np.array([c for _, _, c in cons], float)
    res = linprog(-np.array([lam, 1 - lam]), A_ub=A, b_ub=b,
                  bounds=[(0, None)] * 2, method='highs')
    return -res.fun if res.status == 0 else -np.inf


# ---------------------------------------------------------------- channels
def rand_z_channel(rng, nx1, nx2, ny1, ny2):
    """W[x1,x2,y1,y2] = W1(y1|x1) * W2(y2|x1,x2,y1): Y1-marginal free of x2."""
    W1 = rng.exponential(size=(nx1, ny1))
    if rng.random() < 0.3:
        W1 *= (rng.random(W1.shape) > 0.5); W1[:, 0] += 1e-3
    W1 /= W1.sum(axis=1, keepdims=True)
    W2 = rng.exponential(size=(nx1, nx2, ny1, ny2))
    W2 /= W2.sum(axis=3, keepdims=True)
    return W1[:, None, :, None] * W2


def rand_zstar_channel(rng, na, nb, ny1p, nx2, ny2):
    """X1 = (a,b) -> index a*nb+b.  Y1 = (a, Y1') with Y1' ~ W1p(.|x1); Y2 ~ W2(.|a,x2).
    Y1 index = a*ny1p + y1'.  Returns W[x1,x2,y1,y2], amap[x1]."""
    nx1 = na * nb
    W1p = rng.exponential(size=(nx1, ny1p)); W1p /= W1p.sum(axis=1, keepdims=True)
    W2 = rng.exponential(size=(na, nx2, ny2)); W2 /= W2.sum(axis=2, keepdims=True)
    W = np.zeros((nx1, nx2, na * ny1p, ny2))
    amap = np.array([x // nb for x in range(nx1)])
    for x1 in range(nx1):
        a = amap[x1]
        for yp in range(ny1p):
            W[x1, :, a * ny1p + yp, :] = W1p[x1, yp] * W2[a]
    return W, amap


def joint4(p, W):
    """p over (V,U,X1,X2) -> joint over (V,U,X1,X2,Y1,Y2)."""
    return p[:, :, :, :, None, None] * W[None, None]


V_, U_, X1_, X2_, Y1_, Y2_ = range(6)


def pent_in(J):
    AX = cmi(J, [U_], [Y2_], [V_]) - cmi(J, [U_], [X1_], [V_])
    T = cmi(J, [X1_], [Y1_], [])
    S = cmi(J, [X1_], [Y1_], [V_]) + cmi(J, [V_], [Y2_], []) + AX
    return [(0, 1, AX), (1, 0, T), (1, 1, S)]


def pent_out(J):
    AY = cmi(J, [U_], [Y2_], [V_]) - cmi(J, [U_], [Y1_], [V_])
    T = cmi(J, [X1_], [Y1_], [])
    S = cmi(J, [X1_], [Y1_], [V_]) + cmi(J, [V_], [Y2_], []) + AY
    return [(0, 1, AY), (1, 0, T), (1, 1, S)]


def rect(J):
    AX = cmi(J, [U_], [Y2_], [V_]) - cmi(J, [U_], [X1_], [V_])
    R1 = cmi(J, [X1_], [Y1_], [V_]) + min(cmi(J, [V_], [Y1_], []), cmi(J, [V_], [Y2_], []))
    return [(0, 1, AX), (1, 0, R1)]


def nonempty(supp_fn):
    """True if the polytope (given by its support function) has a point with R1+R2 > 1e-6."""
    v = supp_fn(0.5)
    return np.isfinite(v) and v > 1e-6


# ---------------------------------------------------------------- tests
def Z1(rng, trials=80):
    worst, ne = -np.inf, 0
    for _ in range(trials):
        kQ = rng.integers(1, 3)
        k0, k1, kc, k2 = rng.integers(1, 4, size=4)
        nx1, nx2, ny1, ny2 = rng.integers(2, 4, size=4)
        W = rand_z_channel(rng, nx1, nx2, ny1, ny2)
        paux = rand_joint(rng, kQ * k0, k1 * kc * k2, nx1, nx2).reshape(kQ, k0, k1, kc, k2, nx1, nx2)
        p = paux[..., None, None] * W[None, None, None, None, None]
        t = lean_terms(p)
        # P_in with V = (Q,U0), U = (U2c,U2p): reshape to (V,U,X1,X2,Y1,Y2)
        J = p.sum(axis=2)                                  # drop U1p
        J = J.reshape(kQ * k0, kc * k2, nx1, nx2, ny1, ny2)
        cons = pent_in(J)
        ne += nonempty(lambda l: lean_support(t, l))
        for lam in LAMS:
            worst = max(worst, lean_support(t, lam) - poly_support(cons, lam))
    print(f"Z1 frozen <= P_in: {ne}/{trials} Lean polytopes non-trivial; "
          f"max[Lean support - P_in support] = {worst:.2e} (expect <= 0)")
    return worst <= 1e-7


def Z2(rng, trials=80):
    worst, ne = 0.0, 0
    for _ in range(trials):
        kv, ku = rng.integers(1, 4, size=2)
        nx1, nx2, ny1, ny2 = rng.integers(2, 4, size=4)
        W = rand_z_channel(rng, nx1, nx2, ny1, ny2)
        p4 = rand_joint(rng, kv, ku, nx1, nx2)
        paux = np.zeros((1, kv, 1, 1, ku, nx1, nx2))
        paux[0, :, 0, 0, :, :, :] = p4
        t = lean_terms(paux[..., None, None] * W[None, None, None, None, None])
        cons = pent_in(joint4(p4, W))
        ne += nonempty(lambda l: poly_support(cons, l))
        for lam in LAMS:
            a, b = lean_support(t, lam), poly_support(cons, lam)
            if np.isinf(a) and np.isinf(b):
                continue
            worst = max(worst, abs(a - b))
    print(f"Z2 embedding: {ne}/{trials} P_in non-trivial; max |Lean(U0=V,U2p=U) - P_in| support gap = {worst:.2e} (expect 0)")
    return worst <= 1e-7


def to_q(p4, amap, na):
    """q(v,u,x1,x2) = p(v,u,a,x2) p(x1|a)."""
    kv, ku, nx1, nx2 = p4.shape
    pa = np.zeros((kv, ku, na, nx2))
    for x1 in range(nx1):
        pa[:, :, amap[x1]] += p4[:, :, x1]
    px1 = p4.sum(axis=(0, 1, 3))
    pA = np.array([px1[amap == a].sum() for a in range(na)])
    q = np.zeros_like(p4)
    for x1 in range(nx1):
        a = amap[x1]
        if pA[a] > 0:
            q[:, :, x1] = pa[:, :, a] * px1[x1] / pA[a]
    return q


def Z3(rng, trials=80):
    worst, ne, strict = -np.inf, 0, 0
    for _ in range(trials):
        na, nb, ny1p, nx2, ny2 = rng.integers(2, 4, size=5)
        W, amap = rand_zstar_channel(rng, na, nb, ny1p, nx2, ny2)
        kv, ku = rng.integers(1, 4, size=2)
        p4 = rand_joint(rng, kv, ku, na * nb, nx2)
        q4 = to_q(p4, amap, na)
        co, ci = pent_out(joint4(p4, W)), pent_in(joint4(q4, W))
        ne += nonempty(lambda l: poly_support(co, l))
        strict += max(poly_support(ci, l) - poly_support(co, l) for l in LAMS) > 1e-6
        for lam in LAMS:
            worst = max(worst, poly_support(co, lam) - poly_support(ci, lam))
    print(f"Z3 Z*: {ne}/{trials} P_out(p) non-trivial, {strict} with P_in(q) strictly larger; max[P_out(p) - P_in(q)] support = {worst:.2e} (expect <= 0)")
    return worst <= 1e-7


def Z4(rng, trials=80):
    worst, ne = -np.inf, 0
    for _ in range(trials):
        na, nb, ny1p, nx2, ny2 = rng.integers(2, 4, size=5)
        W, amap = rand_zstar_channel(rng, na, nb, ny1p, nx2, ny2)
        kv, ku = rng.integers(1, 4, size=2)
        q4 = to_q(rand_joint(rng, kv, ku, na * nb, nx2), amap, na)
        Jq = joint4(q4, W)
        Jt = joint4(q4.reshape(1, kv * ku, na * nb, nx2), W)      # V const, U' = (V,U)
        J0 = joint4(q4.sum(axis=(0, 1)).reshape(1, 1, na * nb, nx2), W)  # V, U const
        rs = [rect(Jq), rect(Jt), rect(J0)]
        ci = pent_in(Jq)
        ne += nonempty(lambda l: poly_support(ci, l))
        for lam in LAMS:
            worst = max(worst, poly_support(ci, lam) - max(poly_support(r, lam) for r in rs))
    print(f"Z4 Lemma B: {ne}/{trials} P_in(q) non-trivial; max[P_in(q) - conv(rects)] support = {worst:.2e} (expect <= 0)")
    return worst <= 1e-7


def Z5(rng, trials=80):
    worst, ne, strict = -np.inf, 0, 0
    for _ in range(trials):
        nx1, nx2, ny1, ny2 = rng.integers(2, 4, size=4)
        W = rand_z_channel(rng, nx1, nx2, ny1, ny2)
        kv, ku = rng.integers(1, 4, size=2)
        J = joint4(rand_joint(rng, kv, ku, nx1, nx2), W)
        ci, co = pent_in(J), pent_out(J)
        ne += nonempty(lambda l: poly_support(ci, l))
        strict += max(poly_support(co, l) - poly_support(ci, l) for l in LAMS) > 1e-6
        for lam in LAMS:
            worst = max(worst, poly_support(ci, lam) - poly_support(co, lam))
    print(f"Z5 P_in(p) <= P_out(p): {ne}/{trials} P_in non-trivial, {strict} strict; max[P_in - P_out] support = {worst:.2e} (expect <= 0)")
    return worst <= 1e-7


if __name__ == '__main__':
    rng = np.random.default_rng(20261201)
    res = dict(Z1=Z1(rng), Z2=Z2(rng), Z3=Z3(rng), Z4=Z4(rng), Z5=Z5(rng))
    print("ALL PASS" if all(res.values()) else f"FAILURES: {res}")
