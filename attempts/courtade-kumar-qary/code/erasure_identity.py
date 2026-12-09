"""Erasure-mixture identity for the q-ary Courtade-Kumar problem (attempt 2026-12-08).

Resampling noise T_rho on [q]^n = keep each coordinate w.p. rho (pattern E), else redraw uniformly.
Identity (exact):  I(f(X);Y) = sum_S w_S I(f(X);X_S) - I(E;Y | f(X)),  w_S = rho^|S| (1-rho)^(n-|S|).
Set form (n=2):    D(P_{Y|A}||U) = rho ln(1/p) - s I_A(X1;X2) - I(E;Y|A),  s = rho(1-rho).

Modes (double precision, seeds fixed; evidence, not certificates):
  quant q n N   : identity check on N random f:[q]^n->[q] (+ structured), and the single-erasure
                  bound  B2(f) = sum_S w_S I(f;X_S) - sum_i I(E_i;Y|f)  versus the dictator value C.
  exh32         : exhaustive f:[3]^2->[3] (f(0,0)=0), max of B2(f)-C at 5 noise levels.
  sets N        : set-level identity on random subsets / staircases of [q1]x[q2]; slack of SSCI,
                  of the exact reformulation, of (L2) [E1,E2 separately, full Y] and
                  (L) [E1,E2 separately, own coordinate only].
Run from this directory:  python3 erasure_identity.py quant 3 2 400 ; python3 erasure_identity.py exh32 ;
                          python3 erasure_identity.py sets 20000
"""
import itertools
import sys

import numpy as np


def H(p):
    p = np.asarray(p, float).ravel()
    p = p[p > 0]
    return float(-(p * np.log(p)).sum())


def channel_out(Px, q, n, E):
    P = Px.copy()
    for i in range(n):
        if not E[i]:
            P = np.repeat(P.mean(axis=i, keepdims=True), q, axis=i)
    return P


def quantities(f, q, n, r):
    X = list(itertools.product(range(q), repeat=n))
    pz = np.zeros(q)
    laws = [np.zeros((q,) * n) for _ in range(q)]
    for x in X:
        laws[f[x]][x] += 1
        pz[f[x]] += 1
    pz /= q ** n
    Es = list(itertools.product([0, 1], repeat=n))
    w = {E: float(np.prod([r if e else 1 - r for e in E])) for E in Es}
    IEY = 0.0
    IEiY = 0.0
    Pys = []
    for z in range(q):
        if pz[z] == 0:
            continue
        Px = laws[z] / laws[z].sum()
        outs = {E: channel_out(Px, q, n, E) for E in Es}
        Py = sum(w[E] * outs[E] for E in Es)
        Pys.append((pz[z], Py))
        IEY += pz[z] * (H(Py) - sum(w[E] * H(outs[E]) for E in Es))
        for i in range(n):
            Pk = sum(w[E] * outs[E] for E in Es if E[i]) / r
            Pf = sum(w[E] * outs[E] for E in Es if not E[i]) / (1 - r)
            IEiY += pz[z] * (H(Py) - r * H(Pk) - (1 - r) * H(Pf))
    Hf = H(pz)
    joint = np.stack([laws[z] / q ** n for z in range(q)])
    ES = 0.0
    for E in Es:
        if sum(E) == 0:
            continue
        axes = tuple(1 + i for i in range(n) if not E[i])
        m = joint.sum(axis=axes) if axes else joint
        ES += w[E] * (Hf + H(m.sum(0)) - H(m))
    Ptot = sum(a * b for a, b in Pys)
    I = H(Ptot) - sum(a * H(b) for a, b in Pys)
    return dict(I=I, ES=ES, IEY=IEY, IEiY=IEiY, Hf=Hf)


def mode_quant(q, n, N):
    rng = np.random.default_rng(5)
    X = list(itertools.product(range(q), repeat=n))
    for r in [0.1, 0.5, 0.9]:
        C = quantities({x: x[0] for x in X}, q, n, r)["I"]
        err = 0.0
        w2 = -1e9
        for t in range(N):
            if t % 2:
                vals = rng.integers(0, q, len(X))
            else:
                vals = np.array([min(q - 1, sum(x) * q // (n * (q - 1) + 1)) if rng.random() < .5
                                 else rng.integers(0, q) for x in X])
            d = quantities({x: int(v) for x, v in zip(X, vals)}, q, n, r)
            err = max(err, abs(d["I"] - (d["ES"] - d["IEY"])))
            w2 = max(w2, d["ES"] - d["IEiY"] - C)
        print(f"rho={r} C={C:.6f} max|identity error|={err:.2e} max[B2(f)-C]={w2:.3e}")


def mode_exh32():
    q, n = 3, 2
    X = list(itertools.product(range(q), repeat=n))
    for r in [0.05, 0.3, 0.6, 0.9, 0.99]:
        C = quantities({x: x[0] for x in X}, q, n, r)["I"]
        best, arg = -1e9, None
        for vals in itertools.product(range(q), repeat=len(X)):
            if vals[0] != 0:
                continue
            d = quantities(dict(zip(X, vals)), q, n, r)
            g = d["ES"] - d["IEiY"] - C
            if g > best:
                best, arg = g, vals
        print(f"rho={r} max[B2(f)-C]={best:.3e} at f={arg}")


def setgap(A, r):
    q1, q2 = A.shape
    p = A.mean()
    P = A / A.sum()
    rows, cols = P.sum(1), P.sum(0)
    K = {(1, 1): P, (1, 0): np.outer(rows, np.ones(q2) / q2),
         (0, 1): np.outer(np.ones(q1) / q1, cols), (0, 0): np.ones((q1, q2)) / (q1 * q2)}
    w = {(1, 1): r * r, (1, 0): r * (1 - r), (0, 1): r * (1 - r), (0, 0): (1 - r) ** 2}
    Py = sum(w[e] * K[e] for e in K)
    IEY = H(Py) - sum(w[e] * H(K[e]) for e in K)
    Pk1 = (w[1, 1] * K[1, 1] + w[1, 0] * K[1, 0]) / r
    Pf1 = (w[0, 1] * K[0, 1] + w[0, 0] * K[0, 0]) / (1 - r)
    Pk2 = (w[1, 1] * K[1, 1] + w[0, 1] * K[0, 1]) / r
    Pf2 = (w[1, 0] * K[1, 0] + w[0, 0] * K[0, 0]) / (1 - r)
    IE1 = H(Py) - r * H(Pk1) - (1 - r) * H(Pf1)
    IE2 = H(Py) - r * H(Pk2) - (1 - r) * H(Pf2)
    L1 = H(Py.sum(1)) - r * H(Pk1.sum(1)) - (1 - r) * H(Pf1.sum(1))
    L2 = H(Py.sum(0)) - r * H(Pk2.sum(0)) - (1 - r) * H(Pf2.sum(0))
    IX = H(rows) + H(cols) - H(P)
    s = r * (1 - r)
    a = r + (1 - r) * p
    delta = H([r, 1 - r]) - a * H([r / a, 1 - r / a])  # I(E1;Y1) for a one-coordinate cylinder
    Dres = np.log(q1 * q2) - H(Py)
    Gp = np.log(1 - r) + (r + (1 - r) * p) * np.log(1 + r / ((1 - r) * p))  # comparator / p
    return (Gp - Dres, s * IX + IEY - delta, s * IX + IE1 + IE2 - delta, s * IX + L1 + L2 - delta)


def mode_sets(N):
    rng = np.random.default_rng(11)
    worst = [1e9] * 4
    ex = [None] * 4
    iderr = 0.0
    for _ in range(N):
        q1, q2 = rng.integers(2, 9), rng.integers(2, 9)
        r = float(rng.choice([1e-3, 0.01, 0.05, 0.1, 0.3, 0.5, 0.7, 0.9, 0.97, 0.995, 0.999]))
        m = rng.integers(0, 3)
        if m == 0:
            A = rng.random((q1, q2)) < rng.random()
        else:
            h = np.sort(rng.integers(0, q2 + 1, q1))[::-1]
            if m == 2:
                h = np.sort(rng.choice([0, rng.integers(0, q2 + 1), rng.integers(0, q2 + 1), q2], q1))[::-1]
            A = np.arange(q2)[None, :] < h[:, None]
        if A.sum() == 0 or (A == A[0:1, :]).all() or (A == A[:, 0:1]).all():
            continue  # empty or one-coordinate cylinder
        g = setgap(A, r)
        iderr = max(iderr, abs(g[0] - g[1]))
        for k in range(4):
            if g[k] < worst[k]:
                worst[k], ex[k] = g[k], (r, A.astype(int).tolist())
    names = ["SSCI slack", "exact reformulation slack", "(L2) slack", "(L) slack"]
    print(f"max |SSCI slack - reformulation slack| = {iderr:.2e}")
    for k in range(4):
        print(f"min {names[k]} over non-cylinders: {worst[k]:.3e}  at rho,A = {ex[k]}")


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "quant":
        mode_quant(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif mode == "exh32":
        mode_exh32()
    elif mode == "sets":
        mode_sets(int(sys.argv[2]))
