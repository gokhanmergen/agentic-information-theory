#!/usr/bin/env python3
"""Three messages vs two messages in Kaspi two-way lossy source coding (binary, Hamming).

Instance: P = [[4,9],[8,4]]/25 on {0,1}^2, d1 = d2 = Hamming, penalty lam = (3,3).
Penalized q-message sum-rate (Ma-Ishwar likelihood representation):
    Phi^(q) = C_P - 4 * G^(q)(1/2,1/2),
with G^(q) the q-fold alternating upper concave envelope of
    F(t,s) = B(t,s) - lam1*L1(t,s) - lam2*L2(t,s),   a=(t,1-t), b=(s,1-s),
    u_xy = P_xy a_x b_y,  B = sum_u [H(X|Y)+H(Y|X)] unnormalised,
    L1 = sum_y min_xhat sum_x u_xy d1(x,xhat),  L2 = sum_x min_yhat sum_y u_xy d2(y,yhat).

Part A (achievability, 3 messages 1->2->1): extract an explicit 3-message split tree from
  a grid computation and evaluate it in 60-digit decimal arithmetic; independently recompute
  the Kaspi sum-rate I(X;U1|Y)+I(Y;U2|X,U1)+I(X;U3|Y,U1,U2) + lam.E[d] from the induced kernels.
Part B (converse, 2 messages, both orders): dual certificate
    G^(2)_{1st=T1}(s0) = conc_a conc_b F (s0) <= c
  verified by checking  F(t,s) - m'(t)(s-1/2) - m(t-1/2) <= c  on [0,1]^2 by interval
  branch-and-bound (m' piecewise constant on t-cells).  Likewise for the other order with
  roles of t and s exchanged.  Interval bounds are outward-safe for the exact real function
  up to floating-point rounding, which we cover by an absolute slack of 1e-9.
Exit status 0 iff Phi^(3)_upper < min(Phi^(2)_{12,lower}, Phi^(2)_{21,lower}).
"""
import sys, math
import numpy as np
from decimal import Decimal as Dm, getcontext
getcontext().prec = 60

P = np.array([[4, 9], [8, 4]], float) / 25.0
LAM = (3.0, 3.0)
LOG2E = 1.0 / math.log(2.0)

def xlogx(z):
    z = np.asarray(z, float); out = np.zeros_like(z); m = z > 0
    out[m] = z[m] * np.log2(z[m]); return out

def F_pts(t, s, P=P, lam=LAM):
    t = np.asarray(t, float); s = np.asarray(s, float)
    a = [t, 1 - t]; b = [s, 1 - s]
    u = [[P[x, y] * a[x] * b[y] for y in range(2)] for x in range(2)]
    col = [u[0][y] + u[1][y] for y in range(2)]
    row = [u[x][0] + u[x][1] for x in range(2)]
    B = -2 * sum(xlogx(u[x][y]) for x in range(2) for y in range(2)) \
        + sum(xlogx(c) for c in col) + sum(xlogx(r) for r in row)
    L1 = sum(np.minimum(u[0][y], u[1][y]) for y in range(2))
    L2 = sum(np.minimum(u[x][0], u[x][1]) for x in range(2))
    return B - lam[0] * L1 - lam[1] * L2

def hull_idx(xs, ys):
    H = []
    for i in range(len(xs)):
        while len(H) >= 2:
            i1, i2 = H[-2], H[-1]
            if (ys[i2] - ys[i1]) * (xs[i] - xs[i1]) <= (ys[i] - ys[i1]) * (xs[i2] - xs[i1]): H.pop()
            else: break
        H.append(i)
    return H

def env(xs, ys):
    H = hull_idx(xs, ys); return np.interp(xs, xs[H], ys[H])

def split_at(xs, ys, x0):
    """Return (xL, xR, slope) of the upper-hull segment containing x0."""
    H = hull_idx(xs, ys); hx = xs[H]
    k = np.searchsorted(hx, x0)
    if k < len(hx) and abs(hx[k] - x0) < 1e-15:
        # x0 is a hull vertex; slope = average of neighbours (any subgradient works)
        kl, kr = max(k - 1, 0), min(k + 1, len(hx) - 1)
        sl = (ys[H[kr]] - ys[H[kl]]) / (hx[kr] - hx[kl]) if kr > kl else 0.0
        return x0, x0, sl
    iL, iR = H[k - 1], H[k]
    return xs[iL], xs[iR], (ys[iR] - ys[iL]) / (xs[iR] - xs[iL])

C_P = float(-(xlogx(P).sum() - xlogx(P.sum(0)).sum()) - (xlogx(P).sum() - xlogx(P.sum(1)).sum()))

# ---------------------------------------------------------------- Part A
def part_A(N=801):
    xs = np.linspace(0, 1, N)
    T, S = np.meshgrid(xs, xs, indexing="ij")
    F = F_pts(T, S)
    A1 = np.stack([env(xs, F[:, j]) for j in range(N)], 1)        # conc_a F (last msg T1)
    A2 = np.stack([env(xs, A1[i, :]) for i in range(N)], 0)       # conc_b (msg 2, T2)
    # root split in a (msg 1, T1) at s0=(1/2,1/2)
    j0 = (N - 1) // 2
    leaves = []
    tL, tR, _ = split_at(xs, A2[:, j0], 0.5)
    for t1, w1 in ((tL, (tR - 0.5) / (tR - tL)), (tR, (0.5 - tL) / (tR - tL))) if tR > tL else ((0.5, 1.0),):
        i1 = int(round(t1 * (N - 1)))
        sL, sR, _ = split_at(xs, A1[i1, :], 0.5)
        for s2, w2 in ((sL, (sR - 0.5) / (sR - sL)), (sR, (0.5 - sL) / (sR - sL))) if sR > sL else ((0.5, 1.0),):
            j2 = int(round(s2 * (N - 1)))
            uL, uR, _ = split_at(xs, F[:, j2], t1)
            for t3, w3 in ((uL, (uR - t1) / (uR - uL)), (uR, (t1 - uL) / (uR - uL))) if uR > uL else ((t1, 1.0),):
                leaves.append((w1 * w2 * w3, t3, s2, (t1, s2)))
    LN2 = Dm(2).ln()
    xl = lambda z: z * z.ln() / LN2 if z > 0 else Dm(0)
    W = [[Dm(4), Dm(9)], [Dm(8), Dm(4)]]
    Pm = [[W[x][y] / 25 for y in range(2)] for x in range(2)]
    def Fmp(t, s):
        t = Dm(repr(float(t))); s = Dm(repr(float(s))); a = [t, 1 - t]; b = [s, 1 - s]
        u = [[Pm[x][y] * a[x] * b[y] for y in range(2)] for x in range(2)]
        col = [u[0][y] + u[1][y] for y in range(2)]; row = [u[x][0] + u[x][1] for x in range(2)]
        Bv = -2 * sum(xl(u[x][y]) for x in range(2) for y in range(2)) + sum(xl(c) for c in col) + sum(xl(r) for r in row)
        return Bv - 3 * sum(min(u[0][y], u[1][y]) for y in range(2)) - 3 * sum(min(u[x][0], u[x][1]) for x in range(2))
    G3 = sum(Dm(repr(float(w))) * Fmp(t, s) for (w, t, s, _) in leaves)
    CPm = -(sum(xl(Pm[x][y]) for x in range(2) for y in range(2)) - sum(xl(Pm[0][y] + Pm[1][y]) for y in range(2))) \
          - (sum(xl(Pm[x][y]) for x in range(2) for y in range(2)) - sum(xl(Pm[x][0] + Pm[x][1]) for x in range(2)))
    Phi3 = CPm - 4 * G3
    return Phi3, leaves, float(4 * A2[:, j0].max() if False else 0)

def kaspi_check(leaves):
    """Recompute rate+lam*dist of the tree directly from conditional probabilities of messages.
    Leaf weight w at likelihood (t,s): Pr(leaf, x, y) = 4 * w * P_xy a_x b_y.  The protocol is
    valid iff Pr(path | x, y) factorises as alpha(x)beta(y) along the tree, which holds by
    construction; we verify sum_leaves Pr(leaf|x,y) = 1 for every (x,y) and recompute the
    sum-rate H(X|Y)+H(Y|X)-H(X|Y,T)-H(Y|X,T) and distortions."""
    joint = []
    for (w, t, s, _) in leaves:
        a = [t, 1 - t]; b = [s, 1 - s]
        joint.append(np.array([[4 * w * P[x, y] * a[x] * b[y] for y in range(2)] for x in range(2)]))
    tot = sum(joint)
    assert np.allclose(tot, P, atol=1e-12), tot
    # explicit Kaspi auxiliaries: path (m1, m2, m3) = (t1, s2, t3); check Markov chains and rates
    from collections import defaultdict
    pj = defaultdict(float)
    for (w, t, s, par), J in zip(leaves, joint):
        for x in range(2):
            for y in range(2):
                pj[(x, y, par[0], par[1], t)] += J[x, y]
    def H(keyf):
        acc = defaultdict(float)
        for k, v in pj.items(): acc[keyf(k)] += v
        return -sum(v * math.log2(v) for v in acc.values() if v > 0)
    def CMI(A, B, C):  # I(A;B|C), each a tuple of coordinate indices
        g = lambda idx: (lambda k: tuple(k[i] for i in idx))
        return H(g(A + C)) + H(g(B + C)) - H(g(A + B + C)) - H(g(C))
    X, Y, M1, M2, M3 = (0,), (1,), (2,), (3,), (4,)
    markov = [CMI(Y, M1, X), CMI(X, M2, Y + M1), CMI(Y, M3, X + M1 + M2)]
    assert max(abs(v) for v in markov) < 1e-9, markov
    kaspi_rate = CMI(X, M1, Y) + CMI(Y, M2, X + M1) + CMI(X, M3, Y + M1 + M2)
    print(f"   Markov-chain residuals (must be 0): {[f'{v:.1e}' for v in markov]};  Kaspi sum-rate = {kaspi_rate:.9f}")
    HXgYT = HYgXT = D1 = D2 = 0.0
    for J in joint:
        HXgYT += -(xlogx(J).sum() - xlogx(J.sum(0)).sum()); HYgXT += -(xlogx(J).sum() - xlogx(J.sum(1)).sum())
        D1 += sum(min(J[0, y], J[1, y]) for y in range(2)); D2 += sum(min(J[x, 0], J[x, 1]) for x in range(2))
    rate = C_P - HXgYT - HYgXT
    return rate, D1, D2

# ---------------------------------------------------------------- Part B
def phi_up(lo, hi):            # upper bound of -z log2 z on [lo,hi] (concave)
    z = np.clip(1 / math.e, lo, hi); return -xlogx(z)
def psi_up(lo, hi):            # upper bound of z log2 z on [lo,hi] (convex)
    return np.maximum(xlogx(lo), xlogx(hi))

def F_upper(t0, t1, s0, s1):
    """Interval upper bound of F on boxes [t0,t1]x[s0,s1] (vectorised)."""
    alo = [t0, 1 - t1]; ahi = [t1, 1 - t0]; blo = [s0, 1 - s1]; bhi = [s1, 1 - s0]
    ulo = [[P[x, y] * alo[x] * blo[y] for y in range(2)] for x in range(2)]
    uhi = [[P[x, y] * ahi[x] * bhi[y] for y in range(2)] for x in range(2)]
    Bup = 0
    for x in range(2):
        for y in range(2):
            Bup = Bup + 2 * phi_up(ulo[x][y], uhi[x][y])
    for y in range(2):   # col_y = b_y (P0y t + P1y (1-t)), monotone in t: take corner range
        m_lo = np.minimum(P[0, y] * t0 + P[1, y] * (1 - t0), P[0, y] * t1 + P[1, y] * (1 - t1))
        m_hi = np.maximum(P[0, y] * t0 + P[1, y] * (1 - t0), P[0, y] * t1 + P[1, y] * (1 - t1))
        Bup = Bup + psi_up(blo[y] * m_lo, bhi[y] * m_hi)
    for x in range(2):
        m_lo = np.minimum(P[x, 0] * s0 + P[x, 1] * (1 - s0), P[x, 0] * s1 + P[x, 1] * (1 - s1))
        m_hi = np.maximum(P[x, 0] * s0 + P[x, 1] * (1 - s0), P[x, 0] * s1 + P[x, 1] * (1 - s1))
        Bup = Bup + psi_up(alo[x] * m_lo, ahi[x] * m_hi)
    L1lo = sum(np.minimum(ulo[0][y], ulo[1][y]) for y in range(2))
    L2lo = sum(np.minimum(ulo[x][0], ulo[x][1]) for x in range(2))
    return Bup - LAM[0] * L1lo - LAM[1] * L2lo

def certify(order, c, Na=2000, Nfine=4001, maxdepth=40):
    """order='12': bound conc_t conc_s F(1/2,1/2) <= c (outer split in t = terminal 1).
       order='21': bound conc_s conc_t F(1/2,1/2) <= c, done by swapping coordinates."""
    swap = order == '21'
    Fx = (lambda t, s: F_pts(s, t)) if swap else F_pts           # Fx(outer, inner)
    Fup = (lambda o0, o1, i0, i1: F_upper(i0, i1, o0, o1)) if swap else F_upper
    xs = np.linspace(0, 1, Nfine)
    # outer slope m from hull of g(o) = conc_inner F(o, .)(1/2)
    og = np.linspace(0, 1, 2001)
    g = np.array([env(xs, Fx(o, xs))[(Nfine - 1) // 2] for o in og])
    _, _, m = split_at(og, g, 0.5)
    edges = np.linspace(0, 1, Na + 1)
    mids = 0.5 * (edges[:-1] + edges[1:])
    mp_ = np.array([split_at(xs, Fx(o, xs), 0.5)[2] for o in mids])
    # boxes: (o0,o1,i0,i1,slope_inner)
    o0 = edges[:-1].copy(); o1 = edges[1:].copy(); i0 = np.zeros(Na); i1 = np.ones(Na); sl = mp_.copy()
    nboxes = 0
    for depth in range(maxdepth + 1):
        lin = np.maximum(-sl * (i0 - 0.5), -sl * (i1 - 0.5)) + np.maximum(-m * (o0 - 0.5), -m * (o1 - 0.5))
        ub = Fup(o0, o1, i0, i1) + lin + 1e-9
        bad = ub > c
        nboxes += len(o0)
        if not bad.any():
            return True, nboxes, m
        o0, o1, i0, i1, sl = o0[bad], o1[bad], i0[bad], i1[bad], sl[bad]
        if depth == maxdepth:
            return False, nboxes, (o0[:5], i0[:5], ub[bad][:5])
        # split longer side (outer side measured relative to cell width so both shrink)
        wo = o1 - o0; wi = i1 - i0
        so = wo >= wi
        om = 0.5 * (o0 + o1); im = 0.5 * (i0 + i1)
        o0n = np.concatenate([np.where(so, o0, o0), np.where(so, om, o0)])
        o1n = np.concatenate([np.where(so, om, o1), np.where(so, o1, o1)])
        i0n = np.concatenate([np.where(so, i0, i0), np.where(so, i0, im)])
        i1n = np.concatenate([np.where(so, i1, im), np.where(so, i1, i1)])
        o0, o1, i0, i1, sl = o0n, o1n, i0n, i1n, np.concatenate([sl, sl])
    return False, nboxes, None

if __name__ == "__main__":
    Phi3, leaves, _ = part_A()
    print("C_P =", C_P)
    print("Part A: explicit 3-message tree (1->2->1), leaves (weight, t, s):")
    for w, t, s, _ in leaves: print(f"   w={w:.6f}  t={t:.6f}  s={s:.6f}")
    rate, D1, D2 = kaspi_check(leaves)
    print(f"   Phi^(3) <= {float(Phi3):.12f}   [direct: rate={rate:.9f}, D1={D1:.9f}, D2={D2:.9f}, "
          f"rate+3D1+3D2={rate + 3 * D1 + 3 * D2:.9f}]")
    MARGIN = float(sys.argv[1]) if len(sys.argv) > 1 else 0.008
    target_phi2 = float(Phi3) + MARGIN          # we certify Phi^(2) >= Phi^(3) + MARGIN
    c = (C_P - target_phi2) / 4.0
    ok_all = True
    for order in ('12', '21'):
        ok, nb, info = certify(order, c)
        print(f"Part B order {order}: certify G^(2) <= {c:.9f}  (i.e. Phi^(2) >= {target_phi2:.9f}): "
              f"{'OK' if ok else 'FAILED'}  boxes={nb}  outer slope={info if ok else info}")
        ok_all &= ok
    print("RESULT:", "Phi^(3) < min_order Phi^(2) certified" if ok_all else "certificate failed")
    sys.exit(0 if ok_all else 1)
