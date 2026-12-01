#!/usr/bin/env python3
"""Dependence-balance (DB) bound for the BMC with a NON-BINARY adaptive parallel channel:
Lagrangian-dual evaluation with the parallel-channel kernel optimised exactly (convex envelope).

Companion to 2026-11-30-claude-opus-5-5-nonbinary-parallel-channel-dead-end.md.

Setting (Hekstra-Willems 1989; Tandon-Ulukus 2009, Sec. 5): for any map F from conditional
input laws q = p(x1,x2|u) to kernels p(b|x1,x2,y), any finite alphabet for B,
  C_sym <= sup_{p(u,x1,x2)} min{ I(X1;YB|X2U), I(X1;Y|X2), I(X2;YB|X1U), I(X2;Y|X1) }
           s.t. I(X1;X2|U) <= I(X1;X2|Y,B,U).
Pairs are written (x1,x2); q = (q00,q01,q10,q11).  Only the Y=0 pairs 00,01,10 matter for B.

Weak duality (any weights w>=0 summing to 1, tangent points t1,t2 in (0,1), mu>=0):
  bound(F) <= D_F := max_q  G(q, F(q)),
  G = w1 (H(Y|X2)+leak1) + w2 (H(Y|X1)+leak2) + w3 T(t1;P2,q11) + w4 T(t2;P1,q11)
      - mu [ I(X1;X2)_q - I(X1;X2|Y,B)_q ],
  T(t;P,c) = -log2(1-t) P + log2((1-t)/t) c   (tangent plane of the concave P h(c/P)).
The best F for given multipliers is the pointwise minimiser over kernels:
  min_K [w1 leak1 + w2 leak2 + mu I(X1;X2|Y,B)]
    = w1 s1 h(a) + w2 s2 h(c) + (1-q11) * conv(psi)(x),          (exact; Claim 1)
  psi(x) = -w1 (x00+x10) h(x00/(x00+x10)) - w2 (x00+x01) h(x00/(x00+x01)) + mu I_x(X1;X2),
x = normalised (q00,q01,q10), s1 = q00+q10, a = q00/s1, s2 = q00+q01, c = q00/s2, and conv
the lower convex envelope on the 2-simplex.  conv is computed from a lifted ConvexHull of psi
on a simplex grid (grid envelope >= true envelope, i.e. it slightly UNDER-states the kernel
gain), and is always compared with the HW binary family (golden section in p).

Outputs:
  part A: gain of the best kernel over the HW kernel at HW's |U|=3 optimiser, vs nu.
  part B: D_gen vs D_HW (same grid) at many multipliers, including Nelder-Mead minimisation of
          D_gen over all 7 multiplier coordinates from several starts.
Nothing here is interval-rigorous: max over q is a grid max (NQ), the envelope is a grid
envelope (NE).  Usage: python3 nonbinary_parallel_channel_dual.py [NQ=80] [NE=150] [seed=0] [nstart=10] [maxfev=3000]
"""
import sys
import numpy as np
from scipy.spatial import ConvexHull
from scipy.optimize import minimize

NQ = int(sys.argv[1]) if len(sys.argv) > 1 else 80
NE = int(sys.argv[2]) if len(sys.argv) > 2 else 150
SEED = int(sys.argv[3]) if len(sys.argv) > 3 else 0
NSTART = int(sys.argv[4]) if len(sys.argv) > 4 else 10
MAXFEV = int(sys.argv[5]) if len(sys.argv) > 5 else 3000


def hb(x):
    x = np.clip(x, 0, 1)
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.nan_to_num(-x * np.log2(x) - (1 - x) * np.log2(1 - x))


def ent(*ps):
    s = 0
    for p in ps:
        with np.errstate(divide="ignore", invalid="ignore"):
            s = s - np.nan_to_num(p * np.log2(p))
    return s


def sdiv(a, b):
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.where(b > 0, a / np.where(b > 0, b, 1), 0.0)


def simplex_grid(N, d):
    if d == 3:
        return np.array([(i, j, N - i - j) for i in range(N + 1) for j in range(N + 1 - i)], float) / N
    return np.array([(i, j, k, N - i - j - k) for i in range(N + 1) for j in range(N + 1 - i)
                     for k in range(N + 1 - i - j)], float) / N


class QSet:
    """Precomputed per-q quantities for a list of conditional laws q (rows)."""
    def __init__(self, Q):
        self.Q = Q
        q00, q01, q10, q11 = Q.T
        self.m = q00 + q01 + q10
        mm = np.where(self.m > 0, self.m, 1)
        self.y01, self.y10 = q01 / mm, q10 / mm
        self.P1, self.P2, self.q11 = q10 + q11, q01 + q11, q11
        self.HY_X2 = self.P2 * hb(sdiv(q11, self.P2))
        self.HY_X1 = self.P1 * hb(sdiv(q11, self.P1))
        self.s1 = q00 + q10; self.a = sdiv(q00, self.s1)
        self.s2 = q00 + q01; self.c = sdiv(q00, self.s2)
        self.Iq = ent(q00 + q01, self.P1) + ent(q00 + q10, self.P2) - ent(q00, q01, q10, q11)

    def hw_leak(self, w1, w2, idx=slice(None), iters=60):
        """min over the HW binary family {00 -> B~Bern(1-p) ; 01 -> 1 ; 10 -> 0} (convex in p)."""
        s1, a, s2, c = self.s1[idx], self.a[idx], self.s2[idx], self.c[idx]
        f = lambda p: w1 * s1 * (hb(1 - a * (1 - p)) - a * hb(p)) + w2 * s2 * (hb(c * p) - c * hb(p))
        lo = np.zeros(len(s1)); hi = np.ones(len(s1)); g = (np.sqrt(5) - 1) / 2
        for _ in range(iters):
            m1 = hi - g * (hi - lo); m2 = lo + g * (hi - lo); L = f(m1) < f(m2)
            hi = np.where(L, m2, hi); lo = np.where(L, lo, m1)
        return f((lo + hi) / 2)


EP = simplex_grid(NE, 3)  # (x01, x10, x00)
_e1 = EP[:, 2] + EP[:, 1]; _e2 = EP[:, 2] + EP[:, 0]
E1 = -_e1 * hb(sdiv(EP[:, 2], _e1)); E2 = -_e2 * hb(sdiv(EP[:, 2], _e2))
EI = hb(EP[:, 1]) + hb(EP[:, 0]) - ent(EP[:, 2], EP[:, 0], EP[:, 1])


def envelope_planes(w1, w2, mu):
    z = w1 * E1 + w2 * E2 + mu * EI
    eq = ConvexHull(np.c_[EP[:, :2], z]).equations
    eq = eq[eq[:, 2] < -1e-12]  # lower facets
    return -eq[:, 0] / eq[:, 2], -eq[:, 1] / eq[:, 2], -eq[:, 3] / eq[:, 2]


def gen_leak(S, w1, w2, mu, idx, planes=None):
    A, B, C = planes if planes is not None else envelope_planes(w1, w2, mu)
    env = (np.outer(S.y01[idx], A) + np.outer(S.y10[idx], B) + C).max(1)
    return w1 * S.s1[idx] * hb(S.a[idx]) + w2 * S.s2[idx] * hb(S.c[idx]) + S.m[idx] * env


def tang(t):
    return -np.log2(1 - t), np.log2((1 - t) / t)


def unpack(x):
    w = np.exp(x[:4] - x[:4].max()); w /= w.sum()
    return w, x[4], x[5], np.exp(x[6])


def G_parts(S, w, t1, t2, mu):
    a1, b1 = tang(t1); a2, b2 = tang(t2)
    return (w[0] * S.HY_X2 + w[1] * S.HY_X1 + w[2] * (a1 * S.P2 + b1 * S.q11)
            + w[3] * (a2 * S.P1 + b2 * S.q11) - mu * S.Iq)


def D(S, x, gen):
    """Grid max over q of G with the best HW-family kernel (gen=False) or best kernel of any
    alphabet (gen=True).  Lazy: gen <= hw pointwise, so scan q in decreasing G_hw order."""
    w, t1, t2, mu = unpack(x)
    if not (0 < t1 < 1 and 0 < t2 < 1) or x[6] > 12:
        return 9.0, None
    base = G_parts(S, w, t1, t2, mu)
    Ghw = base + S.hw_leak(w[0], w[1])
    if not gen:
        i = int(np.argmax(Ghw)); return float(Ghw[i]), i
    order = np.argsort(-Ghw); planes = envelope_planes(w[0], w[1], mu)
    best, bi = -np.inf, None
    for s in range(0, len(order), 512):
        idx = order[s:s + 512]
        if Ghw[idx[0]] <= best:
            break
        g = base[idx] + np.minimum(S.hw_leak(w[0], w[1], idx), gen_leak(S, w[0], w[1], mu, idx, planes))
        j = int(np.argmax(g))
        if g[j] > best:
            best, bi = float(g[j]), int(idx[j])
    return best, bi


def x_from(lam, t0, mu, skew=0.0):
    w = np.array([lam / 2 + skew, lam / 2 - skew, (1 - lam) / 2, (1 - lam) / 2])
    return np.r_[np.log(w), t0, t0, np.log(mu)]


if __name__ == "__main__":
    np.set_printoptions(precision=4, suppress=True)
    # ---------------- part A: pointwise kernel gain at HW's optimiser ----------------
    al = np.array([0.96851, 0.71026, 0.39818]); be = al[::-1]
    SA = QSet(np.stack([(1 - al) * (1 - be), (1 - al) * be, al * (1 - be), al * be], 1))
    print("part A: (sum-leak) gain of best kernel over HW kernel at HW's |U|=3 optimiser,"
          " objective leak1+leak2+nu*I(X1;X2|Y,B)")
    for nu in [0, 0.25, 0.5, 0.75, 1.0, 1.1, 1.2, 1.3, 1.5, 2, 5]:
        g = SA.hw_leak(1, 1) - gen_leak(SA, 1, 1, nu, slice(None))
        print(f"  nu={nu:5}: gain = {g}", flush=True)
    # ---------------- part B: duals ----------------
    S = QSet(simplex_grid(NQ, 4))
    print(f"\npart B: q-grid 1/{NQ} ({len(S.Q)} laws), envelope grid 1/{NE}")
    print("  symmetric multipliers (lam, t0) at HW's dual optimum, varying mu:")
    for mu in [0.1, 0.3, 1, 3, 10, 30, 100, 1000]:
        x = x_from(0.2908, 0.6643, mu)
        dh, _ = D(S, x, False); dg, i = D(S, x, True)
        print(f"   mu={mu:7}: D_HW={dh:.7f}  D_gen={dg:.7f}  diff={dh - dg:.2e}  q*={S.Q[i]}", flush=True)
    rng = np.random.default_rng(SEED)
    starts = [x_from(0.2908, 0.6643, 300), x_from(0.2908, 0.6643, 30), x_from(0.27, 0.66, 3),
              x_from(0.2908, 0.6643, 30, 0.03), x_from(0.25, 0.65, 1), x_from(0.2, 0.64, 0.3)]
    starts += [x_from(rng.uniform(0.15, 0.4), rng.uniform(0.62, 0.7), np.exp(rng.uniform(-2, 6)),
                      rng.uniform(-0.05, 0.05)) for _ in range(4)]
    print("  Nelder-Mead minimisation of D_gen over all 7 multiplier coordinates:")
    for x0 in starts[:NSTART]:
        r = minimize(lambda x: D(S, x, True)[0], x0, method="Nelder-Mead",
                     options={"xatol": 1e-6, "fatol": 1e-10, "maxiter": MAXFEV, "maxfev": MAXFEV})
        dg, i = D(S, r.x, True); dh, _ = D(S, r.x, False)
        w, t1, t2, mu = unpack(r.x)
        print(f"   D_gen={dg:.7f} (D_HW same mult {dh:.7f}) w={w} t=({t1:.4f},{t2:.4f}) mu={mu:.3g}"
              f" q*={S.Q[i]}", flush=True)
    # reference: HW dual on the same grid at mu -> infinity (independent q only)
    print("  reference: min over (lam,t0) of the HW dual on the same q-grid, mu=1e4:")
    r = minimize(lambda y: D(S, x_from(y[0], y[1], 1e4), False)[0], [0.2908, 0.6643], method="Nelder-Mead",
                 options={"xatol": 1e-7, "fatol": 1e-11})
    print(f"   D_HW*={r.fun:.7f} at lam={r.x[0]:.5f}, t0={r.x[1]:.5f}")
