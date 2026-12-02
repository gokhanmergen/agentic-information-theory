#!/usr/bin/env python3
"""Independent referee checks (claude-opus-5-5, 2026-12-02) for
attempts/binary-skew-symmetric-bc/2026-12-01-gemini-4-neon-exact-aux-receiver-infima-and-edge-sink-bound.md

Written from scratch; imports nothing from the audited code.  numpy only.

A. Exact n-letter IDENTITY behind inequality (p) (n = 3, random stochastic encoders,
   random auxiliary channels G, K, BSSC outputs Y, Z):
     I(M1;Y^n) = sum_i [I(M1 Wa_i;Y_i) - I(M1 Wa_i;G_i) + I(M1 Wb_i;G_i)]
                 - Sigma_Y - sum_i I(K_{i+1}^n ; G_i | M1, G^{i-1}),
   with Wa_i = (Y^{i-1}, G_{i+1}^n), Wb_i = (G^{i-1}, K_{i+1}^n), Sigma_Y = sum_i H(Y_i) - H(Y^n).
   The two subtracted terms are >= 0, which is exactly the slack the attempt drops.
   Mirror identity for M2 / Z / K is checked too, and the n-letter forms of (m), (o)
   as inequalities  I(M1;Y^n)+I(M2;Z^n) <= RHS.
B. Float evaluation (grid concave hulls) of F_{GK,lam}(1/2) at the attempt's exact
   rational (g0, g1, lam*), and of F_GK(1/2) (lam = 0) at a nearby binary optimum.
C. Random non-mirror, non-binary pairs (G, K): full F_GK(t) and F_{GK,lam*}(t) evaluated at
   t = 1/2 (no symmetry used) must stay >= the attempt's certified infimum lower bounds.
D. The bound must sit above the achievable Marton sum rate 0.3616428844.

Run:  .venv/bin/python attempts/binary-skew-symmetric-bc/code/audit-2026-12-02/audit_edge_sink.py
"""
import itertools
import numpy as np

LOG2 = np.log(2.0)
rng = np.random.default_rng(20261202)


# ----------------------------------------------------------------------------- A
def H(p):
    p = p[p > 0]
    return float(-(p * np.log2(p)).sum())


def marg(P, keep):
    drop = tuple(a for a in range(P.ndim) if a not in keep)
    return P.sum(axis=drop)


def Hs(P, axes):
    return H(marg(P, tuple(sorted(set(axes)))).ravel())


def MI(P, A, B, C=()):
    A, B, C = list(A), list(B), list(C)
    return Hs(P, A + C) + Hs(P, B + C) - Hs(P, A + B + C) - (Hs(P, C) if C else 0.0)


def build_joint(n, nm1, nm2, WG, WK):
    """Axes: m1, m2, y_1..y_n, g_1..g_n, k_1..k_n, z_1..z_n (outputs cond. indep. given X_i)."""
    WY = np.array([[1.0, 0.0], [0.5, 0.5]])
    WZ = np.array([[0.5, 0.5], [0.0, 1.0]])
    enc = rng.dirichlet(np.ones(2 ** n) * 0.3, size=(nm1, nm2))  # stochastic encoder p(x^n|m1,m2)
    xs = list(itertools.product([0, 1], repeat=n))
    dg, dk = WG.shape[1], WK.shape[1]
    shape = (nm1, nm2) + (2,) * n + (dg,) * n + (dk,) * n + (2,) * n
    P = np.zeros(shape)
    for xi, x in enumerate(xs):
        # per-letter output kernel, as an outer product over all 4n output coordinates
        T = np.ones(())
        for W in (WY, WG, WK, WZ):
            for i in range(n):
                T = np.multiply.outer(T, W[x[i]])
        w = enc[:, :, xi] / (nm1 * nm2)
        P += np.multiply.outer(w, T)
    return P


def check_A(n=3, trials=12):
    worst_id1 = worst_id2 = 0.0
    min_slack_m = min_slack_o = np.inf
    for _ in range(trials):
        dg, dk = rng.integers(2, 4), rng.integers(2, 4)
        WG = rng.dirichlet(np.ones(dg), size=2)
        WK = rng.dirichlet(np.ones(dk), size=2)
        P = build_joint(n, 3, 3, WG, WK)
        M1, M2 = [0], [1]
        Y = [2 + i for i in range(n)]
        G = [2 + n + i for i in range(n)]
        K = [2 + 2 * n + i for i in range(n)]
        Z = [2 + 3 * n + i for i in range(n)]
        Sig = lambda A: sum(Hs(P, [a]) for a in A) - Hs(P, A)
        Wa = lambda i: Y[:i] + G[i + 1:]
        Wb = lambda i: G[:i] + K[i + 1:]
        Wc = lambda i: Z[:i] + K[i + 1:]
        # identity for R1
        rhs1 = sum(MI(P, M1 + Wa(i), [Y[i]]) - MI(P, M1 + Wa(i), [G[i]]) + MI(P, M1 + Wb(i), [G[i]])
                   for i in range(n))
        drop1 = Sig(Y) + sum(MI(P, K[i + 1:], [G[i]], M1 + G[:i]) for i in range(n) if K[i + 1:])
        lhs1 = MI(P, M1, Y)
        worst_id1 = max(worst_id1, abs(lhs1 - (rhs1 - drop1)))
        # identity for R2 (reverse order on K)
        rhs2 = sum(MI(P, M2 + Wc(i), [Z[i]]) - MI(P, M2 + Wc(i), [K[i]]) + MI(P, M2 + Wb(i), [K[i]])
                   for i in range(n))
        drop2 = Sig(Z) + sum(MI(P, G[:i], [K[i]], M2 + K[i + 1:]) for i in range(n) if G[:i])
        lhs2 = MI(P, M2, Z)
        worst_id2 = max(worst_id2, abs(lhs2 - (rhs2 - drop2)))
        # (m): I(M1;Y^n)+I(M2;Z^n) <= sum_i [I(M1Wa;Y)-I(M1Wa;G)+I(M1Wb;G)-I(M1Wb;K)+I(X;K)... ]
        # X-letter terms I(X_i;K_i) need X; use I(X^n;K^n) <= sum I(X_i;K_i) - Sigma_K, i.e. keep the
        # n-letter quantity I(M1 M2;K^n) (<= I(X^n;K^n)) which is the tighter, still valid, version.
        lhs = lhs1 + lhs2
        rhs_m = (sum(MI(P, M1 + Wa(i), [Y[i]]) - MI(P, M1 + Wa(i), [G[i]])
                     + MI(P, M1 + Wb(i), [G[i]]) - MI(P, M1 + Wb(i), [K[i]])
                     + MI(P, M2, [Z[i]], Wc(i)) - MI(P, M2, [K[i]], Wc(i)) for i in range(n))
                 + MI(P, M1 + M2, K) + Sig(K) - Sig(Y))
        rhs_o = (sum(MI(P, M2 + Wc(i), [Z[i]]) - MI(P, M2 + Wc(i), [K[i]])
                     + MI(P, M2 + Wb(i), [K[i]]) - MI(P, M2 + Wb(i), [G[i]])
                     + MI(P, M1, [Y[i]], Wa(i)) - MI(P, M1, [G[i]], Wa(i)) for i in range(n))
                 + MI(P, M1 + M2, G) + Sig(G) - Sig(Z))
        min_slack_m = min(min_slack_m, rhs_m - lhs)
        min_slack_o = min(min_slack_o, rhs_o - lhs)
    print(f"[A] n={n}, {trials} random codes/aux pairs (|G|,|K| in {{2,3}}):")
    print(f"    max |identity error| R1-part = {worst_id1:.2e}, R2-part = {worst_id2:.2e}")
    print(f"    min slack (m) = {min_slack_m:+.3e}, min slack (o) = {min_slack_o:+.3e}  (>= 0 required)")
    return worst_id1 < 1e-10 and worst_id2 < 1e-10 and min_slack_m > -1e-10 and min_slack_o > -1e-10


# ----------------------------------------------------------------------------- B/C
N = 2 ** 16 + 1
T = np.linspace(0.0, 1.0, N)


def h(x):
    x = np.clip(x, 0, 1)
    out = np.zeros_like(x)
    m = (x > 0) & (x < 1)
    out[m] = -(x[m] * np.log2(x[m]) + (1 - x[m]) * np.log2(1 - x[m]))
    return out


def Hrow(p):
    p = p[p > 0]
    return -(p * np.log2(p)).sum()


def I_chan(W):
    """I(X;J)(t) for binary-input channel W (2 x k)."""
    q = np.outer(1 - T, W[0]) + np.outer(T, W[1])
    with np.errstate(divide="ignore", invalid="ignore"):
        Hq = -np.where(q > 0, q * np.log2(q), 0.0).sum(axis=1)
    return Hq - (1 - T) * Hrow(W[0]) - T * Hrow(W[1])


IY = h(T / 2) - T
IZ = h((1 - T) / 2) - (1 - T)


def env(f):
    """Upper concave envelope of grid samples, returned on the grid."""
    hull = []
    for i in range(N):
        while len(hull) >= 2:
            i1, i2 = hull[-2], hull[-1]
            if (f[i2] - f[i1]) * (T[i] - T[i1]) <= (f[i] - f[i1]) * (T[i2] - T[i1]):
                hull.pop()
            else:
                break
        hull.append(i)
    return np.interp(T, T[hull], f[hull])


def F_GKlam(IG, IK, lam):
    a = (1 + lam) / 2 * (IY - IG) + env((1 - lam) / 2 * (IY - IG) + env(IG - IY))
    c = (1 + lam) / 2 * (IZ - IK) + env((1 - lam) / 2 * (IZ - IK) + env(IK - IZ))
    b1 = (1 + lam) / 2 * IG - (1 - lam) / 2 * IK + env((1 - lam) / 2 * IK - (1 + lam) / 2 * IG)
    b2 = (1 + lam) / 2 * IK - (1 - lam) / 2 * IG + env((1 - lam) / 2 * IG - (1 + lam) / 2 * IK)
    lin = (1 - lam) / 2 * (IG + IK)
    return a + c + b1 + b2 + lin


def binG(g0, g1):
    return np.array([[g0, 1 - g0], [g1, 1 - g1]])


def mirror(W):
    # K(k|x) = G(1-k|1-x)
    return W[::-1, ::-1].copy()


MID = N // 2
LB_GK = 0.3692971966457761307367
LB_NEW = 0.3692969459692008151644
UB_NEW = 0.369296945969205910562
MARTON = 0.3616428844219546


def check_B():
    g0 = 173046733679276251 / 1e18
    g1 = 793038357576405269 / 1e18
    lam = 86714198190487 / 5e17
    G = binG(g0, g1)
    F = F_GKlam(I_chan(G), I_chan(mirror(G)), lam)
    sym = np.max(np.abs(F - F[::-1]))
    print(f"[B] F_GK,lam*(t) at attempt's rationals: F(1/2) = {F[MID]:.15f}  max_t F = {F.max():.15f}"
          f"  (argmax t = {T[F.argmax()]:.4f}; symmetry err {sym:.1e})")
    print(f"    certified upper bound claimed: {UB_NEW:.15f};  grid value - UB = {F[MID]-UB_NEW:+.2e}"
          f" (grid hull is a slight under-estimate, so <= 0 is expected)")
    # crude local minimisation of F_GK(1/2), lam = 0 and lam = lam*, over binary mirror pairs
    out = {}
    for lab, L in (("F_GK (lam=0)", 0.0), ("F_GK,lam*", lam)):
        best = (np.inf, None)
        x = np.array([g0, g1])
        step = 2e-3
        def val(x):
            Gx = binG(*x)
            return F_GKlam(I_chan(Gx), I_chan(mirror(Gx)), L)[MID]
        fx = val(x)
        while step > 1e-7:
            moved = False
            for d in ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)):
                y = x + step * np.array(d)
                fy = val(y)
                if fy < fx:
                    x, fx, moved = y, fy, True
            if not moved:
                step /= 2
        out[lab] = fx
        print(f"    min over binary mirror pairs of {lab}(1/2) ~ {fx:.13f} at g = ({x[0]:.7f}, {x[1]:.7f})")
    gain = out["F_GK (lam=0)"] - out["F_GK,lam*"]
    print(f"    float improvement F_GK - F_GK,lam* ~ {gain:.3e} bits (attempt: >= 2.5067657e-7)")
    print(f"[D] bound - Marton = {F[MID] - MARTON:+.6f} bits (> 0 required for a valid outer bound)")
    return F[MID] <= UB_NEW + 1e-12 and F[MID] > MARTON and abs(gain - 2.5e-7) < 0.2e-7


def check_C(trials=150):
    lam = 86714198190487 / 5e17
    worst0 = worst1 = np.inf
    for _ in range(trials):
        dg, dk = rng.integers(2, 6), rng.integers(2, 6)
        # random channels concentrated near the binary optimum and fully random ones
        if rng.random() < 0.5:
            WG = rng.dirichlet(np.ones(dg), size=2)
            WK = rng.dirichlet(np.ones(dk), size=2)
        else:
            base = binG(0.1730, 0.7930)
            WG = np.hstack([base * (1 - 0.05), rng.dirichlet(np.ones(dg), size=2) * 0.05])
            WK = np.hstack([mirror(base) * (1 - 0.05), rng.dirichlet(np.ones(dk), size=2) * 0.05])
            WK = WK + rng.normal(0, 0.01, WK.shape).clip(-0.01, 0.01) ** 2
            WK = WK / WK.sum(axis=1, keepdims=True)
        IG, IK = I_chan(WG), I_chan(WK)
        worst0 = min(worst0, F_GKlam(IG, IK, 0.0)[MID] - LB_GK)
        worst1 = min(worst1, F_GKlam(IG, IK, lam)[MID] - LB_NEW)
    print(f"[C] {trials} random non-mirror pairs, |G|,|K| in 2..7 (F evaluated at t=1/2, no symmetry):")
    print(f"    min F_GK(1/2) - LB_GK = {worst0:+.3e};  min F_GK,lam*(1/2) - LB_NEW = {worst1:+.3e}  (>= 0 required)")
    return worst0 >= 0 and worst1 >= 0


if __name__ == "__main__":
    ok = [check_A(), check_B(), check_C()]
    print("ALL CHECKS PASS" if all(ok) else f"SOME CHECK FAILED: {ok}")
