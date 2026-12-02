"""
Independent adversarial audit (claude-opus-5-5, 2026-12-02) of
attempts/broadcast-channel-three-receivers/2026-12-01-gemini-4-neon-cost-free-coset-disproof.md

Written from scratch from the Lean text of `umRegion` (lean/InfoTheory/Problems/
BroadcastChannelThreeReceivers.lean); it shares no code with code/wave2-nit/.

Channel: X = (X2, X3) in {0,1}^2, Y1 = X2^X3^N1, Y2 = X2^N2, Y3 = X3^N3,
N1 ~ Bern(3/100), N2, N3 ~ Bern(13/100).  Objective J = R1/C1 + M R2/C2 + R3/C2, M = 10.
Time sharing gives J = 11; the coset point gives J* = 11.04034; the attempt claims
sup_{umRegion} J <= 11.028.

Parts (run: python3 audit_um_outer_bound.py [seed]):
  A. Claim 3 (dual reduction): for random full UM laws P(Q,W,U12,U23,U31,V1,V2,V3,X) with
     small alphabets, solve the 18-variable LP of the Lean constraints exactly as written and
     check LP_opt <= (M-1) + E_{QWU}[Phi_M(P_{V,X|QWU})].
  B. Adversarial *direct* search: hill-climb on full UM laws (k = 2, plus structured starts
     such as the natural "Marton / dirty-paper" scheme of the attempt's Dead end 1) to
     maximise the LP optimum.  Any value > 11.028 breaks the disproof.
  C. Adversarial search of sup Phi_M over P(V1,V2,V3,X) (alphabets 2..4), L-BFGS from many
     random/structured starts (M = 10 and M = 1).  Any value > 2.028 breaks Claim 4/5.
  D. Float grid of min(B1,B2A,B2B) on [0,1/2]^2 (sanity of the interval certificate).
Floats only: this is a falsification attempt, not a certificate.
"""
import sys
import itertools
import numpy as np
from scipy.optimize import linprog, minimize

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 20261202)
LOG2 = np.log(2.0)
d1, d2, d3 = 0.03, 0.13, 0.13
M = 10


def h(p):
    p = np.clip(np.asarray(p, float), 1e-300, 1.0)
    q = np.clip(1.0 - p, 1e-300, 1.0)
    return -(p * np.log2(p) + q * np.log2(q))


def star(a, b):
    return a + b - 2 * a * b


C1, C2 = 1 - float(h(d1)), 1 - float(h(d2))


def H(p):
    p = np.asarray(p, float).ravel()
    p = p[p > 1e-300]
    return float(-(p * np.log2(p)).sum())


def Hm(P, keep):
    """Entropy of the marginal of joint array P on axes `keep`."""
    keep = sorted(set(keep))
    if not keep:
        return 0.0
    drop = tuple(a for a in range(P.ndim) if a not in keep)
    return H(P.sum(axis=drop) if drop else P)


def I(P, A, B, C=()):
    A, B, C = set(A), set(B), set(C)
    return Hm(P, A | C) + Hm(P, B | C) - Hm(P, A | B | C) - Hm(P, C)


def bsc(d):
    return np.array([[1 - d, d], [d, 1 - d]])


# W[x2, x3, y1, y2, y3]
Wch = np.zeros((2, 2, 2, 2, 2))
for x2, x3, y1, y2, y3 in itertools.product(range(2), repeat=5):
    Wch[x2, x3, y1, y2, y3] = bsc(d1)[x2 ^ x3, y1] * bsc(d2)[x2, y2] * bsc(d3)[x3, y3]

# ---------------------------------------------------------------- Phi_M (Claim 3 formula)

def phi(P3, Mw=M):
    """P3[v1, v2, v3, x2, x3] -> Phi_M as defined in Claim 3 of the audited attempt."""
    J = P3[..., None, None, None] * Wch[None, None, None]
    # axes: 0 v1, 1 v2, 2 v3, 3 x2, 4 x3, 5 y1, 6 y2, 7 y3
    X = (3, 4)
    val = 1 + C1 / (2 * C2)
    val += (I(J, [0], [5]) - I(J, [0], [1, 2])) / C1 - I(J, X, [5]) / (2 * C2)
    val += (I(J, [1], [6]) + I(J, [2], [7]) - I(J, [1], [2])) / C2
    val -= (I(J, X, [6]) + I(J, X, [7])) / (2 * C2)
    val -= (Mw - 1) / C2 * (Hm(J, [1, 6]) - Hm(J, [1]) - float(h(d2)))
    return val

# ---------------------------------------------------------------- Lean UM LP

# full joint axes: 0 Q, 1 W, 2 U0(=U12), 3 U1(=U23), 4 U2(=U31), 5 V0, 6 V1, 7 V2, 8 x2, 9 x3,
#                  10 y1, 11 y2, 12 y3
AQ, AW, AU, AV, AX, AY = 0, 1, (2, 3, 4), (5, 6, 7), (8, 9), (10, 11, 12)
VAR = {}
for name in ["K", "Ks", "L", "S", "T", "Sv"]:
    for i in range(3):
        VAR[(name, i)] = len(VAR)
NV = len(VAR)


def lp_um(P9, obj=(1 / C1, M / C2, 1 / C2)):
    """P9[q,w,u0,u1,u2,v0,v1,v2,x2,x3]. Returns max obj.R over Lean umRegion constraints
    for this law (None if infeasible)."""
    J = P9[..., None, None, None] * Wch.reshape((1,) * 8 + Wch.shape)
    qw = [AQ, AW]
    u = lambda i: [AU[i % 3]]
    v = lambda i: [AV[i % 3]]
    allU = list(AU)
    TCU = I(J, u(0), u(1), qw) + I(J, u(0) + u(1), u(2), qw)
    TCV = I(J, v(0), v(1), qw + allU) + I(J, v(0) + v(1), v(2), qw + allU)
    IVU = [I(J, v(i), u(i + 1), qw + u(i) + u(i + 2)) for i in range(3)]
    A_ub, b_ub = [], []

    def row(coefs, rhs):  # sum coef*var <= rhs
        r = np.zeros(NV)
        for (nm, i), c in coefs:
            r[VAR[(nm, i % 3)]] += c
        A_ub.append(r)
        b_ub.append(rhs)
    S = lambda i: ("S", i)
    Sv = lambda i: ("Sv", i)
    SU = [(S(0), 1), (S(1), 1), (S(2), 1)]
    for i in range(3):
        # (2)
        row([(S(i), -1), (S(i + 1), -1)], -I(J, u(i), u(i + 1), qw))
        # (4)
        row([(Sv(i), -1)] + [(s, -c) for s, c in SU], -(TCU + IVU[i]))
        # (5)
        row([(Sv(i), -1), (Sv(i + 1), -1)] + [(s, -c) for s, c in SU],
            -(IVU[i] + IVU[(i + 1) % 3] + TCU + I(J, v(i), v(i + 1), qw + allU)))
    row([(s, -c) for s, c in SU], -TCU)  # (3)
    row([(Sv(0), -1), (Sv(1), -1), (Sv(2), -1)] + [(s, -c) for s, c in SU],
        -(sum(IVU) + TCV + TCU))  # (6)
    for i in range(3):
        y = [AY[i]]
        a, b, c = u(i), u(i + 2), v(i)
        Iab = I(J, a, b, qw)
        Ti, Svi = ("T", i), ("Sv", i)
        Pa = [(("Ks", i), 1), (("L", i), 1), (("S", i), 1)]
        Pb = [(("Ks", i + 2), 1), (("L", i + 2), 1), (("S", i + 2), 1)]
        row([(Ti, 1), (Svi, 1)], I(J, c, y, qw + a + b))                         # (7)
        row(Pa + [(Ti, 1), (Svi, 1)], I(J, a + c, y, qw + b) + Iab)               # (8)
        row(Pb + [(Ti, 1), (Svi, 1)], I(J, b + c, y, qw + a) + Iab)               # (9)
        row(Pa + Pb + [(Ti, 1), (Svi, 1)], I(J, a + b + c, y, qw) + Iab)          # (10)
        row([(("K", 0), 1), (("K", 1), 1), (("K", 2), 1)] + Pa + Pb + [(Ti, 1), (Svi, 1)],
            I(J, [AW] + a + b + c, y, [AQ]) + Iab)                                # (11)
    # rates: R_{i} = T i + Ks i + L (i+2) + K i
    cobj = np.zeros(NV)
    for i in range(3):
        for nm, j in [("T", i), ("Ks", i), ("L", (i + 2) % 3), ("K", i)]:
            cobj[VAR[(nm, j)]] -= obj[i]
    res = linprog(cobj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=[(0, None)] * NV,
                  method="highs")
    if res.status != 0:
        return None
    return -res.fun


def E_phi(P9):
    tot = 0.0
    sh = P9.shape
    for idx in itertools.product(*[range(s) for s in sh[:5]]):
        pc = P9[idx]
        m = pc.sum()
        if m > 1e-14:
            tot += m * phi(pc / m)
    return tot


def rand_simplex(shape, conc=0.3):
    p = rng.gamma(conc, size=shape)
    return p / p.sum()

# ---------------------------------------------------------------- Part A

def part_A(n=300):
    """Random laws are almost always LP-infeasible (covering vs packing), so we also use
    random multiplicative perturbations of the structured schemes of part B."""
    worst = -1e9
    feas = 0
    starts = structured_starts()
    for t in range(n):
        shp = (1, 2, 2, 2, 2, 2, 2, 2, 2, 2)
        if t % 3 == 0:
            P9 = rand_simplex(shp, conc=rng.choice([0.05, 0.2, 1.0]))
        else:
            P0 = starts[rng.integers(len(starts))]
            P9 = P0 * np.exp(rng.choice([0.1, 0.5, 1.5]) * rng.standard_normal(shp)) \
                + rng.choice([0.0, 1e-3]) * rng.random(shp)
            P9 /= P9.sum()
        v = lp_um(P9)
        if v is None:
            continue
        feas += 1
        bnd = (M - 1) + E_phi(P9)
        worst = max(worst, v - bnd)
    print(f"A: {feas}/{n} feasible; max (LP_opt - [(M-1)+E Phi_M]) = {worst:.3e} (must be <= 0)")

# ---------------------------------------------------------------- Part B

def structured_starts():
    """Natural unstructured schemes for this channel."""
    starts = []
    for tau in [0.05, 0.1, 0.15, 0.2]:
        # Dead-end-1 scheme: V2 = X2 uniform, V3 = A uniform, X3 = A^E, V1 = X2^X3; rest const.
        P = np.zeros((1, 2, 2, 2, 2, 2, 2, 2, 2, 2))
        for x2, A, e in itertools.product(range(2), range(2), range(2)):
            x3 = A ^ e
            P[0, 0, 0, 0, 0, x2 ^ x3, x2, A, x2, x3] += 0.25 * (tau if e else 1 - tau)
        starts.append(P)
        # Same but V1 carried as U31 / U12 cloud variants
        P2 = np.zeros_like(P)
        for x2, A, e in itertools.product(range(2), range(2), range(2)):
            x3 = A ^ e
            P2[0, 0, x2, 0, A, x2 ^ x3, 0, 0, x2, x3] += 0.25 * (tau if e else 1 - tau)
        starts.append(P2)
    # corners: (C1, C2, 0) and (0, C2, C2)
    P = np.zeros((1, 2, 2, 2, 2, 2, 2, 2, 2, 2))
    for x2, x3 in itertools.product(range(2), range(2)):
        P[0, 0, 0, 0, 0, x2 ^ x3, x2, 0, x2, x3] += 0.25
    starts.append(P)
    P = np.zeros_like(P)
    for x2, x3 in itertools.product(range(2), range(2)):
        P[0, 0, 0, 0, 0, 0, x2, x3, x2, x3] += 0.25
    starts.append(P)
    return starts


def part_B(iters=250):
    best_overall = -1e9
    for si, P0 in enumerate(structured_starts() + [rand_simplex((1, 2, 2, 2, 2, 2, 2, 2, 2, 2))
                                                   for _ in range(4)]):
        P = P0 / P0.sum()
        cur = lp_um(P)
        cur = -1e9 if cur is None else cur
        step = 0.05
        for _ in range(iters):
            Q = P * np.exp(step * rng.standard_normal(P.shape)) + 1e-4 * step * rng.random(P.shape)
            Q /= Q.sum()
            v = lp_um(Q)
            if v is not None and v > cur:
                P, cur = Q, v
        best_overall = max(best_overall, cur)
        print(f"B: start {si:2d}: best LP value found = {cur:.6f}")
    print(f"B: overall best umRegion J found = {best_overall:.6f} "
          f"(time sharing 11, claimed UM bound 11.028, coset 11.040343)")

# ---------------------------------------------------------------- Part C

def part_C(Mw, sizes, restarts):
    best = -1e9
    for (k1, k2, k3) in sizes:
        shp = (k1, k2, k3, 2, 2)
        n = int(np.prod(shp))

        def f(z):
            p = np.exp(z - z.max())
            p /= p.sum()
            return -phi(p.reshape(shp), Mw)
        seeds = []
        if k1 >= 2 and k2 >= 2 and k3 >= 2:
            for tau in [0.0, 0.05, 0.1, 0.2, 0.3]:
                # Dead-end-1 Marton scheme: V1 = X2^X3, V2 = X2, V3 = A, X3 = A^E
                P = np.full(shp, 1e-9)
                for x2, A, e in itertools.product(range(2), range(2), range(2)):
                    P[x2 ^ A ^ e, x2, A, x2, A ^ e] += 0.25 * (tau if e else 1 - tau)
                seeds.append(P)
            for corner in range(3):
                P = np.full(shp, 1e-9)
                for x2, x3 in itertools.product(range(2), range(2)):
                    if corner == 0:   P[x2 ^ x3, x2, 0, x2, x3] += .25
                    elif corner == 1: P[0, x2, x3, x2, x3] += .25
                    else:             P[x2 ^ x3, 0, x3, x2, x3] += .25
                seeds.append(P)
        for P in seeds:
            best = max(best, phi(P / P.sum(), Mw))
        for r in range(restarts):
            if seeds and r < 2 * len(seeds):
                z0 = np.log(seeds[r % len(seeds)]).ravel() + 0.3 * rng.standard_normal(n)
            else:
                z0 = rng.standard_normal(n) * rng.choice([0.5, 2.0, 5.0])
            res = minimize(f, z0, method="L-BFGS-B", options={"maxiter": 300})
            best = max(best, -res.fun)
    print(f"C: M={Mw}: sup Phi_M found over alphabets {sizes} = {best:.6f} "
          f"(claimed bound 2.028 for M=10; coset value 2.040343)")
    return best

# ---------------------------------------------------------------- Part D

def part_D(n=801):
    t0 = 0.1261
    L1 = np.log2((1 - t0) / t0)
    c0 = h(t0) - h(d1) - L1 * t0
    eps0, eta1 = 1e-3, 2e-3

    def psi(r):
        return np.where(r <= t0, c0 + eps0 + L1 * r, np.where(r <= 0.5, h(r) - h(d1) + eps0,
                                                              C1 + eps0))
    # check psi-hat hypothesis on a fine grid
    p, r = np.meshgrid(np.linspace(0, .5, 1001), np.linspace(0, .5, 1001))
    lhs = h(np.minimum(.5, p + r)) - h(star(p, d1))
    print(f"D: max [h(min(1/2,p+r)) - h(p*d1) - psi(r)] on grid = {np.max(lhs - psi(r)):.3e}")
    t = np.linspace(0, .5, 20001)
    print(f"D: max eta-function on grid = {np.max(psi(t)/C1 + (1-h(star(t,d2)))/C2 - 1):.6f}"
          f" (eta1 = 0.002)")
    f = (h(star(t, d1)) - h(d1)) / C1 - h(star(t, d2)) / C2
    lines = [(-1.21761, 0), (-1.23763, .05), (-1.25560, .125), (-1.25671, .25), (-1.25671, .5)]
    print("D: line slack min over t =", [f"{np.min(a + b*h(t) - f):.2e}" for a, b in lines])
    a, x = np.meshgrid(np.linspace(0, .5, n), np.linspace(0, .5, n), indexing="ij")
    Fenv = np.min([al + be * h(x) for al, be in lines], axis=0)
    B1 = 2 + (1 - h(a)) / C1 - (1 - h(star(a, d2))) / (2*C2) - (1 - h(star(x, d2))) / (2*C2) + eta1
    base = 1 + C1 / (2*C2)
    B2A = base + (h(star(a, d2)) - h(d2))/(2*C2) + (h(star(x, d2)) - h(star(x, d1)) + h(d1)
                                                     + h(d2))/(2*C2) + Fenv
    B2B = base + (h(star(a, d2)) - h(d2))/(2*C2) - (h(star(abs(a - x), d1)) - h(d1))/(2*C2) \
        + (h(star(x, d2)) + h(d2))/(2*C2) + Fenv
    mn = np.minimum(np.minimum(B1, B2A), B2B)
    i = np.unravel_index(np.argmax(mn), mn.shape)
    print(f"D: grid sup min(B1,B2A,B2B) = {mn[i]:.6f} at (a, x3) = ({a[i]:.4f}, {x[i]:.4f})"
          f"; certificate claims <= 2.028")


if __name__ == "__main__":
    print(f"C1 = {C1:.9f}, C2 = {C2:.9f}")
    rs = star(0.1, d1)
    Jstar = (h(rs) - h(d1)) / C1 + M + (1 - h(star(0.1, d2))) / C2
    print(f"coset J* = {Jstar:.9f}")
    part_D()
    part_A()
    part_C(10, [(2, 2, 2), (3, 2, 3), (3, 3, 3), (4, 2, 4)], 40)
    part_C(1, [(2, 2, 2), (3, 3, 3)], 40)
    part_B()
