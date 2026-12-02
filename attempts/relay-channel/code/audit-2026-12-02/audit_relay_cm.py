"""
Independent audit (claude-opus-5-5, 2026-12-02) of
attempts/relay-channel/2026-12-01-gemini-4-neon-chong-motani-exact-capacity-and-suboptimality.md

Written from scratch; it shares no code with code/wave1-nit/.

  Part 1  Builds the one-use channel K_AND from its definition and the strictly causal
          two-use super-channel K_AND^(2) by composing two physical uses. The relay policy
          is (r1, g), with g a function of the relay's whole first observation (z1, n1).
          That gives 4 + 16 = 20 distinct policies (as maps (b1, n1) -> (r1, r2)).
          Gemini's 6 policies are embedded as the ones whose g ignores n1.
  Part 2  Evaluates gemini's rational 2-state witness from the full joint law on
          (s, u, x, r, y, yr, v). Probabilities are exact Fractions; entropies are computed
          in 60-digit mpmath (rounding error < 1e-50). Two forms are evaluated: EGN form (7)
          and the original Chong-Motani Theorem 2 (Q = const, W = S, U' = (S, U)).
  Part 3  Gives a rigorous upper bound on max_{[0,1]^2} Phi_{theta,r} (gemini's dual
          function) by a different method: mean-value-form interval branch and bound, using
          an interval enclosure of the gradient, with a natural-extension fallback near the
          boundary. The check is that max Phi < T for a threshold T.
  Part 4  Tests the reduction "min(c1,c2,c3) <= sum_s p(s) Phi(p_s,q_s)" on random FULL
          one-letter Chong-Motani laws on K_AND. These have random |S|, |U|, |V|, a correlated
          (B, M), and a random compression kernel p(v | s, u, r, yr).
  Part 5  Runs a non-rigorous primal search for the one-letter R_CM(K_AND), to check that the
          dual bound is nearly tight. Its optimiser is then re-evaluated on a full joint law.
  Part 6  Recomputes C(K) (gemini Claim 2) from the closed form and from a primal |S| = 2 law.

Run:  .venv/bin/python attempts/relay-channel/code/audit-2026-12-02/audit_relay_cm.py
"""
import itertools
import math
import random
from fractions import Fraction as F

import mpmath as mp
from mpmath import iv

mp.mp.dps = 60

# ---------------------------------------------------------------------------
# generic entropy machinery on a dict {atom tuple: probability}
# ---------------------------------------------------------------------------

def H(joint, idx):
    """Entropy (bits) of the marginal of the coordinates in idx."""
    marg = {}
    for a, p in joint.items():
        k = tuple(a[i] for i in idx)
        marg[k] = marg.get(k, 0) + p
    tot = mp.mpf(0)
    for p in marg.values():
        if p:
            pm = mp.mpf(p.numerator) / p.denominator if isinstance(p, F) else mp.mpf(p)
            tot -= pm * mp.log(pm, 2)
    return tot


def I(joint, A, B, C=()):
    A, B, C = list(A), list(B), list(C)
    return H(joint, A + C) + H(joint, B + C) - H(joint, A + B + C) - H(joint, C)


# atom layout: 0 s, 1 u, 2 x, 3 r, 4 y, 5 yr, 6 v
S_, U_, X_, R_, Y_, YR_, V_ = range(7)


def cm_constraints(joint):
    pen = I(joint, [YR_], [V_], [S_, U_, X_, R_, Y_])
    c1 = I(joint, [X_, R_], [Y_]) - pen
    c2 = I(joint, [X_], [V_, Y_], [S_, U_, R_]) + I(joint, [U_], [YR_], [S_, R_])
    c3 = (I(joint, [X_], [Y_], [S_, U_, R_]) + I(joint, [U_], [YR_], [S_, R_])
          + I(joint, [R_], [Y_], [S_, U_]) - pen)
    # original CM11 Thm 2 with Q = const, W = S, U' = (S, U):
    c3o = (I(joint, [X_], [V_, Y_], [S_, U_, R_]) + I(joint, [S_, U_], [YR_], [S_, R_])
           + I(joint, [R_], [Y_], [S_, U_]) - I(joint, [YR_], [V_], [S_, U_, R_, Y_]))
    c1o = c1  # Q const: identical
    c2o = c2  # identical after U' = (S, U)
    # Cover-El Gamal Thm 7 third constraint on the same law (I(Xr;Y|W) instead of I(Xr;Y|U,W))
    c3t7 = (I(joint, [X_], [V_, Y_], [S_, U_, R_]) + I(joint, [S_, U_], [YR_], [S_, R_])
            + I(joint, [R_], [Y_], [S_]) - I(joint, [YR_], [V_], [S_, U_, R_, Y_]))
    return dict(pen=pen, c1=c1, c2=c2, c3=c3, c1o=c1o, c2o=c2o, c3o=c3o, c3t7=c3t7)


# ---------------------------------------------------------------------------
# Part 1: channels built from definitions
# ---------------------------------------------------------------------------

def KAND_one_use(x, r):
    """K_AND: x = (b, m), relay input r. Returns {(y, yr): prob}. y = (b+r, m^n), yr = (b*r, n)."""
    b, m = x
    out = {}
    for n in (0, 1):
        key = ((b + r, m ^ n), (b * r, n))
        out[key] = out.get(key, 0) + F(1, 2)
    return out


def K_one_use(x, r):
    b, m = x
    out = {}
    for n in (0, 1):
        key = ((b + r, m ^ n), (b, n))
        out[key] = out.get(key, 0) + F(1, 2)
    return out


def all_policies_two_use():
    """All strictly causal deterministic 2-use relay policies: r1 in {0,1}, r2 = g(z1, n1)
    where (z1, n1) is the relay's first observation. Policies are deduplicated by their
    action table on (b1, n1) (z1 is a function of b1 and r1)."""
    pols = {}
    obs = [(z, n) for z in (0, 1) for n in (0, 1)]
    for r1 in (0, 1):
        for gvals in itertools.product((0, 1), repeat=4):
            g = dict(zip(obs, gvals))
            table = tuple((r1, g[(b1 * r1, n1)]) for b1 in (0, 1) for n1 in (0, 1))
            pols[table] = (r1, g)
    return pols


def super_channel(one_use, policy):
    """Two-use super-channel transition for source super-letter x = (x1, x2) and relay
    policy (r1, g). The relay's second input is computed ONLY from its first observation."""
    r1, g = policy
    table = {}
    for x1 in itertools.product((0, 1), repeat=2):
        for x2 in itertools.product((0, 1), repeat=2):
            out = {}
            for (y1, yr1), p1 in one_use(x1, r1).items():
                r2 = g[yr1]
                for (y2, yr2), p2 in one_use(x2, r2).items():
                    key = ((y1, y2), (yr1, yr2))
                    out[key] = out.get(key, 0) + p1 * p2
            table[(x1, x2)] = out
    return table


GEMINI_POLICIES = [(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]


def gemini_policy_as_g(r1, g0, g1):
    # r2 = g0 if z1 == 0 else g1 (independent of n1)
    return (r1, {(z, n): (g0 if z == 0 else g1) for z in (0, 1) for n in (0, 1)})


# ---------------------------------------------------------------------------
# Part 2: gemini's 2-letter witness
# ---------------------------------------------------------------------------

def witness_joint():
    w = F(3518, 10000)
    pB0 = [F(2737, 10000), F(3272, 10000), F(3861, 10000), F(130, 10000)]  # (b1,b2)=00,01,10,11
    pR0 = [F(v, 10000) for v in (4811, 1826, 28, 3, 2475, 857)]
    p1, q1 = F(5550, 10000), F(6509, 10000)
    bern = lambda p, b: p if b else 1 - p
    pB1 = [bern(p1, b1) * bern(p1, b2) for b1 in (0, 1) for b2 in (0, 1)]
    # S=1: R1, R2 iid Bern(q1) => memoryless policies (r1, r2, r2)
    pR1 = [0] * 6
    for r1 in (0, 1):
        for r2 in (0, 1):
            pR1[GEMINI_POLICIES.index((r1, r2, r2))] += bern(q1, r1) * bern(q1, r2)
    chans = [super_channel(KAND_one_use, gemini_policy_as_g(*pol)) for pol in GEMINI_POLICIES]
    joint = {}
    for s, ps in ((0, w), (1, 1 - w)):
        for bi, (b1, b2) in enumerate(itertools.product((0, 1), repeat=2)):
            if s == 0:
                u, pub = 0, pB0[bi]
            else:
                u, pub = 1 + bi, pB1[bi]
            for m1 in (0, 1):
                for m2 in (0, 1):
                    x = ((b1, m1), (b2, m2))
                    for k in range(6):
                        pr = (pR0 if s == 0 else pR1)[k]
                        if pr == 0 or pub == 0:
                            continue
                        for (y, yr), pc in chans[k][x].items():
                            atom = (s, u, x, k, y, yr, yr)  # V = Y_r^(2)
                            joint[atom] = joint.get(atom, 0) + ps * pub * F(1, 4) * pr * pc
    assert sum(joint.values()) == 1
    return joint


def check_cm_markov(joint):
    """p(s,u) p(x|s,u) p(r|s) W(y,yr|x,r) p(v|s,u,r,yr): check (U,X) _|_ R | S and
    V _|_ (X, Y) | (S, U, R, YR) exactly (values are exact rationals summed in mp)."""
    a = I(joint, [U_, X_], [R_], [S_])
    b = I(joint, [V_], [X_, Y_], [S_, U_, R_, YR_])
    return a, b


# ---------------------------------------------------------------------------
# Part 3: rigorous upper bound on max Phi via mean-value interval B&B
# ---------------------------------------------------------------------------
iv.dps = 30
LN2 = iv.log(2)


def ilog2(x):
    return iv.log(x) / LN2


def eta_enclosure(x):
    """-x log2 x over interval x subset [0,1]; unimodal with peak at 1/e."""
    lo, hi = max(mp.mpf(x.a), mp.mpf(0)), min(mp.mpf(x.b), mp.mpf(1))
    def pt(t):
        return iv.mpf(0) if t == 0 else -iv.mpf(t) * ilog2(iv.mpf(t))
    a, b = pt(lo), pt(hi)
    low = min(a.a, b.a)
    high = max(a.b, b.b)
    if lo <= mp.exp(-1) <= hi:
        high = max(high, (1 / (iv.e * LN2)).b)
    return iv.mpf([low, high])


def h_enclosure(x):
    return eta_enclosure(x) + eta_enclosure(1 - x)


class Dual:
    def __init__(self, theta, r):
        self.th = iv.mpf(theta.numerator) / theta.denominator
        self.L = [-ilog2(iv.mpf(rk.numerator) / rk.denominator) for rk in r]


def mu(p, q):
    return ((1 - p) * (1 - q), p * (1 - q) + (1 - p) * q, p * q)


def phi_natural(D, p, q, lower):
    m = mu(p, q)
    ce = sum((m[k] * D.L[k] for k in range(3)), iv.mpf(0))
    if lower:
        psi = eta_enclosure(m[0]) + eta_enclosure(m[1]) + eta_enclosure(m[2])
    else:
        psi = h_enclosure(q) + q * h_enclosure(p)
    return (1 - D.th) * ce + D.th * psi


def grad(D, p, q, lower):
    """Interval enclosure of grad Phi over the box (p, q intervals); None if log blows up."""
    m = mu(p, q)
    dmp = (-(1 - q), 1 - 2 * q, q)
    dmq = (-(1 - p), 1 - 2 * p, p)
    if lower:
        if any(mk.a <= 0 for mk in m):
            return None
        lg = [ilog2(mk) for mk in m]
        coef = [(1 - D.th) * D.L[k] - D.th * lg[k] for k in range(3)]
        gp = sum((dmp[k] * coef[k] for k in range(3)), iv.mpf(0))
        gq = sum((dmq[k] * coef[k] for k in range(3)), iv.mpf(0))
        return gp, gq
    if p.a <= 0 or p.b >= 1 or q.b >= 1:
        return None
    hp = ilog2((1 - p) / p)
    hq = ilog2((1 - q) / q)
    gp = (1 - D.th) * sum((dmp[k] * D.L[k] for k in range(3)), iv.mpf(0)) + D.th * q * hp
    gq = (1 - D.th) * sum((dmq[k] * D.L[k] for k in range(3)), iv.mpf(0)) + D.th * (hq + h_enclosure(p))
    return gp, gq


def box_ub(D, pL, pU, qL, qU, lower):
    P, Q = iv.mpf([pL, pU]), iv.mpf([qL, qU])
    ub = phi_natural(D, P, Q, lower).b
    g = grad(D, P, Q, lower)
    if g is not None:
        pm, qm = (pL + pU) / 2, (qL + qU) / 2
        c = phi_natural(D, iv.mpf(pm), iv.mpf(qm), lower)
        mv = c + g[0] * (P - pm) + g[1] * (Q - qm)
        ub = min(ub, mv.b)
    return ub


def certify_max_below(D, T, max_boxes=400000):
    """Return number of boxes if max_{[0,1]^2} Phi < T is certified, else raise."""
    stack = [(mp.mpf(0), mp.mpf(1), mp.mpf(0), mp.mpf('0.5'), True),
             (mp.mpf(0), mp.mpf(1), mp.mpf('0.5'), mp.mpf(1), False)]
    n = 0
    while stack:
        pL, pU, qL, qU, lower = stack.pop()
        n += 1
        if n > max_boxes:
            raise RuntimeError('box budget exceeded')
        if box_ub(D, pL, pU, qL, qU, lower) < T:
            continue
        if pU - pL >= qU - qL:
            pm = (pL + pU) / 2
            stack += [(pL, pm, qL, qU, lower), (pm, pU, qL, qU, lower)]
        else:
            qm = (qL + qU) / 2
            stack += [(pL, pU, qL, qm, lower), (pL, pU, qm, qU, lower)]
    return n


def phi_float(theta, r, p, q):
    L = [-math.log2(x) for x in r]
    m = [(1 - p) * (1 - q), p * (1 - q) + (1 - p) * q, p * q]
    ce = sum(m[k] * L[k] for k in range(3))
    hh = lambda t: 0.0 if t <= 0 or t >= 1 else -(t * math.log2(t) + (1 - t) * math.log2(1 - t))
    if q <= 0.5:
        psi = -sum(t * math.log2(t) for t in m if t > 0)
    else:
        psi = hh(q) + q * hh(p)
    return (1 - theta) * ce + theta * psi


# ---------------------------------------------------------------------------
# Part 4: random full 1-letter CM laws on K_AND vs the reduction
# ---------------------------------------------------------------------------

def rand_dist(k, rng):
    v = [rng.random() ** 3 for _ in range(k)]
    s = sum(v)
    return [x / s for x in v]


def random_cm_law_KAND(rng):
    nS, nU, nV = rng.randint(1, 3), rng.randint(1, 4), rng.randint(1, 4)
    pS = rand_dist(nS, rng)
    pU = [rand_dist(nU, rng) for _ in range(nS)]
    X = [(b, m) for b in (0, 1) for m in (0, 1)]
    pX = {(s, u): rand_dist(4, rng) for s in range(nS) for u in range(nU)}
    pR = [rand_dist(2, rng) for _ in range(nS)]
    YR = [(z, n) for z in (0, 1) for n in (0, 1)]
    pV = {(s, u, r, yr): rand_dist(nV, rng) for s in range(nS) for u in range(nU)
          for r in (0, 1) for yr in YR}
    joint = {}
    for s in range(nS):
        for u in range(nU):
            for xi, x in enumerate(X):
                for r in (0, 1):
                    base = pS[s] * pU[s][u] * pX[(s, u)][xi] * pR[s][r]
                    for (y, yr), pc in KAND_one_use(x, r).items():
                        for v in range(nV):
                            pr = base * float(pc) * pV[(s, u, r, yr)][v]
                            atom = (s, u, x, r, y, yr, v)
                            joint[atom] = joint.get(atom, 0) + pr
    # per-state (p_s, q_s)
    ps = []
    for s in range(nS):
        pb = sum(pU[s][u] * (pX[(s, u)][2] + pX[(s, u)][3]) for u in range(nU))
        ps.append((pS[s], pb, pR[s][1]))
    return joint, ps


# ---------------------------------------------------------------------------
# Part 5: primal search for 1-letter R_CM(K_AND)
# ---------------------------------------------------------------------------

def primal_value(params, nS):
    """params -> (w_s, p_s, q_s). Uses the achievable reduced form:
    c1 = H(sum_s w_s mu(p_s,q_s)); c3 = sum_s w_s Psi(p_s,q_s), attained by U = const if q_s <= 1/2
    and U = B if q_s > 1/2, with V = Y_r and uniform independent M."""
    import numpy as np
    raw = np.abs(params[:nS]) + 1e-12
    w = raw / raw.sum()
    p = 1 / (1 + np.exp(-params[nS:2 * nS]))
    q = 1 / (1 + np.exp(-params[2 * nS:3 * nS]))
    mix = np.zeros(3)
    c3 = 0.0
    for s in range(nS):
        m = np.array([(1 - p[s]) * (1 - q[s]), p[s] * (1 - q[s]) + (1 - p[s]) * q[s], p[s] * q[s]])
        mix += w[s] * m
        if q[s] <= 0.5:
            c3 += w[s] * -sum(t * math.log2(t) for t in m if t > 0)
        else:
            hh = lambda t: -(t * math.log2(t) + (1 - t) * math.log2(1 - t))
            c3 += w[s] * (hh(q[s]) + q[s] * hh(p[s]))
    c1 = -sum(t * math.log2(t) for t in mix if t > 0)
    return min(c1, c3), (w, p, q)


def full_joint_from_reduced(w, p, q):
    """Exact CM law on K_AND realising the reduced primal point (as floats)."""
    joint = {}
    for s in range(len(w)):
        useB = q[s] > 0.5
        for b in (0, 1):
            pb = p[s] if b else 1 - p[s]
            u = b if useB else 0
            for m in (0, 1):
                for r in (0, 1):
                    pr = q[s] if r else 1 - q[s]
                    for (y, yr), pc in KAND_one_use((b, m), r).items():
                        atom = (s, u, (b, m), r, y, yr, yr)
                        joint[atom] = joint.get(atom, 0) + w[s] * pb * 0.5 * pr * float(pc)
    return joint


def main():
    print('=== Part 1: super-channel construction ===')
    pols = all_policies_two_use()
    print(f'  distinct strictly causal deterministic 2-use policies on K_AND: {len(pols)}')
    # gemini's 6 policies must be among them, and their g must not depend on n1
    for pol in GEMINI_POLICIES:
        r1, g = gemini_policy_as_g(*pol)
        table = tuple((r1, g[(b1 * r1, n1)]) for b1 in (0, 1) for n1 in (0, 1))
        assert table in pols
        if r1 == 0:
            assert pol[1] == pol[2]
    print('  gemini 6 policies embedded in the strictly causal policy set: OK')

    print('\n=== Part 2: 2-letter witness on K_AND^(2) ===')
    J = witness_joint()
    print(f'  atoms with nonzero mass: {len(J)} ; exact mass = {sum(J.values())}')
    a, b = check_cm_markov(J)
    print(f'  I(U,X;R|S) = {mp.nstr(a, 5)} ; I(V;X,Y|S,U,R,YR) = {mp.nstr(b, 5)}')
    c = cm_constraints(J)
    for k in ('pen', 'c1', 'c2', 'c3', 'c3o', 'c3t7'):
        print(f'  {k:5s}/2 = {mp.nstr(c[k] / 2, 20)}')
    lb2 = min(c['c1'], c['c2'], c['c3']) / 2
    lb2o = min(c['c1o'], c['c2o'], c['c3o']) / 2
    print(f'  (1/2) min(c1,c2,c3) [EGN (7)]    = {mp.nstr(lb2, 20)}')
    print(f'  (1/2) min(c1,c2,c3) [CM11 Thm 2] = {mp.nstr(lb2o, 20)}')

    print('\n=== Part 3: independent rigorous bound on max Phi (mean-value interval B&B) ===')
    theta = F(371567, 10 ** 6)
    r = (F(238655, 10 ** 6), F(470534, 10 ** 6), F(290811, 10 ** 6))
    assert sum(r) == 1
    D = Dual(theta, r)
    # non-rigorous dense grid estimate of the max
    best = (-1, None)
    Ng = 800
    for i in range(Ng + 1):
        pp = i / Ng
        for j in range(Ng + 1):
            qq = j / Ng
            v = phi_float(float(theta), [float(x) for x in r], pp, qq)
            if v > best[0]:
                best = (v, (pp, qq))
    print(f'  grid(801^2) max Phi ~ {best[0]:.10f} at {best[1]}')
    for T in ('1.5240', '1.52330', '1.5232490'):
        nb = certify_max_below(D, mp.mpf(T))
        print(f'  CERTIFIED max Phi < {T}  ({nb} boxes)')

    print('\n=== Part 4: random full 1-letter CM laws on K_AND vs reduction ===')
    rng = random.Random(20261202)
    worst_c3 = -1e9
    worst_min = -1e9
    for t in range(300):
        joint, ps = random_cm_law_KAND(rng)
        cc = cm_constraints(joint)
        mn = float(min(cc['c1'], cc['c2'], cc['c3']))
        psi = 0.0
        phis = 0.0
        for (ws, pb, qs) in ps:
            if qs <= 0.5:
                m = [(1 - pb) * (1 - qs), pb * (1 - qs) + (1 - pb) * qs, pb * qs]
                psi += ws * -sum(x * math.log2(x) for x in m if x > 0)
            else:
                hh = lambda x: 0 if x in (0, 1) else -(x * math.log2(x) + (1 - x) * math.log2(1 - x))
                psi += ws * (hh(qs) + qs * hh(pb))
            phis += ws * phi_float(float(theta), [float(x) for x in r], pb, qs)
        worst_c3 = max(worst_c3, float(cc['c3']) - psi)
        worst_min = max(worst_min, mn - phis)
    print(f'  300 random laws: max(c3 - sum w Psi) = {worst_c3:.3e} ; max(min c - sum w Phi) = {worst_min:.3e}')

    print('\n=== Part 5: primal 1-letter search (non-rigorous) ===')
    import numpy as np
    nprng = np.random.default_rng(7)
    bestp = (-1, None)
    for nS in (2, 3):
        for _ in range(40):
            x = nprng.normal(size=3 * nS) * 1.5
            fx = primal_value(x, nS)[0]
            step = 1.0
            while step > 1e-9:
                improved = False
                for _ in range(40):
                    y = x + step * nprng.normal(size=3 * nS)
                    fy = primal_value(y, nS)[0]
                    if fy > fx:
                        x, fx, improved = y, fy, True
                if not improved:
                    step /= 2
            val, pt = primal_value(x, nS)
            if val > bestp[0]:
                bestp = (val, pt)
    print(f'  best primal min(c1,c3) ~ {bestp[0]:.10f}')
    w, p, q = bestp[1]
    print(f'  w={np.round(w, 5)}, p={np.round(p, 5)}, q={np.round(q, 5)}')
    cc = cm_constraints(full_joint_from_reduced(w, p, q))
    print(f'  full-joint re-evaluation: c1={mp.nstr(cc["c1"], 12)} c2={mp.nstr(cc["c2"], 12)} '
          f'c3={mp.nstr(cc["c3"], 12)}')

    print('\n=== Part 6: channel K (gemini Claim 2) ===')
    h = lambda x: -(x * mp.log(x, 2) + (1 - x) * mp.log(1 - x, 2))
    f1 = lambda a: h(a) + 1 - a
    G = lambda a: 2 * h((1 - mp.sqrt(1 - 2 * a)) / 2)
    lo, hi = mp.mpf(1) / 3, mp.mpf(1) / 2   # f1 - G > 0 at 1/3, < 0 at 1/2 (checked)
    assert f1(lo) > G(lo) and f1(hi) < G(hi)
    for _ in range(190):
        mid = (lo + hi) / 2
        if f1(mid) > G(mid):
            lo = mid
        else:
            hi = mid
    a_star = (lo + hi) / 2
    pst = (1 - mp.sqrt(1 - 2 * a_star)) / 2
    print(f'  alpha* = {mp.nstr(a_star, 16)}, p* = {mp.nstr(pst, 14)}, C(K) = {mp.nstr(f1(a_star), 16)}')
    # primal |S|=2 law on K from definition
    joint = {}
    pf = float(pst)
    for s in (0, 1):
        ps_ = pf if s == 0 else 1 - pf
        for b in (0, 1):
            for m in (0, 1):
                for rr in (0, 1):
                    pr = (ps_ if b else 1 - ps_) * 0.5 * (ps_ if rr else 1 - ps_) * 0.5
                    for (y, yr), pc in K_one_use((b, m), rr).items():
                        atom = (s, b, (b, m), rr, y, yr, yr)
                        joint[atom] = joint.get(atom, 0) + pr * float(pc)
    cc = cm_constraints(joint)
    print(f'  K primal law: c1={mp.nstr(cc["c1"], 12)} c2={mp.nstr(cc["c2"], 12)} '
          f'c3={mp.nstr(cc["c3"], 12)} c3(Thm7 on same law)={mp.nstr(cc["c3t7"], 12)}')
    print(f'  log2 3 - C(K) = {mp.nstr(mp.log(3, 2) - f1(a_star), 10)}')


if __name__ == '__main__':
    main()
