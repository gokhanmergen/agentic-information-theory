#!/usr/bin/env python3
"""Independent audit script for
attempts/primitive-relay-channel-bsc/2026-12-01-gemini-4-neon-disproof-and-exact-slope-one.md

Written from scratch (does not import or copy the wave1-nit scripts). Sections:

  A. Claim 3 (2-letter scheme at p = 2/5): exact rational joint law of (X^2, Y^2, Z^2, J)
     via fractions.Fraction, entropies in 60-digit mpmath and in mpmath.iv; closed forms;
     gap against the linear CF ceiling 1 - h(p) + R0/26.
  B. The AM-GM ceiling  I(U;X|Y) <= s_p I(U;Z|Y)  at p = 2/5 (s_p = 1/26):
     (B1) the claimed closed form of the numerator N(mu - s) versus the direct formula,
     (B2) F'' = I(t)/ln 2 by finite differences,
     (B3) brute-force grid: G(pi, theta) <= 0 and sup_theta ratio <= 1/26.
  C. Claim 1: (C1) the finite-n certificate at (p, delta, K, n) = (0.1, 0.05, 4, 2000)
     recomputed in log-domain mpmath; (C2) exact per-codebook Monte Carlo of Terms 1-3
     with a nonzero Hamming threshold (w_n = 1) and codeword collisions allowed.
  D. Raw-forwarding (no Wyner-Ziv binning) repetition scheme versus the crude CF ceiling
     1 - h(p) + (1 - 2p) R0 (2026-11-26 Claim 2) -- candidate route for a Lean proof that
     uses only the point-to-point DMC coding theorem.

Run:  .venv/bin/python attempts/primitive-relay-channel-bsc/code/audit-2026-12-02/audit_prc_bsc.py
Needs mpmath and numpy only.
"""
from fractions import Fraction as Fr
import itertools
import math
import random

import mpmath as mp
import numpy as np

mp.mp.dps = 50
iv = mp.iv
iv.dps = 50


def h(x):
    x = mp.mpf(x)
    if x <= 0 or x >= 1:
        return mp.mpf(0)
    return -(x * mp.log(x, 2) + (1 - x) * mp.log(1 - x, 2))


def hiv(x):
    return (-x * iv.log(x) - (1 - x) * iv.log(1 - x)) / iv.log(2)


def H_frac(probs):
    """Entropy (bits) of a list of Fractions, in mpmath and in iv."""
    s, si = mp.mpf(0), iv.mpf(0)
    for q in probs:
        if q == 0:
            continue
        qm = mp.mpf(q.numerator) / q.denominator
        s -= qm * mp.log(qm, 2)
        qi = iv.mpf(q.numerator) / q.denominator
        si -= qi * iv.log(qi) / iv.log(2)
    return s, si


# --------------------------------------------------------------------------------------
# A. Claim 3
# --------------------------------------------------------------------------------------
def section_A():
    print("=== A. Claim 3: 2-letter repetition scheme at p = 2/5 (exact rational joint law) ===")
    p = Fr(2, 5)
    W = lambda a, b: p if a != b else 1 - p
    joint = {}  # (x, y1, y2, z1, z2, j) -> prob
    for x in (0, 1):
        for y1, y2, z1, z2 in itertools.product((0, 1), repeat=4):
            pw = Fr(1, 2) * W(x, y1) * W(x, y2) * W(x, z1) * W(x, z2)
            if z1 == z2:
                pj = {z1: Fr(1)}
            else:
                pj = {0: Fr(1, 2), 1: Fr(1, 2)}
            for j, q in pj.items():
                joint[(x, y1, y2, z1, z2, j)] = joint.get((x, y1, y2, z1, z2, j), 0) + pw * q
    assert sum(joint.values()) == 1

    def marg(idx):
        m = {}
        for k, v in joint.items():
            kk = tuple(k[i] for i in idx)
            m[kk] = m.get(kk, 0) + v
        return list(m.values())

    HX, HXi = H_frac(marg([0]))
    HYJ, HYJi = H_frac(marg([1, 2, 5]))
    HXYJ, HXYJi = H_frac(marg([0, 1, 2, 5]))
    HY, HYi = H_frac(marg([1, 2]))
    HYZ, HYZi = H_frac(marg([1, 2, 3, 4]))
    HYZJ, HYZJi = H_frac(marg([1, 2, 3, 4, 5]))
    R = (HX + HYJ - HXYJ) / 2                       # (1/2) I(X^2; Y^2, J)  (X^2 = (X, X))
    R0 = (HYZ + HYJ - HY - HYZJ) / 2                # (1/2) I(Z^2; J | Y^2)
    Ri = (HXi + HYJi - HXYJi) / 2
    R0i = (HYZi + HYJi - HYi - HYZJi) / 2
    # closed forms of the attempt
    R_cf = (1 - mp.mpf(7) / 25 * h(mp.mpf(8) / 35) - mp.mpf(18) / 25 * h(mp.mpf(2) / 5)) / 2
    R0_cf = mp.mpf(13) / 50 * h(mp.mpf(6) / 13)
    print(f"  R  = {mp.nstr(R, 25)}   closed form diff = {mp.nstr(R - R_cf, 3)}")
    print(f"  R0 = {mp.nstr(R0, 25)}   closed form diff = {mp.nstr(R0 - R0_cf, 3)}")
    base = 1 - h(mp.mpf(2) / 5)
    gap = R - (base + R0 / 26)
    gap_i = Ri - (1 - hiv(iv.mpf(2) / 5) + R0i / 26)
    rational = (mp.mpf(16) / 25 * h(mp.mpf(2) / 5) - mp.mpf(7) / 50 * h(mp.mpf(8) / 35)
                - mp.mpf(1) / 100 * h(mp.mpf(6) / 13) - mp.mpf(1) / 2)
    print(f"  1 - h(2/5)                 = {mp.nstr(base, 20)}")
    print(f"  gap R - (1-h+R0/26)        = {mp.nstr(gap, 20)}")
    print(f"  rational-entropy expression = {mp.nstr(rational, 20)}")
    print(f"  iv enclosure of gap        = [{mp.nstr(gap_i.a, 15)}, {mp.nstr(gap_i.b, 15)}]")
    assert gap_i.a > mp.mpf('0.002879333')
    print(f"  slope (R - (1-h))/R0       = {mp.nstr((R - base) / R0, 12)}  vs s_p = 1/26 = {mp.nstr(mp.mpf(1)/26, 12)}")
    # crude CF ceiling 1 - h + k R0 with k = 1/5 does NOT suffice here
    print(f"  crude ceiling 1-h+(1/5)R0  = {mp.nstr(base + R0 / 5, 12)}  (> R: crude bound insufficient at p=2/5)")
    return R, R0


# --------------------------------------------------------------------------------------
# B. AM-GM ceiling at p = 2/5
# --------------------------------------------------------------------------------------
def v(t):
    return t * (1 - t)


def B_quantities(p, pi, t):
    k = 1 - 2 * p
    s = k ** 2 / (1 + k ** 2)
    mu = p + k * pi
    r0 = pi * p / (1 - mu)
    r1 = pi * (1 - p) / mu
    alpha = v(pi) / v(mu)
    x = r0 + t * (r1 - r0)
    y = p + k * x
    return k, s, mu, alpha, x, y, r0, r1


def section_B():
    print("\n=== B. AM-GM ceiling I(U;X|Y) <= s_p I(U;Z|Y) at p = 2/5 ===")
    p = mp.mpf(2) / 5
    rng = random.Random(7)
    # B1: closed form of N(mu - s)
    worst = mp.mpf(0)
    for _ in range(2000):
        pi = mp.mpf(rng.uniform(1e-3, 0.5))
        t = mp.mpf(rng.uniform(1e-3, 1 - 1e-3))
        k, s, mu, alpha, x, y, r0, r1 = B_quantities(p, pi, t)
        assert abs((r1 - r0) - k * alpha) < mp.mpf(10) ** -50
        N_direct = (1 + k ** 2) * alpha ** 2 * v(t) * v(y) - k ** 2 * alpha ** 2 * v(t) * v(x) - v(x) * v(y)
        w = p * (1 - p)
        dl = mp.mpf(1) / 2 - pi
        ss = mu - t
        q = 1 - 2 * k * dl * ss / v(mu)
        N_claim = alpha * w ** 2 * (2 * k ** 3 * alpha * dl * ss / (w * v(mu)) * v(t) - 4 * alpha * ss ** 2
                                    - 4 * dl ** 2 / v(mu) * v(t) - (4 * dl ** 2 + alpha * k ** 2 * q) / v(mu) * ss ** 2)
        worst = max(worst, abs(N_direct - N_claim))
    print(f"  B1: max |N_direct - N_claimed| over 2000 random (pi,t): {mp.nstr(worst, 5)}")
    assert worst < mp.mpf(10) ** -40

    # B2: (ln 2) F''(t) = I(t) = k^2 a^2/v(x) - (1-s) k^4 a^2/v(y) - s/v(t)
    def d(a, b):
        return a * mp.log(a / b, 2) + (1 - a) * mp.log((1 - a) / (1 - b), 2)

    worst2 = mp.mpf(0)
    for _ in range(200):
        pi = mp.mpf(rng.uniform(0.01, 0.5))
        t = mp.mpf(rng.uniform(0.02, 0.98))
        k, s, mu, alpha, x, y, r0, r1 = B_quantities(p, pi, t)

        def F(th):
            _, _, _, _, xx, yy, _, _ = B_quantities(p, pi, th)
            return d(xx, pi) - (1 - s) * d(yy, mu) - s * d(th, mu)

        F2 = mp.diff(F, t, 2)
        I = k ** 2 * alpha ** 2 / v(x) - (1 - s) * k ** 4 * alpha ** 2 / v(y) - s / v(t)
        N_direct = (1 + k ** 2) * alpha ** 2 * v(t) * v(y) - k ** 2 * alpha ** 2 * v(t) * v(x) - v(x) * v(y)
        I2 = k ** 2 / (1 + k ** 2) * N_direct / (v(t) * v(x) * v(y))
        worst2 = max(worst2, abs(F2 * mp.log(2) - I), abs(I - I2))
    print(f"  B2: max |ln2*F'' - I|, |I - k^2/(1+k^2) N/(v v v)|: {mp.nstr(worst2, 5)}")
    assert worst2 < mp.mpf(10) ** -30

    # B3: brute-force grid in double precision
    pf = 0.4
    k = 1 - 2 * pf
    s = k * k / (1 + k * k)

    def dn(a, b):
        a = np.clip(a, 1e-300, 1 - 1e-16)
        return (a * np.log2(a / b) + (1 - a) * np.log2((1 - a) / (1 - b)))

    maxG, maxratio = -1.0, 0.0
    th = np.linspace(1e-9, 1 - 1e-9, 20001)
    for pi in np.concatenate([np.linspace(1e-4, 0.5, 1000), [0.5]]):
        mu = pf + k * pi
        r0 = pi * pf / (1 - mu)
        r1 = pi * (1 - pf) / mu
        x = r0 + th * (r1 - r0)
        y = pf + k * x
        G = dn(x, pi) - (1 - s) * dn(y, mu) - s * dn(th, mu)
        maxG = max(maxG, float(G.max()))
        num = dn(x, pi) - dn(y, mu)
        den = dn(th, mu) - dn(y, mu)
        mask = den > 1e-9
        maxratio = max(maxratio, float((num[mask] / den[mask]).max()))
    print(f"  B3: max_(pi,theta) G = {maxG:.3e} (should be <= ~0);  max ratio = {maxratio:.10f} vs 1/26 = {1/26:.10f}")
    assert maxG < 1e-12 and maxratio <= 1 / 26 + 1e-9


# --------------------------------------------------------------------------------------
# C. Claim 1
# --------------------------------------------------------------------------------------
def section_C1(p_s='0.1', delta_s='0.05', K=4, n=2000):
    print(f"\n=== C1. Claim 1 finite-n bound recomputed (log-domain mpmath), p={p_s}, delta={delta_s}, K={K}, n={n} ===")
    p, delta = mp.mpf(p_s), mp.mpf(delta_s)
    c = mp.log((1 - p) / p, 2)
    t0 = p - delta / c
    Rc = 1 - h(p) + delta
    M = int(mp.floor(mp.power(2, n * Rc)))
    w0 = int(mp.floor(n * t0))
    wn = w0 - K
    logb = [mp.log(mp.binomial(n, w), 2) + w * mp.log(p, 2) + (n - w) * mp.log(1 - p, 2) for w in range(n + 1)]
    b = [mp.power(2, lb) for lb in logb]
    assert abs(mp.fsum(b) - 1) < mp.mpf(10) ** -40
    phit = mp.fsum(b[: wn + 1])
    vol = sum(math.comb(n, w) for w in range(wn + 1))
    pfalse = mp.mpf(M - 1) * vol / mp.power(2, n)          # (M-1) suffices; attempt uses M
    eps = pfalse / phit
    log2M = mp.log(M, 2)
    T2 = mp.fsum(b[w] * mp.log(1 + mp.power(2, n - log2M + w * mp.log(p, 2) + (n - w) * mp.log(1 - p, 2)), 2)
                 for w in range(n + 1))
    T1 = phit * (log2M - n * (1 - h(p)) - h(eps) - eps * log2M) - h(pfalse)
    T3 = h(phit) + phit * (log2M - n * (1 - h(p)) + T2 + h(eps) + eps * mp.log(M + 1, 2)) + h(pfalse) + pfalse * log2M
    slope = (T1 - T2) / T3
    k = 1 - 2 * p
    sp = k ** 2 / (1 + k ** 2)
    print(f"  M = 2^{mp.nstr(log2M, 10)}, w0 = {w0}, w_n = {wn}, p_hit = {mp.nstr(phit, 8)}, eps_false = {mp.nstr(eps, 6)} (<= 2^-cK = {mp.nstr(mp.power(2, -c*K), 6)})")
    print(f"  Term1 >= {mp.nstr(T1, 10)}, Term2 <= {mp.nstr(T2, 10)}, Term3 <= {mp.nstr(T3, 10)}")
    print(f"  slope lower bound = {mp.nstr(slope, 10)}   (attempt: 0.608112862;  s_p = {mp.nstr(sp, 9)};  crude k = {mp.nstr(k, 3)})")
    mu = T1 - T2 - sp * T3
    print(f"  R0_min (lambda = s_p) = {mp.nstr(mu / ((1 - sp) * n), 6)}   (attempt: 6.5758e-5)")
    muk = T1 - T2 - k * T3
    print(f"  beats crude ceiling 1-h+(1-2p)R0 too: mu_k = {mp.nstr(muk, 6)} > 0 -> {muk > 0}")
    # asymptotic formula delta/(delta + d(t0||p))
    dd = t0 * mp.log(t0 / p, 2) + (1 - t0) * mp.log((1 - t0) / (1 - p), 2)
    print(f"  asymptotic limit delta/(delta+d(t0||p)) = {mp.nstr(delta / (delta + dd), 10)}")
    return slope


def section_C2(n=10, p=0.15, M=12, wn=1, trials=400, seed=11):
    print(f"\n=== C2. Exact per-codebook check of Terms 1-3 (n={n}, p={p}, M={M}, w_n={wn}, {trials} codebooks) ===")
    rng = np.random.default_rng(seed)
    N = 1 << n
    pop = np.array([bin(i).count('1') for i in range(N)])
    Wt = (p ** pop) * ((1 - p) ** (n - pop))   # W(y|x) = Wt[x ^ y]
    idx = np.arange(N)

    def H(a):
        a = a[a > 0]
        return float(-(a * np.log2(a)).sum())

    I_list, D_list, HJ_list = [], [], []
    ball = pop <= wn
    for _ in range(trials):
        cw = rng.integers(0, N, size=M)       # i.i.d. uniform, collisions allowed
        Wcw = Wt[cw[:, None] ^ idx[None, :]]  # M x N : W(y|x_u)
        # relay map f(z): unique m with d(x_m, z) <= wn, else erasure (index M)
        inball = ball[cw[:, None] ^ idx[None, :]]  # M x N
        cnt = inball.sum(axis=0)
        f = np.where(cnt == 1, inball.argmax(axis=0), M)
        Pj_u = np.zeros((M, M + 1))
        for j in range(M + 1):
            Pj_u[:, j] = (Wcw * (f == j)[None, :]).sum(axis=1)
        Puyj = (Wcw[:, :, None] * Pj_u[:, None, :]) / M          # u, y, j
        Py = Puyj.sum(axis=(0, 2))
        Pyj = Puyj.sum(axis=0)
        Puy = Puyj.sum(axis=2)
        I = H(Puy.ravel()) - H(Py) - H(Puyj.ravel()) + H(Pyj.ravel())
        D = float((Py * np.log2(Py * N)).sum())
        HJ = H(Pyj.ravel()) - H(Py)
        I_list.append(I); D_list.append(D); HJ_list.append(HJ)
    b = np.array([math.comb(n, w) * p ** w * (1 - p) ** (n - w) for w in range(n + 1)])
    phit = b[: wn + 1].sum()
    vol = sum(math.comb(n, w) for w in range(wn + 1))
    pfalse = (M - 1) * vol / N
    eps = pfalse / phit
    h2 = lambda x: 0.0 if x <= 0 or x >= 1 else -(x * math.log2(x) + (1 - x) * math.log2(1 - x))
    T2 = sum(b[w] * math.log2(1 + N / M * p ** w * (1 - p) ** (n - w)) for w in range(n + 1))
    hp = h2(p)
    T1 = phit * (math.log2(M) - n * (1 - hp) - h2(min(eps, .5)) - eps * math.log2(M)) - h2(min(pfalse, .5))
    T3 = h2(phit) + phit * (math.log2(M) - n * (1 - hp) + T2 + h2(min(eps, .5)) + eps * math.log2(M + 1)) \
        + h2(min(pfalse, .5)) + pfalse * math.log2(M)
    mI, mD, mH = np.mean(I_list), np.mean(D_list), np.mean(HJ_list)
    se = lambda a: np.std(a) / math.sqrt(len(a))
    print(f"  p_hit = {phit:.4f}, P_ub(A_false) = {pfalse:.4f}, eps = {eps:.4f}")
    print(f"  E I(U;J|Y,C) = {mI:.5f} +- {se(I_list):.5f}  >=  Term1 LB {T1:.5f}")
    print(f"  E D(P_Y|C||U) = {mD:.5f} +- {se(D_list):.5f}  <=  Term2 UB {T2:.5f}")
    print(f"  E H(J|Y,C)   = {mH:.5f} +- {se(HJ_list):.5f}  <=  Term3 UB {T3:.5f}")
    assert mI >= T1 and mD <= T2 and mH <= T3


# --------------------------------------------------------------------------------------
# D. Raw forwarding (no binning): repetition-L code, relay forwards 1 raw majority bit
# --------------------------------------------------------------------------------------
def raw_rep(p, L):
    """X ~ Bern(1/2) repeated L times; J = majority(Z^L) (ties -> fair coin); R0 = 1/L exactly.
    Returns (I(X; Y^L, J) in bits, k, s_p)."""
    p = mp.mpf(p)
    # q = P(J != X)
    q = mp.fsum(mp.binomial(L, w) * p ** w * (1 - p) ** (L - w) * (1 if 2 * w > L else (mp.mpf(1) / 2 if 2 * w == L else 0))
                for w in range(L + 1))
    # sufficient statistic of Y^L: weight w; P(w | X=0) = Bin(L,p)(w), P(w|X=1) = Bin(L,1-p)(w)
    I = mp.mpf(0)
    for w in range(L + 1):
        a0 = mp.binomial(L, w) * p ** w * (1 - p) ** (L - w)
        a1 = mp.binomial(L, w) * (1 - p) ** w * p ** (L - w)
        for j in (0, 1):
            e0 = a0 * ((1 - q) if j == 0 else q)
            e1 = a1 * (q if j == 0 else (1 - q))
            tot = (e0 + e1) / 2
            for e in (e0, e1):
                if e > 0:
                    I += e / 2 * mp.log(e / 2 / (tot / 2), 2)
    k = 1 - 2 * p
    return I, k, k ** 2 / (1 + k ** 2)


def raw_rep_float(p, L):
    """Fast float64 version of raw_rep (log-space binomials), used only to locate the best L."""
    w = np.arange(L + 1)
    lc = np.array([math.lgamma(L + 1) - math.lgamma(i + 1) - math.lgamma(L - i + 1) for i in w])
    a0 = np.exp(lc + w * math.log(p) + (L - w) * math.log(1 - p))
    a1 = np.exp(lc + w * math.log(1 - p) + (L - w) * math.log(p))
    q = float((a0 * np.where(2 * w > L, 1.0, np.where(2 * w == L, 0.5, 0.0))).sum())
    I = 0.0
    for j in (0, 1):
        e0 = a0 * ((1 - q) if j == 0 else q)
        e1 = a1 * (q if j == 0 else (1 - q))
        tot = e0 + e1
        for e in (e0, e1):
            m = e > 0
            I += float((e[m] / 2 * np.log2(2 * e[m] / tot[m])).sum())
    return I


def section_D():
    print("\n=== D. Raw-forwarding repetition scheme (relay sends 1 raw bit per L uses, R0 = 1/L) ===")
    print("    gain := I(X;Y^L,J) - L(1-h(p)); beats crude CF ceiling 1-h+(1-2p)R0 iff gain > k;")
    print("    beats AM-GM/s_p ceiling 1-h+s_p R0 iff gain > s_p  (L located in float64, value re-done in mpmath)")
    for p in ['0.40', '0.42', '0.44', '0.45', '0.46', '0.47', '0.48', '0.49']:
        pf = float(p)
        kf = 1 - 2 * pf
        Lmax = int(4 / kf ** 2) + 10
        hp = -(pf * math.log2(pf) + (1 - pf) * math.log2(1 - pf))
        Lbest = max(range(1, Lmax), key=lambda L: raw_rep_float(pf, L) - L * (1 - hp))
        I, k, sp = raw_rep(p, Lbest)
        gain = I - Lbest * (1 - h(mp.mpf(p)))
        L = Lbest
        print(f"  p={p}: best L={L:4d}, gain={mp.nstr(gain, 8)}, k={mp.nstr(k, 4)}, s_p={mp.nstr(sp, 6)}, "
              f"beats crude: {gain > k}, beats s_p: {gain > sp}")


def section_E():
    """Grid sanity check of the s_p ceiling for p < p0 (2026-11-30 Claim 3, which Claim 1's explicit
    p = 0.05 / 0.1 intervals rely on): max_theta G_{s_p,pi}(theta) <= d(mu || 1/2) for all pi."""
    print("\n=== E. Grid check of 2026-11-30 Claim 3 (G <= d(mu||1/2)) at small p ===")
    th = np.linspace(1e-9, 1 - 1e-9, 40001)

    def dn(a, b):
        a = np.clip(a, 1e-300, 1 - 1e-16)
        return (a * np.log2(a / b) + (1 - a) * np.log2((1 - a) / (1 - b)))

    for pf in [0.01, 0.03, 0.05, 0.0937, 0.1, 0.2]:
        k = 1 - 2 * pf
        s = k * k / (1 + k * k)
        worst = -1.0
        for pi in np.linspace(1e-4, 0.5, 2000):
            mu = pf + k * pi
            r0 = pi * pf / (1 - mu)
            r1 = pi * (1 - pf) / mu
            x = r0 + th * (r1 - r0)
            y = pf + k * x
            G = dn(x, pi) - (1 - s) * dn(y, mu) - s * dn(th, mu)
            worst = max(worst, float(G.max() - dn(np.array([mu]), 0.5)[0]))
        print(f"  p={pf}: max_(pi,theta) [G - d(mu||1/2)] = {worst:.3e}")
        assert worst < 1e-10


if __name__ == '__main__':
    section_E()
    section_A()
    section_B()
    section_C1()
    section_C2()
    section_D()
    print("\nAUDIT SCRIPT COMPLETED (all asserts passed)")
