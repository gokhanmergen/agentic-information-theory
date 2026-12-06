#!/usr/bin/env python3
"""Referee checks for attempts/universal-lossy-redundancy/2026-12-02-codex-solve-first.md.

Each section evaluates an exact combinatorial formula used in that proof, at
growing blocklength n, and prints a normalized quantity that the proof claims is
bounded (above, or above and below) uniformly in n.  Floating-point evaluation
uses log-factorials (math.lgamma) and log-sum-exp; distortion thresholds
floor(n D) are computed with exact rationals.  Section 0 cross-checks the fast
routines against brute-force enumeration with Python integers at small n.

Equation numbers refer to the solve-first attempt.

  A  (5) lower bound, m = 2:  pi(p) * sqrt(n) * 2^{n r(p)} over ALL n-types p in
     K = {p_i >= b + delta/2}, with the attempt's rounded reproduction type q(p)
     (first m-1 counts of n q*(p) rounded to multiples of ceil(sqrt n)).
  B  (5) lower bound, m = 3: same quantity for fixed sources (types round(nP)).
  C  (7)-(8), m = 2: n * max_{centre y, unit slab k} #{x in ball(y, nD), V in K1,
     floor(nH(V)) = k} / 2^{n B_D}; compared with sqrt(n) * |ball| / 2^{n B_D}.
  D  (7)-(8), m = 3: the same slab count over a grid of centre types, from the exact
     law of (type, distance) under the backward channel (3-D convolution).
  E  (9): max_v sum_{P in G_n} 2^{-n D(v||P)} (bounded) and |G_n| / n^{(m-1)/2}.
  F  (4): n (H(P) - E H(V)) <= (m-1)/ln 2, m = 2, exact binomial expectation.

Parameters (all fixed here):
  m = 2: D = 1/10, delta = 3/20 (class P_i >= 1/4), K = {p_i >= 0.175},
         K1 = {V_0 in [0.30, 0.40]} (Section C).
  m = 3: D = 1/5, b = 1/10, delta = 1/10 (class P_i >= 1/5), K = {p_i >= 0.15};
         Section B sources (1/3,1/3,1/3), (0.25,0.33,0.42), (0.16,0.34,0.50);
         Section D K1 = Euclidean ball of radius 0.05 about P* = (0.18, 0.30, 0.52)
         (regular region: coordinates >= 0.139 > b, pairwise gaps >= 0.049);
         Section E box of half-side 0.05 about (0.25, 0.33) (m = 2: about 0.35).

Usage: python3 referee_solve_first_checks.py        (about 45 seconds)
The printed output is reproduced in the attempt file
2026-12-06-claude-opus-5-5-referee.md.
"""

import itertools
import math
from fractions import Fraction

import numpy as np
from scipy.signal import fftconvolve

LN2 = math.log(2.0)
NMAX = 70000
LF = np.array([math.lgamma(i + 1.0) for i in range(NMAX + 1)])  # ln k!


def h2(p):
    if p <= 0 or p >= 1:
        return 0.0
    return -(p * math.log2(p) + (1 - p) * math.log2(1 - p))


def H(v):
    return -sum(x * math.log2(x) for x in v if x > 0)


def ceil_sqrt(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def round_to_multiple(x, g):
    """Nearest multiple of g to the real x, ties rounded up (a fixed rule)."""
    return g * math.floor(x / g + 0.5)


def logsumexp(a):
    a = np.asarray(a, dtype=float)
    if a.size == 0:
        return -math.inf
    mx = a.max()
    if not np.isfinite(mx):
        return -math.inf
    return mx + math.log(np.exp(a - mx).sum())


# ---------------------------------------------------------------- coverage

def log_pi_m2(n, k, w, T):
    """ln P(d_H(x, Y) <= T): x has k zeros, Y uniform with w zeros (letter 0)."""
    a = np.arange(max(0, k + w - n), min(k, w) + 1)
    a = a[k + w - 2 * a <= T]
    if a.size == 0:
        return -math.inf
    terms = (LF[k] - LF[a] - LF[k - a] + LF[n - k] - LF[w - a] - LF[n - k - w + a]
             - (LF[n] - LF[w] - LF[n - w]))
    return logsumexp(terms)


def log_pi_m3(r, c, T):
    """ln P(d_H(x,Y) <= T): x has letter counts r, Y uniform on the type class c."""
    n = sum(r)
    const = sum(LF[x] for x in r) + sum(LF[y] for y in c) - LF[n]
    acc = []
    J10, J11 = np.meshgrid(np.arange(r[1] + 1), np.arange(r[1] + 1), indexing="ij")
    J10, J11 = J10.ravel(), J11.ravel()
    ok1 = J10 + J11 <= r[1]
    J10, J11 = J10[ok1], J11[ok1]
    for J00 in range(min(r[0], c[0]) + 1):
        for J01 in range(min(r[0] - J00, c[1]) + 1):
            J02 = r[0] - J00 - J01
            J12 = r[1] - J10 - J11
            J20 = c[0] - J00 - J10
            J21 = c[1] - J01 - J11
            J22 = r[2] - J20 - J21
            ok = (J12 >= 0) & (J20 >= 0) & (J21 >= 0) & (J22 >= 0) & (c[2] - J02 - J12 == J22)
            mism = n - J00 - J11 - J22
            ok &= mism <= T
            if not ok.any():
                continue
            s = (LF[J00] + LF[J01] + LF[J02] + LF[J10[ok]] + LF[J11[ok]] + LF[J12[ok]]
                 + LF[J20[ok]] + LF[J21[ok]] + LF[J22[ok]])
            acc.append(const - s)
    if not acc:
        return -math.inf
    return logsumexp(np.concatenate(acc))


def q_round(p_counts, n, b, s):
    """The attempt's reproduction type: round the first m-1 counts of n q*(p)."""
    g = ceil_sqrt(n)
    m = len(p_counts)
    c = [int(round_to_multiple((x - n * b) / s, g)) for x in p_counts[: m - 1]]
    c.append(n - sum(c))
    return c


# ---------------------------------------------------------------- brute force

def brute_pi(r, c, T):
    """Exact Fraction coverage probability by enumerating Y in T(c)."""
    n = sum(r)
    x = []
    for letter, cnt in enumerate(r):
        x += [letter] * cnt
    letters = []
    for letter, cnt in enumerate(c):
        letters += [letter] * cnt
    good = tot = 0
    for y in set(itertools.permutations(letters)):
        tot += 1
        if sum(1 for i in range(n) if x[i] != y[i]) <= T:
            good += 1
    return Fraction(good, tot)


def brute_slab_counts(m, n, ycounts, T, inK1, slab_of):
    """{slab k: #{x : d(x,y) <= T, type(x) in K1, floor(nH) = k}} by enumeration."""
    y = []
    for letter, cnt in enumerate(ycounts):
        y += [letter] * cnt
    out = {}
    for x in itertools.product(range(m), repeat=n):
        if sum(1 for i in range(n) if x[i] != y[i]) > T:
            continue
        v = tuple(x.count(a) for a in range(m))
        if not inK1(v):
            continue
        k = slab_of(v)
        out[k] = out.get(k, 0) + 1
    return out


# ---------------------------------------------------------------- slab counts

def slab_m2(n, D, K1, ns_range=None):
    """Section C quantities for one n.  Returns (max normalized slab count * n,
    argmax centre count n0, sqrt(n) * ball / 2^{nB_D})."""
    T = math.floor(n * D)
    Df = float(D)
    BD = h2(Df)
    lo, hi = K1
    v_all = np.arange(n + 1)
    Hn = np.array([n * h2(v / n) for v in v_all])
    slab = np.floor(Hn).astype(int)
    inK1 = (v_all >= lo * n) & (v_all <= hi * n)
    f = np.arange(T + 1)
    best, best_n0 = 0.0, None
    for n0 in range(max(0, math.floor(lo * n) - T), min(n, math.ceil(hi * n) + T) + 1):
        n1 = n - n0
        f0 = f[f <= n0][:, None]
        f1 = f[f <= n1][None, :]
        tot = f0 + f1
        ok = tot <= T
        v = n0 - f0 + f1  # number of zeros in x
        ok = ok & inK1[np.clip(v, 0, n)]
        if not ok.any():
            continue
        lc = (LF[n0] - LF[f0] - LF[n0 - f0]) + (LF[n1] - LF[f1] - LF[n1 - f1])
        lc = lc - n * BD * LN2
        vals = np.where(ok, np.exp(np.where(ok, lc, -np.inf)), 0.0)
        ks = slab[np.clip(v, 0, n)]
        ks = np.broadcast_to(ks, vals.shape)[ok]
        w = vals[ok]
        kmin = ks.min()
        sums = np.bincount(ks - kmin, weights=w)
        mx = sums.max()
        if mx > best:
            best, best_n0 = mx, n0
    t = np.arange(T + 1)
    lball = LF[n] - LF[t] - LF[n - t] - n * BD * LN2
    ball = math.sqrt(n) * float(np.exp(lball).sum())
    return n * best, best_n0, ball


def type_time_law_m3(n, ycounts, D, T):
    """P[v0, v1, t] = Pr(type counts (v0, v1, n-v0-v1), distance t) for t <= T
    under the backward channel W(x|y) = 1-D (x = y), D/2 otherwise, from centre
    counts ycounts.  Exact convolution, evaluated by FFT."""
    b = D / 2.0
    arr = None
    for cidx, nc in enumerate(ycounts):
        ker = np.zeros((nc + 1, nc + 1, T + 1))
        k0, k1 = np.meshgrid(np.arange(nc + 1), np.arange(nc + 1), indexing="ij")
        k2 = nc - k0 - k1
        kk = (k0, k1, k2)
        e = nc - kk[cidx]
        ok = (k2 >= 0) & (e <= T)
        k0, k1, k2, e = k0[ok], k1[ok], k2[ok], e[ok]
        lp = (LF[nc] - LF[k0] - LF[k1] - LF[k2]
              + (nc - e) * math.log(1 - D) + e * math.log(b))
        ker[k0, k1, e] = np.exp(lp)
        if arr is None:
            arr = ker
        else:
            arr = fftconvolve(arr, ker)[: n + 1, : n + 1, : T + 1]
            arr[arr < 0] = 0.0
    out = np.zeros((n + 1, n + 1, T + 1))
    s0, s1, s2 = arr.shape
    out[: min(s0, n + 1), : min(s1, n + 1), : min(s2, T + 1)] = arr[: n + 1, : n + 1, : T + 1]
    return out


def slab_m3(n, D, Pstar, rad, ytypes):
    Df = float(D)
    T = math.floor(n * D)
    BD = h2(Df) + Df * math.log2(2)
    rho = math.log2((1 - Df) / (Df / 2))
    nD = n * Df
    v0, v1 = np.meshgrid(np.arange(n + 1), np.arange(n + 1), indexing="ij")
    v2 = n - v0 - v1
    valid = v2 >= 0
    dist2 = ((v0 / n - Pstar[0]) ** 2 + (v1 / n - Pstar[1]) ** 2 + (v2 / n - Pstar[2]) ** 2)
    inK1 = valid & (dist2 <= rad ** 2)
    Hn = np.zeros_like(dist2)
    for arrv in (v0, v1, v2):
        p = np.where(valid & (arrv > 0), arrv / n, 1.0)
        Hn -= n * p * np.log2(p)
    slab = np.floor(Hn).astype(int)
    tw = 2.0 ** (-(nD - np.arange(T + 1)) * rho)  # count / 2^{nB_D} = Prob * tw
    best_slab, best_k1, arg = 0.0, 0.0, None
    for yc in ytypes:
        Pvt = type_time_law_m3(n, yc, Df, T)
        wsum = Pvt @ tw  # shape (n+1, n+1): normalized count by type
        ks = slab[inK1]
        w = wsum[inK1]
        if w.size == 0:
            continue
        kmin = ks.min()
        sums = np.bincount(ks - kmin, weights=w)
        if sums.max() > best_slab:
            best_slab, arg = sums.max(), yc
        best_k1 = max(best_k1, w.sum())
    t = np.arange(T + 1)
    lball = (LF[n] - LF[t] - LF[n - t] + t * math.log(2) - n * BD * LN2)
    ball = math.sqrt(n) * float(np.exp(lball).sum())
    return n * best_slab, arg, math.sqrt(n) * best_k1, ball, BD


# ---------------------------------------------------------------- mixture

def mixture_m2(n, Pc, half):
    """Return (max_v sum_{P in G_n} 2^{-n D(v||P)}, |G_n| / n^{1/2})."""
    g = ceil_sqrt(n)
    js = np.arange(-math.floor(half * g), math.floor(half * g) + 1)
    P = Pc + js / g
    v = np.arange(math.floor((Pc - half) * n), math.ceil((Pc + half) * n) + 1)[:, None] / n
    kl = v * np.log(v / P) + (1 - v) * np.log((1 - v) / (1 - P))
    return float(np.exp(-n * kl).sum(axis=1).max()), len(js) / math.sqrt(n)


def mixture_m3(n, Pc, half):
    """Return (max_v sum_{P in G_n} 2^{-n D(v||P)}, |G_n| / n)."""
    g = ceil_sqrt(n)
    js = np.arange(-math.floor(half * g), math.floor(half * g) + 1)
    lo = [math.floor((Pc[i] - half) * n) for i in range(2)]
    hi = [math.ceil((Pc[i] + half) * n) for i in range(2)]
    a, c = np.meshgrid(np.arange(lo[0], hi[0] + 1), np.arange(lo[1], hi[1] + 1), indexing="ij")
    v = (a / n, c / n, 1 - (a + c) / n)
    acc = np.zeros(a.shape)
    for j0 in js:
        for j1 in js:
            P = (Pc[0] + j0 / g, Pc[1] + j1 / g)
            P = (P[0], P[1], 1 - P[0] - P[1])
            kl = sum(vi * np.log(vi / Pi) for vi, Pi in zip(v, P))
            acc += np.exp(-n * kl)
    return float(acc.max()), len(js) ** 2 / n


# ---------------------------------------------------------------- main

def main():
    np.set_printoptions(precision=4)
    # ---------------- Section 0: brute-force cross-checks
    print("== Section 0: brute-force cross-checks ==")
    for r, c, T in [((3, 4), (4, 3), 2), ((5, 4), (3, 6), 3), ((2, 3, 3), (3, 3, 2), 3),
                    ((3, 2, 4), (2, 4, 3), 4)]:
        ex = brute_pi(r, c, T)
        if len(r) == 2:
            fast = math.exp(log_pi_m2(sum(r), r[0], c[0], T))
        else:
            fast = math.exp(log_pi_m3(r, c, T))
        print(f"pi r={r} c={c} T={T}: brute={float(ex):.12f} fast={fast:.12f}")
        assert abs(float(ex) - fast) < 1e-9
    # slab counts m = 3, n = 10, D = 1/5 (T = 2)
    n, D = 10, Fraction(1, 5)
    T = math.floor(n * D)
    Pstar, rad = (0.25, 0.33, 0.42), 0.15  # wide K1 so that the check is non-trivial
    inK1 = lambda v: sum((v[i] / n - Pstar[i]) ** 2 for i in range(3)) <= rad ** 2
    slab_of = lambda v: math.floor(n * H([x / n for x in v]))
    BD = h2(0.2) + 0.2
    tw = 2.0 ** (-(n * 0.2 - np.arange(T + 1)) * math.log2(0.8 / 0.1))
    for yc in [(3, 3, 4), (10, 0, 0), (2, 5, 3)]:
        bf = brute_slab_counts(3, n, yc, T, inK1, slab_of)
        Pvt = type_time_law_m3(n, yc, 0.2, T)
        w = Pvt @ tw
        fast = {}
        for v0 in range(n + 1):
            for v1 in range(n + 1 - v0):
                v = (v0, v1, n - v0 - v1)
                if inK1(v) and w[v0, v1] > 0:
                    k = slab_of(v)
                    fast[k] = fast.get(k, 0.0) + w[v0, v1] * 2 ** (n * BD)
        for k in set(bf) | set(fast):
            assert abs(bf.get(k, 0) - fast.get(k, 0.0)) < 1e-6 * max(1, bf.get(k, 0)), (yc, k)
        print(f"slab counts m=3 n=10 y={yc}: brute={dict(sorted(bf.items()))} (FFT route agrees)")

    # ---------------- Section A
    print("\n== Section A: (5) lower bound, m = 2, D = 1/10, all n-types in K ==")
    D, b = Fraction(1, 10), Fraction(1, 10)
    s = 1 - 2 * b
    Kmin = 0.175
    print("   n   #types   min_p log2[pi sqrt(n) 2^{n r(p)}]   max_p   (argmin p)")
    for n in [64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536]:
        T = math.floor(n * D)
        vals = []
        for k in range(n + 1):
            p0 = k / n
            if p0 < Kmin or 1 - p0 < Kmin:
                continue
            w = q_round((k, n - k), n, float(b), float(s))[0]
            lp = log_pi_m2(n, k, w, T) / LN2
            r = h2(p0) - h2(float(D))
            vals.append((lp + 0.5 * math.log2(n) + n * r, p0))
        lo = min(vals)
        hi = max(vals)
        print(f"{n:6d} {len(vals):7d}   {lo[0]:+.4f}   {hi[0]:+.4f}   ({lo[1]:.3f})")

    # ---------------- Section B
    print("\n== Section B: (5) lower bound, m = 3, D = 1/5 ==")
    D, b = Fraction(1, 5), Fraction(1, 10)
    s = 1 - 3 * b
    for P in [(1 / 3, 1 / 3, 1 / 3), (0.25, 0.33, 0.42), (0.16, 0.34, 0.50)]:
        print(f"source P = {P}")
        for n in [30, 60, 120, 180, 240, 300]:
            r0 = round(n * P[0]); r1 = round(n * P[1]); rr = (r0, r1, n - r0 - r1)
            p = [x / n for x in rr]
            c = q_round(rr, n, float(b), float(s))
            T = math.floor(n * D)
            lp = log_pi_m3(rr, c, T) / LN2
            r = H(p) - (h2(0.2) + 0.2)
            print(f"   n={n:4d} p-counts={rr} q-counts={tuple(c)} "
                  f"log2[pi sqrt(n) 2^(n r)] = {lp + 0.5 * math.log2(n) + n * r:+.4f}")

    # ---------------- Section C
    print("\n== Section C: (7)-(8), m = 2, D = 1/10, K1 = [0.30, 0.40]; n D integer ==")
    print("   n   S=n*max slab count/2^{nB_D}  (argmax centre zeros)   V=sqrt(n)*|ball|/2^{nB_D}   S/V")
    for n in [80, 160, 320, 640, 1280, 2560, 5120, 10240]:
        val, n0, ball = slab_m2(n, Fraction(1, 10), (0.30, 0.40))
        print(f"{n:6d}   {val:.4f}   ({n0})   {ball:.4f}   {val / ball:.4f}")

    # ---------------- Section D
    print("\n== Section D: (7)-(8), m = 3, D = 1/5, K1 = ball(P*, 0.05), P* = (0.18, 0.30, 0.52) ==")
    print("   n   S=n*max slab/2^{nB_D}  argmax centre   sqrt(n)*max|ball∩K1|/2^{nB_D}   V=sqrt(n)*|ball|/2^{nB_D}")
    Pstar = (0.18, 0.30, 0.52)
    qs = [(Pstar[i] - 0.1) / 0.7 for i in range(3)]
    for n in [30, 60, 90, 120, 150, 180, 210]:
        ytypes = set()
        step = max(1, n // 6)
        for a in range(0, n + 1, step):
            for c in range(0, n + 1 - a, step):
                ytypes.add((a, c, n - a - c))
        a0, c0 = round(qs[0] * n), round(qs[1] * n)
        loc = max(1, n // 30)
        for da in range(-4, 5):
            for dc in range(-4, 5):
                a, c = a0 + da * loc, c0 + dc * loc
                if a >= 0 and c >= 0 and a + c <= n:
                    ytypes.add((a, c, n - a - c))
        val, arg, k1, ball, BD = slab_m3(n, Fraction(1, 5), Pstar, 0.05, sorted(ytypes))
        print(f"{n:6d}   {val:.4f}   {arg}   {k1:.4f}   {ball:.4f}   ({len(ytypes)} centre types)")

    # ---------------- Section E
    print("\n== Section E: (9) finite prior on a box of half-side 0.05 (2^{-nD} in bits) ==")
    print("   (9) holds iff the grid sum stays bounded and |G_n| >= c n^{(m-1)/2}")
    for n in [100, 1000, 10000, 100000, 1000000]:
        val, G = mixture_m2(n, 0.35, 0.05)
        print(f"m=2 n={n:8d}  max_v sum_G 2^(-nD(v||P)) = {val:.4f}   |G_n|/sqrt(n) = {G:.4f}")
    for n in [100, 400, 1600, 6400, 14400]:
        val, G = mixture_m3(n, (0.25, 0.33), 0.05)
        print(f"m=3 n={n:8d}  max_v sum_G 2^(-nD(v||P)) = {val:.4f}   |G_n|/n = {G:.4f}")

    # ---------------- Section F
    print("\n== Section F: (4) n(H(P) - E H(V)) <= (m-1)/ln 2 = %.4f, m = 2 ==" % (1 / LN2))
    for P in [0.25, 0.35, 0.5]:
        row = []
        for n in [10, 100, 1000, 10000]:
            k = np.arange(n + 1)
            lp = LF[n] - LF[k] - LF[n - k] + k * math.log(P) + (n - k) * math.log(1 - P)
            EH = float((np.exp(lp) * np.array([h2(x / n) for x in k])).sum())
            row.append(n * (h2(P) - EH))
        print(f"P={P}: " + "  ".join(f"{x:.4f}" for x in row))


if __name__ == "__main__":
    main()
