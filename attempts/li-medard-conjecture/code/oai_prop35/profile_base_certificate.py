"""Independent certificates for the profile and base-case parts of Lemma 3.4 of OpenAI,
"Hellinger contraction with arbitrary Boolean output bias" (24 Sep 2026), and for the
rational side conditions of Prop. 3.5.  Shares no code with the OpenAI sources.

(R) Rational side conditions: U < 0 <= V and L + U > 0 in every row (so lambda > 0 on
    [0,1] and G >= 0); r0^2 <= delta <= r1^2 is NOT used (our pair certificate derives the
    delta range itself), but is checked for the record; and the strict positivity
    (1/2)(1 - max(alpha, 1-alpha)/Lambda - (s_hi/(2L)) sqrt(mu/Lambda)) > 0 of eq. (3.6),
    which gives coordinatewise monotonicity of the root R_x.
(P) Profiles (exact rational arithmetic, Python integers).  For each of the 17 profiles
    B(m) = (1-m^2) P(m) on its interval [s0, s1] with its group's (L, alpha, Lambda, mu):
      B(0) = 1, B(+-1) = 0 (exactly);
      P > 0 on [-1, 1];
      J_{s1} > 0, V_{s0} > 0, V_{s1} > 0 on {(m, x): -1 <= m <= 1, 0 <= x <= b(m)},
    where C = (B(m+x)-B(m-x))/(2x), A = (2B(m)-B(m+x)-B(m-x))/(2x^2) (polynomials),
    J_s = 1 - s C/(2L), V_s = mu J_s^2 - A [B(m) + (2 alpha - 1) x C + (Lambda - 1) x^2 A],
    b(m) = min(3/8, 9/16 - |m|/2, 1 - |m|).  Method: Bernstein coefficients on each of the
    five affine pieces of b, mapped from [0,1]^2 by m = m_a + (m_b - m_a) U,
    x = X b(m), with adaptive de Casteljau bisection; all coefficients exact integers.
    (Lemma 3.4(2), the reflected-profile inequality, is only needed for the manuscript's
    Theorem 3.1, not for Prop. 3.5; it is not checked here.)
(B) Base case, Lemma 3.4(4): for every increasing f on 3 coordinates (all 20 enumerated) and
    every s in each profile interval, E G((1+T_rho f)/2)/s >= B(E f).  Constants and the
    three dictators are exact identities (see the attempt file); the other 15 functions are
    certified with mpmath.iv interval arithmetic (outward rounding) on an adaptive
    partition of [s0, s1], using the normalized formulas
      e_x = P(f(Y) != f(x) | X = x) = s^2 I_x,  I_x = (1/4) sum_y delta^{d-1} (1-delta)^{2-d},
      G/s at x = h_x (1 + d_x/(1 + s h_x lambda(s h_x))),  h_x = 2 sqrt(I_x (1 - e_x)),
      d_x = f(x)(1 - 2 e_x),  delta = s^2 / (2 (1 + sqrt(1 - s^2))),
    which have no division by s and are continuous at s = 0.

Usage: python3 profile_base_certificate.py [rational|profiles|base|all]
"""
import itertools
import sys
import time
from fractions import Fraction as Fr
from math import comb, lcm

from params import TABLE1, profile_intervals, row as get_row


# ------------------------------------------------------------------ (R) rational conditions
def check_rational():
    worst = None
    for i in range(7):
        P = get_row(i)
        L, U, V, al, Lam, mu = P["L"], P["U"], P["V"], P["alpha"], P["Lam"], P["mu"]
        assert U < 0 <= V and L + U >= Fr(488, 1000) and 0 < al < 1 and Lam > 0 and mu > 0
        a = 1 - max(al, 1 - al) / Lam
        assert a > 0
        val = a * a - (P["s_hi"] / (2 * L)) ** 2 * mu / Lam
        assert val > 0
        worst = val if worst is None else min(worst, val)
        # record-only: r0^2 <= delta(s_lo), r1^2 >= delta(s_hi), r1^2 < 1/2
        r0, r1 = P["r0"], P["r1"]
        assert 4 * r0 ** 2 * (1 - r0 ** 2) <= P["s_lo"] ** 2 and 4 * r1 ** 2 * (1 - r1 ** 2) >= P["s_hi"] ** 2
        assert r1 ** 2 < Fr(1, 2)
    print(f"[R] all 7 rows: U<0<=V, L+U>=0.488, root-derivative margin a^2-(s_hi/2L)^2 mu/Lambda >= {worst} "
          f"(= {float(worst):.6e}; manuscript states >= 12133/44180000 = {12133/44180000:.6e})")
    assert worst >= Fr(12133, 44180000)
    return True


# ------------------------------------------------------------------ polynomial utilities
def pmul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def chebyshev(n):
    T = [[1], [0, 1]]
    for k in range(1, n):
        nxt = [0] + [2 * c for c in T[k]]
        for i, c in enumerate(T[k - 1]):
            nxt[i] -= c
        T.append(nxt)
    return T


def profile_B(cs):
    """Coefficients (in m) of B(m) = (1 - m^2) P(m), P = 1 + 1e-8 sum_j c_j (T_j - T_j(0))."""
    T = chebyshev(len(cs))
    Pc = [Fr(0)] * (len(cs) + 1)
    Pc[0] = Fr(1)
    for j, c in enumerate(cs, start=1):
        w = Fr(c, 10 ** 8)
        for k, t in enumerate(T[j]):
            Pc[k] += w * t
        Pc[0] -= w * T[j][0]
    return Pc, pmul([Fr(1), Fr(0), Fr(-1)], Pc)


def shift_poly(b, sign):
    """Bivariate dict {(i, j): coeff} of B(m + sign*x), i = power of m, j = power of x."""
    out = {}
    for k, bk in enumerate(b):
        if bk:
            for j in range(k + 1):
                key = (k - j, j)
                out[key] = out.get(key, Fr(0)) + bk * comb(k, j) * (sign ** j)
    return out


def dadd(*terms):
    out = {}
    for c, d in terms:
        for k, v in d.items():
            out[k] = out.get(k, Fr(0)) + c * v
    return {k: v for k, v in out.items() if v}


def dmul(a, b):
    out = {}
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            k = (i1 + i2, j1 + j2)
            out[k] = out.get(k, Fr(0)) + v1 * v2
    return {k: v for k, v in out.items() if v}


def div_x(d, p, scale):
    """Exact division of a bivariate polynomial by scale * x^p (asserting divisibility)."""
    out = {}
    for (i, j), v in d.items():
        assert j >= p, "not divisible"
        out[(i, j - p)] = v / scale
    return out


def CA_polys(b):
    Bp, Bm = shift_poly(b, 1), shift_poly(b, -1)
    B0 = {(k, 0): v for k, v in enumerate(b) if v}
    C = div_x(dadd((1, Bp), (-1, Bm)), 1, 2)
    A = div_x(dadd((2, B0), (-1, Bp), (-1, Bm)), 2, 2)
    return B0, C, A


def J_poly(C, s, L):
    return dadd((1, {(0, 0): Fr(1)}), (-s / (2 * L), C))


def V_poly(B0, C, A, s, L, al, Lam, mu):
    J = J_poly(C, s, L)
    inner = dadd((1, B0), (2 * al - 1, dmul({(0, 1): Fr(1)}, C)), (Lam - 1, dmul({(0, 2): Fr(1)}, A)))
    return dadd((mu, dmul(J, J)), (-1, dmul(A, inner)))


# ------------------------------------------------------------------ Bernstein machinery
KNOTS = [(Fr(-1), Fr(0)), (Fr(-7, 8), Fr(1, 8)), (Fr(-3, 8), Fr(3, 8)), (Fr(3, 8), Fr(3, 8)),
         (Fr(7, 8), Fr(1, 8)), (Fr(1), Fr(0))]


def bfun(m):
    return min(Fr(3, 8), Fr(9, 16) - abs(m) / 2, 1 - abs(m))


def check_knots():
    """b(m) = min(3/8, 9/16-|m|/2, 1-|m|) is affine on each knot interval with the listed values.
    On [ma, mb] the three candidate functions are affine (|m| has fixed sign there since no
    piece crosses 0 except [-3/8, 3/8], where 3/8 is the minimum); the min of affine functions
    equals the chord through (ma, b(ma)), (mb, b(mb)) iff it does at the midpoint as well
    (concavity: min >= chord; equality at an interior point of a concave piecewise-affine
    function with breakpoints only at the ends)."""
    for (ma, ba), (mb, bb) in zip(KNOTS, KNOTS[1:]):
        assert bfun(ma) == ba and bfun(mb) == bb
        for t in (Fr(1, 4), Fr(1, 2), Fr(3, 4)):
            mm = ma + (mb - ma) * t
            assert bfun(mm) == ba + (bb - ba) * t
        # each candidate affine function is >= the chord at both ends -> min >= chord on piece;
        # and the chord is one of the candidates on the piece -> min <= chord.
        cands = [lambda m: Fr(3, 8), lambda m: Fr(9, 16) - abs(m) / 2, lambda m: 1 - abs(m)]
        if ma < 0 < mb:  # the central piece: 3/8 is <= the others at the ends and at 0
            for f in cands:
                for mm in (ma, Fr(0), mb):
                    assert f(mm) >= Fr(3, 8)
        else:
            for f in cands:
                assert f(ma) >= ba and f(mb) >= bb
            assert any(f(ma) == ba and f(mb) == bb for f in cands)
    return True


def to_unit_square(d, ma, mb, ba, bb):
    """Substitute m = ma + (mb-ma) U, x = X (ba + (bb-ba) U); return power coefficients
    r[k][j] of U^k X^j and degrees (N, K)."""
    h, dd = mb - ma, bb - ba
    N = max(i + j for i, j in d)
    K = max(j for i, j in d)
    r = [[Fr(0)] * (K + 1) for _ in range(N + 1)]
    # powers of (ma + hU) and (ba + dd U)
    pa = [[Fr(1)]]
    pb = [[Fr(1)]]
    for _ in range(N):
        pa.append(pmul(pa[-1], [ma, h]))
        pb.append(pmul(pb[-1], [ba, dd]))
    for (i, j), v in d.items():
        poly = pmul(pa[i], pb[j])
        for k, c in enumerate(poly):
            if c:
                r[k][j] += v * c
    return r, N, K


def bernstein2(r, N, K):
    """Bernstein coefficients of orders (N, K) on [0,1]^2, scaled to integers (positive scale)."""
    bu = [[sum((Fr(comb(n, i), comb(N, i)) * r[i][j] for i in range(n + 1)), Fr(0)) for j in range(K + 1)]
          for n in range(N + 1)]
    b = [[sum((Fr(comb(k, j), comb(K, j)) * bu[n][j] for j in range(k + 1)), Fr(0)) for k in range(K + 1)]
         for n in range(N + 1)]
    den = 1
    for rowv in b:
        for v in rowv:
            den = lcm(den, v.denominator)
    return [[int(v * den) for v in rowv] for rowv in b]


def split_vec(c):
    """de Casteljau at 1/2 with sums: returns (left, right), both scaled by 2^n."""
    n = len(c) - 1
    levels = [list(c)]
    for r in range(1, n + 1):
        prev = levels[-1]
        levels.append([prev[i] + prev[i + 1] for i in range(len(prev) - 1)])
    left = [levels[i][0] << (n - i) for i in range(n + 1)]
    right = [levels[n - i][i] << i for i in range(n + 1)]
    return left, right


def split_grid(g, axis):
    if axis == 0:
        cols = list(zip(*g))  # each column: coefficients along U
        lr = [split_vec(list(col)) for col in cols]
        left = [list(x) for x in zip(*[a for a, _ in lr])]
        right = [list(x) for x in zip(*[b for _, b in lr])]
        return left, right
    lr = [split_vec(rowv) for rowv in g]
    return [a for a, _ in lr], [b for _, b in lr]


def certify_grid(g, maxdepth, depth=0, stats=None):
    if stats is not None:
        stats["boxes"] += 1
        stats["depth"] = max(stats["depth"], depth)
    if min(min(rowv) for rowv in g) > 0:
        return True
    if depth >= maxdepth:
        return False
    N, K = len(g) - 1, len(g[0]) - 1
    parts = [g]
    if N > 0:
        parts = [p for q in parts for p in split_grid(q, 0)]
    if K > 0:
        parts = [p for q in parts for p in split_grid(q, 1)]
    if len(parts) == 1:
        return False
    return all(certify_grid(p, maxdepth, depth + 1, stats) for p in parts)


def certify_domain(d, maxdepth=8):
    """Positivity of a bivariate polynomial on {-1<=m<=1, 0<=x<=b(m)}."""
    stats = {"boxes": 0, "depth": 0}
    for (ma, ba), (mb, bb) in zip(KNOTS, KNOTS[1:]):
        r, N, K = to_unit_square(d, ma, mb, ba, bb)
        g = bernstein2(r, N, K)
        if not certify_grid(g, maxdepth, 0, stats):
            return False, stats
    return True, stats


def certify_univariate_on_pm1(p, maxdepth=10):
    d = {(i, 0): v for i, v in enumerate(p) if v}
    r, N, K = to_unit_square(d, Fr(-1), Fr(1), Fr(0), Fr(0))
    g = bernstein2(r, N, K)
    stats = {"boxes": 0, "depth": 0}
    return certify_grid(g, maxdepth, 0, stats), stats


def peval(p, m):
    return sum(c * m ** k for k, c in enumerate(p))


def check_profiles():
    check_knots()
    rows = []
    t0 = time.time()
    for s0, s1, grp, cs in profile_intervals():
        P = get_row(grp)
        L, al, Lam, mu = P["L"], P["alpha"], P["Lam"], P["mu"]
        Pc, b = profile_B(cs)
        assert peval(b, Fr(0)) == 1 and peval(b, Fr(1)) == 0 and peval(b, Fr(-1)) == 0
        B0, C, A = CA_polys(b)
        # sanity: polynomial identities at a rational test point
        mt, xt = Fr(1, 7), Fr(1, 11)
        Bv = lambda m: peval(b, m)
        ev = lambda d, m, x: sum(v * m ** i * x ** j for (i, j), v in d.items())
        assert ev(C, mt, xt) == (Bv(mt + xt) - Bv(mt - xt)) / (2 * xt)
        assert ev(A, mt, xt) == (2 * Bv(mt) - Bv(mt + xt) - Bv(mt - xt)) / (2 * xt * xt)
        okP, stP = certify_univariate_on_pm1(Pc)
        okJ, stJ = certify_domain(J_poly(C, s1, L))
        okV0, stV0 = certify_domain(V_poly(B0, C, A, s0, L, al, Lam, mu))
        okV1, stV1 = certify_domain(V_poly(B0, C, A, s1, L, al, Lam, mu))
        rows.append((float(s0), float(s1), grp, okP, okJ, okV0, okV1,
                     stP["depth"], stJ["depth"], stV0["depth"], stV1["depth"],
                     stP["boxes"] + stJ["boxes"] + stV0["boxes"] + stV1["boxes"]))
        print(f"[P] s in [{float(s0):.3f}, {float(s1):.3f}] group {grp}: P>0 {okP} (depth {stP['depth']}), "
              f"J_s1>0 {okJ} ({stJ['depth']}), V_s0>0 {okV0} ({stV0['depth']}), V_s1>0 {okV1} ({stV1['depth']}); "
              f"{time.time() - t0:.0f}s", flush=True)
        assert okP and okJ and okV0 and okV1
    return rows


# ------------------------------------------------------------------ (B) base case
def increasing_functions_3():
    """All increasing f: {-1,1}^3 -> {-1,1}, as tuples indexed by x in 0..7 (bit k = coordinate k,
    bit value 1 <-> +1)."""
    pts = list(range(8))
    out = []
    for vals in itertools.product((-1, 1), repeat=8):
        if all(vals[x] <= vals[y] for x in pts for y in pts if (x & y) == x):
            out.append(vals)
    return out


def classify(f):
    if len(set(f)) == 1:
        return "constant"
    for k in range(3):
        if all(f[x] == (1 if x >> k & 1 else -1) for x in range(8)):
            return "dictator"
    return "other"


def base_case(maxdepth=30):
    from mpmath import iv, mp
    iv.prec = 113
    fs = increasing_functions_3()
    assert len(fs) == 20
    kinds = [classify(f) for f in fs]
    assert kinds.count("constant") == 2 and kinds.count("dictator") == 3
    others = [f for f, k in zip(fs, kinds) if k == "other"]
    dist = [[bin(x ^ y).count("1") for y in range(8)] for x in range(8)]

    def lower_margin(f, Lr, Ur, Vr, Bm, sa, sb):
        """Interval lower bound of E G/s - B(m) for s in [sa, sb] (Fractions)."""
        Sa = iv.mpf(sa.numerator) / sa.denominator
        Sb = iv.mpf(sb.numerator) / sb.denominator
        S = iv.mpf([Sa.a, Sb.b])
        # delta is increasing in s: enclose by endpoint evaluation (tighter than direct)
        def dl(sv):
            sv = iv.mpf(sv.numerator) / sv.denominator
            return sv * sv / (2 * (1 + iv.sqrt(1 - sv * sv)))
        da, db = dl(sa), dl(sb)
        De = iv.mpf([da.a, db.b])
        one = iv.mpf(1)
        tot = iv.mpf(0)
        for x in range(8):
            Ix = iv.mpf(0)
            for y in range(8):
                if f[y] != f[x]:
                    dxy = dist[x][y]
                    term = (De ** (dxy - 1)) if dxy > 1 else one
                    if dxy == 3:
                        term = term / (1 - De)
                    elif dxy == 1:
                        term = term * (1 - De)
                    Ix += term / 4
            ex = S * S * Ix
            hx = 2 * iv.sqrt(Ix * (1 - ex))
            dx = f[x] * (1 - 2 * ex)
            sh = S * hx
            lam = Lr + Ur * sh + Vr * sh * sh
            tot += hx * (1 + dx / (1 + sh * lam))
        val = tot / 8 - Bm
        return val.a

    results = []
    t0 = time.time()
    for s0, s1, grp, cs in profile_intervals():
        P = get_row(grp)
        Lr, Ur, Vr = (iv.mpf(P[k].numerator) / P[k].denominator for k in ("L", "U", "V"))
        _, b = profile_B(cs)
        worst, nint, maxd = None, 0, 0
        for f in others:
            m = Fr(sum(f), 8)
            Bm = peval(b, m)
            Bmi = iv.mpf(Bm.numerator) / Bm.denominator
            stack = [(s0, s1, 0)]
            while stack:
                sa, sb, dep = stack.pop()
                lb = lower_margin(f, Lr, Ur, Vr, Bmi, sa, sb)
                if lb > 0:
                    nint += 1
                    maxd = max(maxd, dep)
                    worst = lb if worst is None else min(worst, lb)
                    continue
                if dep >= maxdepth:
                    raise AssertionError(f"base case not certified: f={f}, s in [{sa}, {sb}]")
                mid = (sa + sb) / 2
                stack += [(sa, mid, dep + 1), (mid, sb, dep + 1)]
        results.append((float(s0), float(s1), nint, maxd, float(worst)))
        print(f"[B] s in [{float(s0):.3f}, {float(s1):.3f}]: 15 non-dictator nonconstant increasing f certified, "
              f"{nint} s-intervals, max depth {maxd}, min certified lower bound {float(worst):.3e}; "
              f"{time.time() - t0:.0f}s", flush=True)
    return results


if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "all"
    if what in ("rational", "all"):
        check_rational()
    if what in ("profiles", "all"):
        check_profiles()
    if what in ("base", "all"):
        base_case()
    print("PASS")
