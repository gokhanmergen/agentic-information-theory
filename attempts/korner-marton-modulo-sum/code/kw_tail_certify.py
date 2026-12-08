"""Certified (python-flint arb, 256-bit ball arithmetic) evaluation of the
Kakishima-Watanabe m-letter Ahlswede-Han sum-rate KW_m and of the explicit
two-sided tail bound proved in
attempts/korner-marton-modulo-sum/2026-12-08-claude-opus-5-5-kw-tail-bound.md:

    KW_m = H(X,Y) + C_m / m,   C_m = H(Z^m|U,V) - H(X^m|U,V,Z^m),
    -rho^m / ln 2  <=  C_m  <=  (rho_X^m + rho_Y^m) / ln 2,
    rho   = 2(sqrt(t00 t11) + sqrt(t01 t10)),
    rho_X = 2(sqrt(t00 t10) + sqrt(t01 t11)),   rho_Y = 2(sqrt(t00 t01) + sqrt(t10 t11)).

C_m is computed exactly over joint types: for (x,y) of type (n00,n01,n10,n11),
the partners (xbar,ybar), (xbar,y), (x,ybar) have types (n11,n10,n01,n00),
(n10,n11,n00,n01), (n01,n00,n11,n10), and
  H(X|UVZ) = sum P(x,y) log[(p + p_bb)/p],
  H(Z|UV)  = sum P(x,y) log[(p + p_bb + p_b. + p_.b)/(p + p_bb)].

Usage:  python3 kw_tail_certify.py            (certifies the claims at P1 and P0)
        python3 kw_tail_certify.py --check    (also checks the tail bound for m <= 40
                                               on 200 random rational sources)
Needs python-flint (pip install python-flint)."""
import sys
from fractions import Fraction as F
from math import comb
from flint import arb, ctx

ctx.prec = 256
LN2 = arb(2).log()


def A(q):
    return arb(q.numerator) / q.denominator


def lg(a):
    return a.log() / LN2


def H(ps):
    s = arb(0)
    for p in ps:
        if p > 0:
            a = A(p)
            s -= a * lg(a)
    return s


def C_m(t, m):
    """Exact C_m (bits) in ball arithmetic; t = dict (a,b) -> Fraction > 0."""
    th = [A(t[0, 0]), A(t[0, 1]), A(t[1, 0]), A(t[1, 1])]

    def pr(n):
        r = arb(1)
        for k, v in zip(n, th):
            r *= v ** k
        return r

    hx = arb(0); hz = arb(0)
    for n00 in range(m + 1):
        for n01 in range(m + 1 - n00):
            for n10 in range(m + 1 - n00 - n01):
                n11 = m - n00 - n01 - n10
                mult = comb(m, n00) * comb(m - n00, n01) * comb(m - n00 - n01, n10)
                p = pr((n00, n01, n10, n11))
                pbb = pr((n11, n10, n01, n00))
                pb_ = pr((n10, n11, n00, n01))
                p_b = pr((n01, n00, n11, n10))
                w = mult * p
                hx += w * lg((p + pbb) / p)
                hz += w * lg((p + pbb + pb_ + p_b) / (p + pbb))
    return hz - hx


def rhos(t):
    s = lambda a, b: (A(t[a]) * A(t[b])).sqrt()
    rho = 2 * (s((0, 0), (1, 1)) + s((0, 1), (1, 0)))
    rx = 2 * (s((0, 0), (1, 0)) + s((0, 1), (1, 1)))
    ry = 2 * (s((0, 0), (0, 1)) + s((1, 0), (1, 1)))
    return rho, rx, ry


def source(W):
    tot = sum(W)
    return {(0, 0): F(W[0], tot), (0, 1): F(W[1], tot), (1, 0): F(W[2], tot), (1, 1): F(W[3], tot)}


def certify_below_all_kw(name, W, target, target_label, mmax):
    """Prove target < KW_m for every m >= 2: exact balls for 2 <= m <= M, tail bound beyond."""
    t = source(W)
    SW = H(list(t.values()))
    KM = 2 * H([t[0, 0] + t[1, 1], t[0, 1] + t[1, 0]])
    rho, rx, ry = rhos(t)
    gap = SW - target
    print(f"[{name}] SW={SW.str(12)} KM={KM.str(12)} {target_label}={target.str(12)} rho={rho.str(10)}")
    assert gap > 0 and KM - target > 0
    best = None
    M = None
    for m in range(2, mmax + 1):
        c = C_m(t, m)
        kw = SW + c / m
        lo = -(rho ** m) / LN2
        hi = (rx ** m + ry ** m) / LN2
        assert c > lo and c < hi, (m, c, lo, hi)          # tail bound sanity
        assert kw - target > 0, (m, kw)
        if best is None or kw.mid() < best[1].mid():
            best = (m, kw)
        print(f"  KW_{m:2d} = {kw.str(12)}  KW-{target_label} = {(kw - target).str(6)}  C_m={c.str(6)}  lower bd={lo.str(4)}")
        # tail: for every k > m, KW_k >= SW - rho^k/(k ln2) >= SW - rho^(m+1)/((m+1) ln2) (decreasing)
        if (rho ** (m + 1)) / ((m + 1) * LN2) < gap:
            M = m
            break
    assert M is not None, "tail not reached; increase mmax"
    print(f"  CERTIFIED: {target_label} < KW_m for all m >= 2 (exact for m <= {M}, tail bound for m > {M});"
          f" min over certified range at m = {best[0]}")
    return best


def certify_inf_attained(name, W, mstar):
    """Prove inf_(m>=2) KW_m = KW_mstar: every other m checked exactly until the tail bound
    rho^(m+1)/((m+1) ln 2) drops below SW - KW_mstar."""
    t = source(W)
    SW = H(list(t.values()))
    rho, _, _ = rhos(t)
    kws = SW + C_m(t, mstar) / mstar
    gap = SW - kws
    print(f"[{name}] KW_{mstar} = {kws.str(15)}  SW-KW_{mstar} = {gap.str(8)}  rho = {rho.str(10)}")
    assert gap > 0
    m = 2
    while True:
        if m != mstar:
            kw = SW + C_m(t, m) / m
            assert kw - kws > 0, (m, kw)
            print(f"  KW_{m:2d} - KW_{mstar} = {(kw - kws).str(6)}")
        if m >= mstar and (rho ** (m + 1)) / ((m + 1) * LN2) < gap:
            break
        m += 1
    print(f"  CERTIFIED: inf_(m>=2) KW_m({name}) = KW_{mstar} (exact for m <= {m}, tail bound beyond)")


if __name__ == "__main__":
    # P1 and the refined 2-letter code value R2 (from certify_refined2.py, recomputed here)
    import itertools
    from collections import defaultdict
    W1 = (22385, 34262, 43328, 25)
    t1 = source(W1)
    Puv = defaultdict(F); Puvz = defaultdict(F)
    f = lambda x: ("eq",) if x[0] == x[1] else x
    for x in itertools.product((0, 1), repeat=2):
        for y in itertools.product((0, 1), repeat=2):
            p = t1[x[0], y[0]] * t1[x[1], y[1]]
            u, v, z = f(x), f(y), (x[0] ^ y[0], x[1] ^ y[1])
            Puv[u, v] += p; Puvz[u, v, z] += p
    R2 = (2 * H(list(Puvz.values())) - H(list(Puv.values()))) / 2
    certify_below_all_kw("P1", W1, R2, "R2", 60)

    # Exact value of the whole KW family: inf_(m>=2) KW_m = KW_{m*} at P1 (m* = 4) and P0 (m* = 3).
    certify_inf_attained("P1", W1, 4)
    certify_inf_attained("P0", (1, 95, 60, 44), 3)

    if "--check" in sys.argv:
        import random
        random.seed(11)
        for trial in range(200):
            W = [random.randint(1, 1000) for _ in range(4)]
            t = source(W)
            rho, rx, ry = rhos(t)
            for m in (2, 3, 5, 8, 13, 21, 40):
                c = C_m(t, m)
                assert c > -(rho ** m) / LN2 and c < (rx ** m + ry ** m) / LN2, (W, m)
        print("tail bound checked on 200 random rational sources, m in {2,3,5,8,13,21,40}")
