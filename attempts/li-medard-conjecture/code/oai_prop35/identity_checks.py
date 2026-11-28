"""Numerical audit of the analytic reductions behind the pair certificate (mpmath, 60 digits).

For random parameters in each of the three regions and each Table 1 row, compute from first
principles (the definition of G, divided differences by node differences):

  K = -(G[p0,p_delta,p1] + G[p0,p_{1-delta},p1])/8,  W = 1 - G[p0,p1]/(4L),
  S = alpha G(p1) + (1-alpha) G(p0),  D = (G(p_delta)+G(p_{1-delta})-G(p0)-G(p1))/2,
  Delta = K (S + Lambda D) - mu W^2,

and compare with the normalized expressions that pair_certificate.py evaluates (here at
point intervals):  Case 1 expression = Delta / v,  Case 2 expression = v^2 (u+w) Delta,
Case 3: Y0 = (u+u') Delta.  Also checks D = s^2 z^2 K, the representations
G(y^2) = y^2 N(y) = 4L y^2 - y^3 M(y), G(1-y^2) = y R(y), the reflection identity
G(p) + G(1-p) = 2 H(2p-1), and the divided-difference tuple arithmetic against direct
divided differences.  This audits the manuscript's algebra and our transcription of it; it
is a floating-point consistency check, not part of the rigorous certificate.
"""
import random
from fractions import Fraction as Fr

import mpmath as mp
import numpy as np

from ivlib import AD, DD, Iv
from pair_certificate import expr12, expr3, table
from params import row as get_row

mp.mp.dps = 60


def mpf(fr):
    return mp.mpf(fr.numerator) / fr.denominator


def make_G(P):
    L, U, V = mpf(P["L"]), mpf(P["U"]), mpf(P["V"])

    def lam(h):
        return L + U * h + V * h * h

    def H(t):
        return mp.sqrt(1 - t * t)

    def G(p):
        d = 2 * p - 1
        h = H(d)
        return h * (1 + d / (1 + h * lam(h)))

    def NRM(y):
        q = mp.sqrt(1 - y * y)
        h = 2 * q * y
        e = 1 / (1 + h * lam(h))
        N = 4 * q * (y + q * lam(h)) * e
        R = 4 * q * q * (q + y * lam(h)) * e
        M = 4 * (L * y + q * (2 * L * L - 1 - 2 * U * q * q + h * (2 * L * U - 2 * V * q * q + 2 * L * V * h))) * e
        return N, R, M

    return G, NRM, H, L


def dd2(G, a, b, c):
    return ((G(c) - G(b)) / (c - b) - (G(b) - G(a)) / (b - a)) / (c - a)


def delta_direct(P, G, L, p0, p1, de):
    al, Lam, mu = mpf(P["alpha"]), mpf(P["Lam"]), mpf(P["mu"])
    z = p1 - p0
    pd, pD = p0 + de * z, p0 + (1 - de) * z
    K = -(dd2(G, p0, pd, p1) + dd2(G, p0, pD, p1)) / 8
    W = 1 - (G(p1) - G(p0)) / (z * 4 * L)
    S = al * G(p1) + (1 - al) * G(p0)
    D = (G(pd) + G(pD) - G(p0) - G(p1)) / 2
    s2 = 4 * de * (1 - de)
    return K * (S + Lam * D) - mu * W * W, D - s2 * z * z * K


def point(x):
    a = np.array([float(x)])
    return AD(Iv(a, a.copy()), None)


def ival(adv):
    return float(adv.v.lo[0]), float(adv.v.hi[0])


def main(trials=400, seed=1):
    rng = random.Random(seed)
    worst = {1: 0.0, 2: 0.0, 3: 0.0, "D": 0.0, "rep": 0.0, "refl": 0.0, "tuple": 0.0}
    for rowi in range(7):
        P = get_row(rowi)
        G, NRM, H, L = make_G(P)
        dlo = (1 - mp.sqrt(1 - mpf(P["s_lo"]) ** 2)) / 2
        dhi = (1 - mp.sqrt(1 - mpf(P["s_hi"]) ** 2)) / 2
        for _ in range(trials):
            de = dlo + (dhi - dlo) * mp.mpf(rng.random())
            # representations and reflection
            y = mp.mpf(rng.uniform(0.01, 0.95))
            N, R, M = NRM(y)
            worst["rep"] = max(worst["rep"], abs(G(y * y) - y * y * N), abs(G(y * y) - (4 * L * y * y - y ** 3 * M)),
                               abs(G(1 - y * y) - y * R))
            p = mp.mpf(rng.random())
            worst["refl"] = max(worst["refl"], abs(G(p) + G(1 - p) - 2 * H(2 * p - 1)))
            # Case 1
            u, v = mp.mpf(rng.uniform(0.02, 0.98)), mp.mpf(rng.uniform(0.05, 0.8))
            w = mp.sqrt(u * u + de * (1 - u * u))
            j = (w - u) / (1 - u)
            Dl, Dchk = delta_direct(P, G, L, v * v * u * u, v * v, de)
            worst["D"] = max(worst["D"], abs(Dchk))
            for case in (1, 2):
                if case == 2:
                    Dl, Dchk = delta_direct(P, G, L, 1 - v * v, 1 - v * v * u * u, de)
                    worst["D"] = max(worst["D"], abs(Dchk))
                val = expr12(point(u), point(v), point(j), case, P)[0]
                lo, hi = ival(val)
                target = Dl / v if case == 1 else v * v * (u + w) * Dl
                err = abs((lo + hi) / 2 - target) / (1 + abs(target))
                worst[case] = max(worst[case], float(err))
            # Case 3
            l, uu = mp.mpf(rng.uniform(0.0, 0.6)), mp.mpf(rng.uniform(0.0, 0.6))
            r = mp.sqrt(de)
            Dl, Dchk = delta_direct(P, G, L, l * l, 1 - uu * uu, de)
            worst["D"] = max(worst["D"], abs(Dchk))
            z = 1 - l * l - uu * uu
            upr = mp.sqrt(uu * uu + de * z)
            Y = expr3(point(l), point(uu), point(r), P)
            lo, hi = ival(Y[0])
            worst[3] = max(worst[3], float(abs((lo + hi) / 2 - (uu + upr) * Dl) / (1 + abs((uu + upr) * Dl))))
        # tuple arithmetic vs direct divided differences of M, R, N at three distinct nodes
        for kind in ("M", "R", "N"):
            for _ in range(50):
                xs = sorted(rng.uniform(0.0, 0.9) for _ in range(3))
                if min(xs[1] - xs[0], xs[2] - xs[1]) < 1e-2:
                    continue
                X = DD.ident(point(xs[0]), point(xs[1]), point(xs[2]), point(1))
                T = table(X, kind, P)
                f = {"N": lambda t: NRM(t)[0], "R": lambda t: NRM(t)[1], "M": lambda t: NRM(t)[2]}[kind]
                a, b, c = (mp.mpf(x) for x in xs)
                exact = {"0": f(a), "1": f(b), "2": f(c), "01": (f(b) - f(a)) / (b - a),
                         "02": (f(c) - f(a)) / (c - a), "12": (f(c) - f(b)) / (c - b)}
                exact["012"] = (exact["12"] - exact["01"]) / (c - a)
                for k, ex in exact.items():
                    lo, hi = ival(T[k])
                    if not (lo <= ex <= hi):
                        raise AssertionError((rowi, kind, k, xs, lo, hi, ex))
                    worst["tuple"] = max(worst["tuple"], float(abs((lo + hi) / 2 - ex)))
        # concavity formulas used by pair_certificate.concavity_check
        for _ in range(20):
            y = mp.mpf(rng.uniform(0.05, 0.8))
            Mf = lambda t: NRM(t)[2]
            Rf = lambda t: NRM(t)[1]
            lhs = -mp.diff(G, y * y, 2)
            rhs = (3 * Mf(y) + 5 * y * mp.diff(Mf, y) + y * y * mp.diff(Mf, y, 2)) / (4 * y)
            lhs2 = mp.diff(G, 1 - y * y, 2)
            rhs2 = (y * mp.diff(Rf, y) + y * y * mp.diff(Rf, y, 2) - Rf(y)) / (4 * y ** 3)
            worst["concav"] = max(worst.get("concav", 0), abs(lhs - rhs), abs(lhs2 - rhs2))
        box_enclosure_test(P, G, L, rng, worst)
    print({k: f"{float(v):.2e}" for k, v in worst.items()})
    assert max(worst[1], worst[2], worst[3]) < 1e-8, worst
    assert max(worst["D"], worst["rep"], worst["refl"]) < 1e-40, worst
    assert worst["concav"] < 1e-30, worst
    print("identity checks PASS")


def box_enclosure_test(P, G, L, rng, worst, nbox=30, npts=6):
    """Soundness test of the interval code: on random small boxes, (i) the exact value
    (60 digits, first principles) at random points of the box lies in the box enclosure, and
    (ii) difference quotients along each coordinate between two points of the box lie in the
    derivative enclosure (mean value theorem).  Strict containment, no tolerance."""
    from ivlib import AD, Iv
    import numpy as np
    zero = Iv(np.float64(0.0), np.float64(0.0))
    onei = Iv(np.float64(1.0), np.float64(1.0))

    def exact(case, x):
        a, b, c = (mp.mpf(t) for t in x)
        if case in (1, 2):
            u, v, j = a, b, c
            de = j * (2 * u + (1 - u) * j) / (1 + u)
            w = u + (1 - u) * j
            if case == 1:
                return delta_direct(P, G, L, v * v * u * u, v * v, de)[0] / v
            return v * v * (u + w) * delta_direct(P, G, L, 1 - v * v, 1 - v * v * u * u, de)[0]
        l, uu, r = a, b, c
        de = r * r
        z = 1 - l * l - uu * uu
        upr = mp.sqrt(uu * uu + de * z)
        return (uu + upr) * delta_direct(P, G, L, l * l, 1 - uu * uu, de)[0]

    dlo = float((1 - mp.sqrt(1 - mpf(P["s_lo"]) ** 2)) / 2)
    dhi = float((1 - mp.sqrt(1 - mpf(P["s_hi"]) ** 2)) / 2)
    cnt = 0
    for case in (1, 2, 3):
        for _ in range(nbox):
            if case in (1, 2):
                c = [rng.uniform(0.05, 0.9), rng.uniform(0.1, 0.75), rng.uniform(0.05, 0.45)]
                wdt = [rng.uniform(1e-3, 0.05) for _ in range(3)]
            else:
                c = [rng.uniform(0.02, 0.55), rng.uniform(0.02, 0.55), (dlo + (dhi - dlo) * rng.random()) ** 0.5 + 1e-3]
                wdt = [rng.uniform(1e-3, 0.04) for _ in range(3)]
            lo = np.array([[c[i]] for i in range(3)])
            hi = np.array([[c[i] + wdt[i]] for i in range(3)])
            seeds = [AD(Iv(lo[i], hi[i]), tuple(onei if k == i else zero for k in range(3))) for i in range(3)]
            with np.errstate(all="ignore"):
                F = (expr12(*seeds, case, P) if case < 3 else expr3(*seeds, P))[0]
            for _ in range(npts):
                x = [c[i] + wdt[i] * rng.random() for i in range(3)]
                ex = exact(case, x)
                assert F.v.lo[0] <= ex <= F.v.hi[0], ("value", case, x, F.v.lo, F.v.hi, ex)
                i = rng.randrange(3)
                y = list(x)
                y[i] = c[i] + wdt[i] * rng.random()
                if abs(y[i] - x[i]) < 1e-6:
                    continue
                dq = (exact(case, y) - ex) / (mp.mpf(y[i]) - mp.mpf(x[i]))
                g = F.g[i]
                assert g.lo[0] <= dq <= g.hi[0], ("grad", case, i, x, y, g.lo, g.hi, dq)
                cnt += 1
    worst["boxtests"] = worst.get("boxtests", 0) + cnt


if __name__ == "__main__":
    main()
