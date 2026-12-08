"""Point phases stop being FEI-extremal at F_2-degree five (2026-12-08 attempt).

Certifies, with exact integer Walsh spectra and outward-rounded rational interval logarithms:
  * explicit phases of algebraic degree d with H/I above the d-bit point-phase
    ratio P_d (d = 5, 6, 9, 12), and above 4 for d = 9 and 12;
  * the closed-form spectrum of F = x_A * XOR_{j<k} AND(B_j) (checked against
    brute-force truth tables) and its best values for 4 <= d <= 16;
  * a reproducible (non-exhaustive) quartic search that finds nothing above P_4.
Run from the repository root:  python3 attempts/log-sobolev-hypercube-sharp/code/degree_threshold_fei.py
Needs numpy only; logarithms use outward-rounded rational atanh-series intervals.  Runtime about one minute.
"""
import itertools
import random
from fractions import Fraction as Q
from math import comb

import numpy as np

# ---------- rigorous rational interval arithmetic (outward rounded to 2^-RES) ----------
RES = 220


class Iv:
    __slots__ = ("a", "b")

    def __init__(self, a, b=None):
        a = Q(a)
        b = a if b is None else Q(b)
        self.a, self.b = _down(a), _up(b)

    def __add__(self, o):
        o = _iv(o)
        return Iv(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __mul__(self, o):
        o = _iv(o)
        c = [self.a * o.a, self.a * o.b, self.b * o.a, self.b * o.b]
        return Iv(min(c), max(c))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = _iv(o)
        assert o.a > 0
        return self * Iv(1 / o.b, 1 / o.a)

    @property
    def mid(self):
        return (self.a + self.b) / 2


def _iv(x):
    return x if isinstance(x, Iv) else Iv(x)


def _down(x):
    return Q((x.numerator << RES) // x.denominator, 1 << RES)


def _up(x):
    return Q(-((-x.numerator << RES) // x.denominator), 1 << RES)


def _ln_unit(y):
    """ln y for rational 1 <= y <= 2 via 2*atanh((y-1)/(y+1)), as a rational interval."""
    z = (y - 1) / (y + 1)
    z = Iv(z)
    z2 = z * z
    term, acc = z, Iv(0)
    K = 75
    for j in range(K):
        acc = acc + term * Iv(Q(1, 2 * j + 1))
        term = term * z2
    tail = Q(1, 3) ** (2 * K + 1) * Q(9, 8)  # z <= 1/3, geometric tail bound
    return Iv(2 * acc.a, 2 * (acc.b + tail))


LN2 = _ln_unit(Q(2))
_cache = {}


def log2_int(N):
    """log2 of a positive integer, as an interval."""
    if N not in _cache:
        sh = N.bit_length() - 1
        _cache[N] = Iv(sh) + _ln_unit(Q(N, 1 << sh)) / LN2
    return _cache[N]


def nstr(x, digits=10):
    return f"[{float(x.a):.{digits}f}, {float(x.b):.{digits}f}]"


# ---------- exact spectra ----------
def truth_table(n, fun):
    x = np.arange(1 << n, dtype=np.int64)
    bits = [(x >> i) & 1 for i in range(n)]
    return (fun(bits) & 1).astype(np.int64)


def walsh_int(F):
    a = (1 - 2 * F).astype(np.int64)  # sign table, integer Walsh transform
    h, N = 1, len(a)
    while h < N:
        a = a.reshape(-1, 2 * h)
        x, y = a[:, :h].copy(), a[:, h:].copy()
        a[:, :h], a[:, h:] = x + y, x - y
        a = a.reshape(-1)
        h *= 2
    return a  # 2^n * fhat


def anf_degree(n, F):
    a = F.copy()
    for i in range(n):
        h = 1 << i
        a = a.reshape(-1, 2 * h)
        a[:, h:] ^= a[:, :h]
        a = a.reshape(-1)
    pc = np.array([bin(s).count("1") for s in range(1 << n)])
    return int(pc[a == 1].max()) if a.any() else 0


def H_I_interval(n, F):
    """Return (H interval in bits, exact I) of the squared Walsh law."""
    c = walsh_int(F)
    N = 1 << n
    pc = np.array([bin(s).count("1") for s in range(N)])
    I = Q(int((pc * c * c).sum()), N * N)
    vals, counts = np.unique(np.abs(c), return_counts=True)
    H = sum_terms([(Q(int(v) * int(v), N * N), int(m)) for v, m in zip(vals.tolist(), counts.tolist()) if v])
    assert sum(Q(int(v) * int(v) * int(m), N * N) for v, m in zip(vals, counts)) == 1
    return H, I


def point_ratio(d):
    """P_d = H/I of the d-bit point phase (AND_d), as an interval."""
    e = Q(1, 2 ** (d - 1))
    w0, w1 = (1 - e) ** 2, e * e
    H = sum_terms([(w0, 1), (w1, 2 ** d - 1)])
    return H / Iv(d * e)


def sum_terms(terms):
    """sum m * p * log2(1/p) over (p, m) with exact rational p, interval result."""
    H = Iv(0)
    for p, m in terms:
        if p == 0:
            continue
        L = log2_int(p.denominator) + Iv(-1) * log2_int(p.numerator)
        H = H + Iv(m * p) * L
    return H


def ratio(H, I):
    return H / Iv(I)


def strictly_greater(x, y):
    return x.a > y.b


# ---------- closed form for F = x_A * XOR_{j<k} AND(B_j), |A| = a, |B_j| = b ----------
def family_terms(a, b, k):
    """Exact (probability, multiplicity, |S|-sum per atom) list; see Claim 2 of the attempt."""
    e = Q(1, 2 ** (b - 1))  # |hat| of a nonempty coefficient of one block phase (-1)^{AND_b}
    beta = (1 - e) ** k     # bias of (-1)^G, G = XOR of the k blocks
    al = Q(1, 2 ** a)
    out = []
    # T = empty (no block frequency): S = empty, or S nonempty subset of A
    out.append(((1 - al * (1 - beta)) ** 2, 1, 0))
    for s in range(1, a + 1):
        out.append(((al * (1 - beta)) ** 2, comb(a, s), s))
    # T nonempty: m >= 1 blocks carry a nonempty frequency; |fhat| = 2^{-a} (1-e)^{k-m} e^m
    for m in range(1, k + 1):
        p = (al * (1 - e) ** (k - m) * e ** m) ** 2
        mult_T = comb(k, m) * (2 ** b - 1) ** m
        size_T_sum = comb(k, m) * m * b * 2 ** (b - 1) * (2 ** b - 1) ** (m - 1)
        for s in range(a + 1):
            out.append((p, comb(a, s) * mult_T, None, comb(a, s) * (s * mult_T + size_T_sum)))
    return out


def family_H_I(a, b, k):
    terms = family_terms(a, b, k)
    tot = Q(0)
    I = Q(0)
    for t in terms:
        p, m = t[0], t[1]
        tot += p * m
        I += p * (t[3] if t[2] is None else m * t[2])
    assert tot == 1, (a, b, k)
    return sum_terms([(t[0], t[1]) for t in terms]), I


def family_ratio_float(a, b, k):
    """Floating-point evaluation of the same closed form (used only for the scan table)."""
    from math import exp, lgamma, log
    e, al = 2.0 ** (1 - b), 2.0 ** (-a)
    beta = (1 - e) ** k
    H = I = 0.0
    p0 = (1 - al * (1 - beta)) ** 2
    H -= p0 * log(p0)
    q = (al * (1 - beta)) ** 2
    if q > 0:
        H -= (2 ** a - 1) * q * log(q)
        I += a * 2 ** (a - 1) * q
    for m in range(1, k + 1):
        lp = 2 * (log(al) + (k - m) * log(1 - e) + m * log(e))
        lmult = lgamma(k + 1) - lgamma(m + 1) - lgamma(k - m + 1) + m * log(2 ** b - 1) + a * log(2)
        w = exp(lp + lmult)
        H -= w * lp
        I += w * (a / 2 + m * b * 2 ** (b - 1) / (2 ** b - 1))
    return H / log(2) / I


def family_tt(a, b, k):
    n = a + b * k

    def fun(x):
        g = np.zeros_like(x[0])
        for j in range(k):
            blk = np.ones_like(x[0])
            for i in range(a + j * b, a + (j + 1) * b):
                blk = blk & x[i]
            g = g ^ blk
        for i in range(a):
            g = g & x[i]
        return g
    return n, truth_table(n, fun)


def main():
    checks = 0
    # 1. explicit phases
    B4 = np.zeros(16, dtype=np.int64)
    B4[[0, 1, 2, 3, 4, 5, 8, 10]] = 1  # balanced, degree 3, H = 3, I = 3/2
    nB, FB = 4, B4
    HB, IB = H_I_interval(nB, FB)
    assert anf_degree(4, FB) == 3 and IB == Q(3, 2) and FB.sum() == 8
    print("B4: H in", nstr(HB, 12), " I =", IB)

    def AND3(x, o):
        return x[o] & x[o + 1] & x[o + 2]

    examples = {
        "E5a  x0 x1 (x2x3x4 + x5x6x7)":
            (8, lambda x: x[0] & x[1] & (AND3(x, 2) ^ AND3(x, 5)), 5),
        "E5b  x0 (x1..x4 + x5..x8 + x9..x12)":
            (13, lambda x: x[0] & ((x[1] & x[2] & x[3] & x[4]) ^ (x[5] & x[6] & x[7] & x[8])
                                   ^ (x[9] & x[10] & x[11] & x[12])), 5),
        "E6   y0+y1+y0y1+y2(y0+y1), y0=AND3, y1=AND3, y2=OR3":
            (9, lambda x: (lambda y0, y1, y2: y0 ^ y1 ^ (y0 & y1) ^ (y2 & (y0 ^ y1)))(
                AND3(x, 0), AND3(x, 3), x[6] | x[7] | x[8]), 6),
        "E12  AND4(B4,B4,B4,B4)":
            (16, lambda x: np.prod([B4[x[4 * j] + 2 * x[4 * j + 1] + 4 * x[4 * j + 2] + 8 * x[4 * j + 3]]
                                    for j in range(4)], axis=0), 12),
    }
    for name, (n, fun, d) in examples.items():
        F = truth_table(n, fun)
        assert anf_degree(n, F) == d, name
        H, I = H_I_interval(n, F)
        r, P = ratio(H, I), point_ratio(d)
        assert strictly_greater(r, P), name
        above4 = strictly_greater(r, Iv(4))
        print(f"{name}: n={n} deg={d} I={I} H/I in {nstr(r, 10)} > P_{d}={nstr(P, 10)}"
              + ("  (> 4)" if above4 else ""))
        checks += 1

    # 2. closed form vs brute force
    for a, b, k in [(1, 2, 1), (1, 2, 3), (2, 2, 2), (1, 3, 2), (2, 3, 2), (3, 2, 3), (1, 4, 3), (2, 4, 2), (4, 3, 2)]:
        n, F = family_tt(a, b, k)
        H1, I1 = H_I_interval(n, F)
        H2, I2 = family_H_I(a, b, k)
        assert I1 == I2 and abs(H1.mid - H2.mid) < Q(1, 10**40), (a, b, k)
        assert anf_degree(n, F) == a + b
        checks += 1
    print("closed form matches brute force on 9 parameter triples")

    # 3. family table and the certified d = 9 example above 4
    for d in range(4, 17):
        best = None
        for a in range(1, d - 1):
            b = d - a
            for k in range(1, min(200, 40 * 2 ** (b - 1))):
                r = family_ratio_float(a, b, k)
                if best is None or r > best[0]:
                    best = (r, a, b, k)
        print(f"family d={d}: best H/I ~ {best[0]:.6f} at (a,b,k)={best[1:]}, P_d ~ {float(point_ratio(d).mid):.6f}")
    for a, b, k in [(1, 4, 3), (3, 6, 18)]:
        H, I = family_H_I(a, b, k)
        r = ratio(H, I)
        assert strictly_greater(r, point_ratio(a + b))
        print(f"certified (a,b,k)={a, b, k}: n={a + b * k}, deg={a + b}, I={I}, H/I in {nstr(r, 10)}")
        checks += 1
    assert strictly_greater(ratio(*family_H_I(3, 6, 18)), Iv(4))

    # 4. quartic search (evidence only, not exhaustive)
    best4 = 0.0
    rng = random.Random(20261208)
    for n in (8, 10):
        for _ in range(3000):
            mons = set()
            for _ in range(rng.randint(2, 6)):
                mons.add(tuple(sorted(rng.sample(range(n), rng.choice([2, 3, 4, 4, 4])))))

            def fun(x, mons=mons):
                g = np.zeros_like(x[0])
                for m in mons:
                    t = np.ones_like(x[0])
                    for i in m:
                        t = t & x[i]
                    g = g ^ t
                return g
            F = truth_table(n, fun)
            c = walsh_int(F).astype(float) / (1 << n)
            p = c * c
            pc = np.array([bin(s).count("1") for s in range(1 << n)])
            I = (pc * p).sum()
            nz = p > 0
            if I > 0:
                best4 = max(best4, float(-(p[nz] * np.log2(p[nz])).sum() / I))
    print(f"quartic random sparse search (6000 samples): max H/I = {best4:.9f}; P_4 = {float(point_ratio(4).mid):.9f}")
    assert best4 <= float(point_ratio(4).mid) + 1e-9
    print(f"All {checks} certified checks passed.")


if __name__ == "__main__":
    main()
