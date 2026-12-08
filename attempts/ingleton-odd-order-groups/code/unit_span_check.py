"""Exhaustive check of the unit-span inequality (2026-12-08 claude-opus-5-5 attempt).

For a finite commutative ring S and units a, b of odd order put
    U = Z-span{a^i - 1},  V = Z-span{b^j - 1},  H = <a, b>.
Claim 1 of the attempt: if |S| is odd then |H| <= |U + V|.
For the affine group S x| H the quadruple (U x| <a>, V x| <b>, Stab(0), Stab(1)) has
Ingleton ratio exactly |H| / |U + V| (checked directly in affine_quadruple_check.py).

Rings are products of components (Z/N)[t]/(g), g monic.  For each ring we take every pair
of odd-order cyclic unit subgroups (<a>, <b>) and record max |H|/|U+V| over pairs with H != 1.
Positive control: F_64 = F_2[t]/(t^6+t+1) (even order) must give 21/16 > 1.
"""
import itertools, sys
from fractions import Fraction

class Ring:
    def __init__(self, comps):          # comps: list of (N, g) with g monic coeffs low->high
        self.comps = comps
    def elems(self):
        per = [list(itertools.product(range(N), repeat=len(g) - 1)) for N, g in self.comps]
        return [tuple(c) for c in itertools.product(*per)]
    def one(self):
        return tuple(tuple([1 % N] + [0] * (len(g) - 2)) for N, g in self.comps)
    def zero(self):
        return tuple(tuple([0] * (len(g) - 1)) for N, g in self.comps)
    def add(self, x, y):
        return tuple(tuple((u + v) % N for u, v in zip(xc, yc)) for xc, yc, (N, g) in zip(x, y, self.comps))
    def sub(self, x, y):
        return tuple(tuple((u - v) % N for u, v in zip(xc, yc)) for xc, yc, (N, g) in zip(x, y, self.comps))
    def mul(self, x, y):
        out = []
        for xc, yc, (N, g) in zip(x, y, self.comps):
            k = len(g) - 1
            r = [0] * (2 * k)
            for i, u in enumerate(xc):
                if u:
                    for j, v in enumerate(yc):
                        r[i + j] = (r[i + j] + u * v) % N
            for i in range(2 * k - 1, k - 1, -1):
                c = r[i]
                if c:
                    for j in range(k + 1):
                        r[i - k + j] = (r[i - k + j] - c * g[j]) % N
            out.append(tuple(r[:k]))
        return tuple(out)

def cyclic(R, x, limit=10**5):
    one = R.one(); res = [one]; y = x
    while y != one:
        res.append(y); y = R.mul(y, x)
        if len(res) > limit:
            return None
    return res

def span(R, gens):
    zero = R.zero(); S = {zero}
    for g in gens:
        if g in S:
            continue
        mults = [zero]; y = g
        while y != zero:
            mults.append(y); y = R.add(y, g)
        S = {R.add(s, m) for s in S for m in mults}
    return S

def check(name, R, want_odd=True):
    one = R.one()
    units = []
    for x in R.elems():
        P = cyclic(R, x)
        if P is not None:
            units.append((x, P))
    subs = {}
    for x, P in units:
        n = len(P)
        if want_odd and n % 2 == 0:
            continue
        subs.setdefault(frozenset(P), P)
    subs = list(subs.values())
    spans = {id(P): [R.sub(y, one) for y in P] for P in subs}
    best = Fraction(0); arg = None; npairs = 0
    for P, Q in itertools.combinations_with_replacement(subs, 2):
        if len(P) == 1 and len(Q) == 1:
            continue
        H = {R.mul(s, t) for s in P for t in Q}
        W = span(R, spans[id(P)] + spans[id(Q)])
        r = Fraction(len(H), len(W)); npairs += 1
        if r > best:
            best = r; arg = (len(P), len(Q), len(H), len(W))
    print(f"{name:34s} |S|={len(R.elems()):5d} odd cyclic subgroups={len(subs):4d} pairs={npairs:6d} "
          f"max|H|/|U+V|={best} {arg}", flush=True)
    return best

if __name__ == "__main__":
    rings = [
        ("Z/9", [(9, [0, 1])]), ("Z/27", [(27, [0, 1])]), ("Z/25", [(25, [0, 1])]), ("Z/49", [(49, [0, 1])]),
        ("Z/7 x Z/9", [(7, [0, 1]), (9, [0, 1])]), ("Z/7 x Z/13", [(7, [0, 1]), (13, [0, 1])]),
        ("Z/7 x Z/7 x Z/7", [(7, [0, 1])] * 3), ("Z/13 x Z/13", [(13, [0, 1])] * 2),
        ("Z/31 x Z/31", [(31, [0, 1])] * 2), ("Z/7 x Z/13 x Z/9", [(7, [0, 1]), (13, [0, 1]), (9, [0, 1])]),
        ("F3[t]/t^2", [(3, [0, 0, 1])]), ("F5[t]/t^2", [(5, [0, 0, 1])]), ("F7[t]/(t-2)^2", [(7, [4, 3, 1])]),
        ("F9=F3[t]/(t^2+1)", [(3, [1, 0, 1])]), ("F9 x F9", [(3, [1, 0, 1])] * 2), ("F9 x Z/9", [(3, [1, 0, 1]), (9, [0, 1])]),
        ("F3[t]/(t^2+1)^2", [(3, [1, 0, 2, 0, 1])]), ("GR(9,2)=Z/9[t]/(t^2+1)", [(9, [1, 0, 1])]),
        ("F27=F3[t]/(t^3-t-1)", [(3, [2, 2, 0, 1])]), ("F27 x F27", [(3, [2, 2, 0, 1])] * 2),
        ("F27 x F9", [(3, [2, 2, 0, 1]), (3, [1, 0, 1])]), ("F9 x F9 x F9", [(3, [1, 0, 1])] * 3),
        ("F81=F3[t]/(t^4+t+2)", [(3, [2, 1, 0, 0, 1])]), ("F3[t]/((t^2+1)(t^2+t+2))", [(3, [2, 1, 0, 1, 1])]),
        ("F25=F5[t]/(t^2+2)", [(5, [2, 0, 1])]), ("F25 x F25", [(5, [2, 0, 1])] * 2), ("F25 x Z/31", [(5, [2, 0, 1]), (31, [0, 1])]),
        ("F125=F5[t]/(t^3+t+1)", [(5, [1, 1, 0, 1])]), ("F49=F7[t]/(t^2+1)", [(7, [1, 0, 1])]), ("F49 x F49", [(7, [1, 0, 1])] * 2),
        ("GR(9,3)=Z/9[t]/(t^3-t-1)", [(9, [8, 8, 0, 1])]), ("F3[t]/t^3 x F9", [(3, [0, 0, 0, 1]), (3, [1, 0, 1])]),
        ("F3[t]/(t^3-t-1)^2", [(3, [1, 2, 1, 1, 1, 0, 1])]),
    ]
    worst = Fraction(0)
    for name, comps in rings:
        worst = max(worst, check(name, Ring(comps)))
    print("OVERALL max over odd rings:", worst, "(claim: <= 1)")
    assert worst <= 1
    print("positive control (even order, expected 21/16):")
    c = check("F64=F2[t]/(t^6+t+1)", Ring([(2, [1, 1, 0, 0, 0, 0, 1])]))
    assert c == Fraction(21, 16)
