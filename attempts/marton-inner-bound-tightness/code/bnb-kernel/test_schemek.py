#!/usr/bin/env python3
"""Sanity test (not part of any proof): scheme-K box bounds dominate G at sample points.

G is evaluated independently in 60-digit decimal arithmetic from the h/g decomposition of
../independent-cert/model.py, at random points of random boxes (30% touching the boundary).
Also checks the log table against `decimal` logarithms."""
import random
import sys
import os
from decimal import Decimal, getcontext
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import schemek as K

getcontext().prec = 60


def dlog(q: Fr) -> Decimal:
    return (Decimal(q.numerator) / Decimal(q.denominator)).ln()


def G_dec(mdl, p):
    s = Decimal(0)
    for w, c in mdl.h_terms:
        t = sum(ci * pi for ci, pi in zip(c, p))
        if t:
            s += Decimal(w.numerator) / Decimal(w.denominator) * (-(Decimal(t.numerator) / Decimal(t.denominator)) * dlog(t))
    for w, c in mdl.g_terms:
        t = sum(ci * pi for ci, pi in zip(c, p))
        if t:
            s += Decimal(w.numerator) / Decimal(w.denominator) * ((Decimal(t.numerator) / Decimal(t.denominator)) * dlog(t))
    lin = mdl.lin
    if mdl.lin_entropy_rows:
        lin = [mdl.lin[i] for i in range(mdl.n)]
        for i in range(mdl.n):
            hrow = sum(-(Decimal(t.numerator) / Decimal(t.denominator)) * dlog(t) for t in mdl.lin_entropy_rows[i])
            s += (Decimal(lin[i].numerator) / Decimal(lin[i].denominator) - hrow) * (Decimal(p[i].numerator) / Decimal(p[i].denominator))
        return s
    s += sum(Decimal((li * pi).numerator) / Decimal((li * pi).denominator) for li, pi in zip(lin, p))
    return s


def rand_box(n, rng):
    w = Fr(1, 2 ** rng.randint(1, 40))
    c = [Fr(rng.random()) for _ in range(n)]
    s = sum(c)
    c = [x / s for x in c]
    lo, hi = [], []
    for x in c:
        a = max(Fr(0), x - w / 2) if rng.random() > 0.3 else Fr(0)
        b = min(Fr(1), a + w)
        lo.append(int(a * K.ONE))
        hi.append(int(b * K.ONE))
    return K.tighten(lo, hi)


def sample(lo, hi, rng):
    for _ in range(100):
        p = [Fr(l, K.ONE) + Fr(rng.random()) * Fr(h - l, K.ONE) for l, h in zip(lo, hi)]
        # project onto sum = 1 by adjusting a free coordinate
        for k in rng.sample(range(len(p)), len(p)):
            rest = sum(p) - p[k]
            v = 1 - rest
            if Fr(lo[k], K.ONE) <= v <= Fr(hi[k], K.ONE):
                p[k] = v
                return p
    return None


def main(nbox=200, npts=10, seed=1):
    rng = random.Random(seed)
    # table check
    for i in range(0, 256, 17):
        v = dlog(Fr(256 + i, 256))
        lo, hi = K.LA[i]
        assert Decimal(lo) / Decimal(2 ** 64) <= v <= Decimal(hi) / Decimal(2 ** 64)
    v = dlog(Fr(2))
    assert Decimal(K.LN2[0]) / Decimal(2 ** 64) <= v <= Decimal(K.LN2[1]) / Decimal(2 ** 64)
    models = [(K.M.map_model(f), K.Model(K.M.map_model(f))) for f in [(0, 1, 2, 0), (0, 2, 1, 1), (0, 0, 0, 1), (1, 2, 2, 2)]]
    models += [(K.M.superposition_model(s), K.branch_model(s)) for s in "uv"]
    worst = None
    fails = 0
    for mdl, km in models:
        for _ in range(nbox):
            b = rand_box(km.n, rng)
            if b is None:
                continue
            lo, hi = b
            ub = K.box_upper(km, lo, hi)
            for _ in range(npts):
                p = sample(lo, hi, rng)
                if p is None:
                    continue
                g = G_dec(mdl, p)
                d = Decimal(ub.numerator) / Decimal(ub.denominator) - g
                if d < 0:
                    fails += 1
                worst = d if worst is None or d < worst else worst
    print("failures:", fails, " min(bound - G) =", worst)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 200)
