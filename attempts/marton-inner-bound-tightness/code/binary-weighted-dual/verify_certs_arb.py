#!/usr/bin/env python3
"""
Independent re-check of out/one_letter_certs.json with python-flint (Arb ball arithmetic).
Shares NO numerical code with certify_one_letter.py (which uses mpmath.iv); only the JSON
(rational strings) is read.

For each weight lam it checks:
  (L) the rational scheme P (|W| <= 3, per-w branch) and rational rate triple R satisfy
      A R <= b(P) componentwise (ball arithmetic), and computes lam.R exactly;
  (U) for the rational dual certificate (y, a): A^T y >= lam, y >= 0, min(y1,y2) = 0 (exact), and
      E* + max(psiY*, psiZ*) via a ball branch-and-bound on [0,1]:
        box rule: if the derivative ball excludes 0 the max over the box is at an endpoint
        (exact endpoint values); otherwise mean-value form f(m) + f'(box)(box - m).
Prints certified [LB, UB] and the gap.
"""
import json
import os
import sys
from fractions import Fraction as Fr

from flint import arb, ctx, fmpq

ctx.prec = 160
HERE = os.path.dirname(os.path.abspath(__file__))
LN2 = arb(2).log()


def A(x):
    x = Fr(x)
    return arb(fmpq(x.numerator, x.denominator))


def h_point(t):
    """binary entropy (bits) at an exact rational t in [0,1]."""
    t = Fr(t)
    if t == 0 or t == 1:
        return arb(0)
    T = A(t)
    return -(T * T.log() + (1 - T) * (1 - T).log()) / LN2


def form(cf, which):
    cY, cZ, bU, bV, a = cf
    return {'E': (cY, cZ, -a, Fr(0)), 'psiY': (bU - cY, -cZ, a - bU, Fr(0)),
            'psiZ': (-cY, bV - cZ, bV + a, -bV)}[which]


def f_point(F, q):
    Ac, C, D, K = F
    return A(Ac) * h_point(q / 2) + A(C) * h_point((1 - q) / 2) + A(D) * A(q) + A(K)


def fprime_ball(F, q0, q1):
    """f'(q) = (A/2) log2((2-q)/q) - (C/2) log2((1+q)/(1-q)) + D  on [q0,q1], 0<q0<q1<1."""
    Ac, C, D, K = F
    Q = arb.union(A(q0), A(q1))
    return (A(Ac) / 2) * ((2 - Q) / Q).log() / LN2 - (A(C) / 2) * ((1 + Q) / (1 - Q)).log() / LN2 + A(D)


def bb_max(F, tol=Fr(1, 10 ** 12)):
    lo = max((f_point(F, Fr(0)), f_point(F, Fr(1))), key=lambda z: z.lower()).lower()
    stack = [(Fr(0), Fr(1))]
    hi = None
    n = 0
    while stack:
        q0, q1 = stack.pop()
        n += 1
        m = (q0 + q1) / 2
        fm = f_point(F, m)
        lo = max(lo, fm.lower())
        if 0 < q0 and q1 < 1:
            d = fprime_ball(F, q0, q1)
            if d > 0 or d < 0:                      # monotone on the box: endpoint value
                ub = f_point(F, q1 if d > 0 else q0).upper()
            else:
                Q = arb.union(A(q0), A(q1))
                ub = (fm + d * (Q - A(m))).upper()
            if ub <= lo + A(tol):
                hi = ub if hi is None else max(hi, ub)
                continue
        elif q1 - q0 < Fr(1, 10 ** 9):
            # boundary box: crude bound via monotone pieces of h (h increasing on [0,1/2])
            Ac, C, D, K = F
            hq = arb.union(h_point(q0 / 2), h_point(q1 / 2))
            h1 = arb.union(h_point((1 - q1) / 2), h_point((1 - q0) / 2))
            ub = (A(Ac) * hq + A(C) * h1 + A(D) * arb.union(A(q0), A(q1)) + A(K)).upper()
            if ub <= lo + A(tol):
                hi = ub if hi is None else max(hi, ub)
                continue
        stack += [(q0, m), (m, q1)]
        if n > 400000:
            raise RuntimeError('budget')
    return lo, hi, n


def check(rec):
    lam = [Fr(x).limit_denominator(10 ** 6) for x in rec['lam']]
    y = [Fr(v) for v in rec['y']]
    a = Fr(rec['a'])
    assert min(y) >= 0 and min(y[0], y[1]) == 0
    AT = [[1, 1, 1, 1, 2], [1, 0, 1, 1, 1], [0, 1, 1, 1, 1]]
    assert all(sum(c * v for c, v in zip(row, y)) >= l for row, l in zip(AT, lam)), 'dual infeasible'
    gam = y[2] + y[3] + y[4]
    cf = (y[0] + y[2] + y[4], y[1] + y[3] + y[4], y[0] + gam, y[1] + gam, a)
    tot = arb(0)
    boxes = 0
    vals = {}
    for which in ('E', 'psiY', 'psiZ'):
        lo, hi, n = bb_max(form(cf, which))
        vals[which] = (lo, hi)
        boxes += n
    UB = vals['E'][1] + max(vals['psiY'][1], vals['psiZ'][1])
    # lower bound
    pw = [Fr(v) for v in rec['scheme']['pw']]
    qw = [Fr(v) for v in rec['scheme']['qw']]
    br = rec['scheme']['br']
    assert sum(pw) == 1 and min(pw) >= 0 and all(0 <= q <= 1 for q in qw)
    p = sum(x * z for x, z in zip(pw, qw))
    hY = lambda q: h_point(q / 2)
    hZ = lambda q: h_point((1 - q) / 2)
    IWY = hY(p) - sum((A(pw[i]) * hY(qw[i]) for i in range(len(pw))), arb(0))
    IWZ = hZ(p) - sum((A(pw[i]) * hZ(qw[i]) for i in range(len(pw))), arb(0))
    IUY = sum((A(pw[i]) * (hY(qw[i]) - A(qw[i])) for i in range(len(pw)) if br[i] == 'Y'), arb(0))
    IVZ = sum((A(pw[i]) * (hZ(qw[i]) - A(1 - qw[i])) for i in range(len(pw)) if br[i] == 'Z'), arb(0))
    b = [IWY + IUY, IWZ + IVZ, IWY + IUY + IVZ, IUY + IWZ + IVZ, IWY + IUY + IWZ + IVZ]
    R = [Fr(r) for r in rec['R']]
    assert min(R) >= 0
    lhs = [R[0] + R[1], R[0] + R[2], sum(R), sum(R), 2 * R[0] + R[1] + R[2]]
    ok = all(A(l) < bb for l, bb in zip(lhs, b))
    LB = sum(l * r for l, r in zip(lam, R))
    return ok, LB, UB, boxes


def main():
    certs = json.load(open(os.path.join(HERE, 'out', 'one_letter_certs.json')))
    allok = True
    for rec in certs:
        ok, LB, UB, boxes = check(rec)
        allok &= ok
        gap = UB - A(LB)
        agree = abs(float(LB) - rec['LB_cert']) < 1e-15 and abs(float(UB.mid()) - rec['UB_cert']) < 1e-11
        print(f"lam={tuple(rec['lam'])}: LB feasible={ok}  V1 in [{float(LB):.12f}, {float(UB.upper().mid()):.12f}]"
              f"  gap<={float(gap.upper().mid()):.2e}  boxes={boxes}  agrees_with_mpmath_run={agree}", flush=True)
    print('ALL LOWER-BOUND CERTIFICATES FEASIBLE' if allok else 'SOME LOWER-BOUND CERTIFICATE FAILED')


if __name__ == '__main__':
    main()
