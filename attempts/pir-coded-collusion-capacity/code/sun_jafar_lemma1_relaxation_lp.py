"""Entropic analogue of Sun-Jafar Lemma 1 for functions of [4,2] MDS shares.
Variables: S0..S3 (shares, entropy 1 each), A0..A3 with A_n = f_n(S_n).
Question: max  I(A0;A1|S2)+I(A0;A2|S1)+I(A0;A3|S1) - H(A0)
 s.t. Shannon, MDS, functional deps, redundancy terms I(A2;A0A1)=0, I(A3;A0A1A2)=0.
"""
import itertools, numpy as np
from scipy.optimize import linprog

n = 8
S = [0, 1, 2, 3]
A = [4, 5, 6, 7]
NS = 1 << n


def bit(*xs):
    m = 0
    for x in xs:
        m |= 1 << x
    return m


def elemental(n):
    rows = []
    full = (1 << n) - 1
    for i in range(n):
        rows.append({full: 1, full ^ (1 << i): -1})
    for i, j in itertools.combinations(range(n), 2):
        rest = [k for k in range(n) if k not in (i, j)]
        for r in range(len(rest) + 1):
            for K in itertools.combinations(rest, r):
                k = bit(*K)
                d = {}
                for m, c in ((k | (1 << i), 1), (k | (1 << j), 1), (k, -1), (k | (1 << i) | (1 << j), -1)):
                    if m:
                        d[m] = d.get(m, 0) + c
                rows.append(d)
    return rows


def I(a, b, c=0):
    d = {}
    for m, k in ((a | c, 1), (b | c, 1), (a | b | c, -1), (c, -1)):
        if m:
            d[m] = d.get(m, 0) + k
    return d


def addd(*ds, coef=None):
    out = {}
    coef = coef or [1] * len(ds)
    for d, c in zip(ds, coef):
        for m, k in d.items():
            out[m] = out.get(m, 0) + c * k
    return out


def solve(obj, eqs, extra_ge=(), verbose=True):
    rows = elemental(n) + list(extra_ge)
    nv = NS - 1
    Aub = np.zeros((len(rows), nv))
    for r, d in enumerate(rows):
        for m, k in d.items():
            Aub[r, m - 1] -= k
    bub = np.zeros(len(rows))
    Aeq = np.zeros((len(eqs), nv)); beq = np.zeros(len(eqs))
    for r, (d, v) in enumerate(eqs):
        for m, k in d.items():
            Aeq[r, m - 1] += k
        beq[r] = v
    c = np.zeros(nv)
    for m, k in obj.items():
        c[m - 1] -= k  # maximize
    res = linprog(c, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=(0, None), method='highs')
    return res


def base_eqs():
    eqs = []
    # shares: each entropy 1, any two independent & determine all
    for i in S:
        eqs.append(({bit(i): 1}, 1.0))
    for i, j in itertools.combinations(S, 2):
        eqs.append(({bit(i, j): 1}, 2.0))
        eqs.append(({bit(*S, *A): 1, bit(i, j): -1}, 0.0))
    for k in range(4):
        eqs.append(({bit(S[k], A[k]): 1, bit(S[k]): -1}, 0.0))
    return eqs


if __name__ == '__main__':
    eqs = base_eqs()
    lhs = addd(I(bit(4), bit(5), bit(2)), I(bit(4), bit(6), bit(1)), I(bit(4), bit(7), bit(1)), {bit(4): -1})
    red = [(I(bit(6), bit(4, 5)), 0.0), (I(bit(7), bit(4, 5, 6)), 0.0)]
    r = solve(lhs, eqs + red)
    print("Shannon max LHS-H(A0) with zero redundancy:", -r.fun if r.status == 0 else r.message)
    # Ingleton (all atom instances) added
    ing = []
    atoms = [1 << i for i in range(n)]
    for a, b in itertools.combinations(atoms, 2):
        for c_, d_ in itertools.combinations([x for x in atoms if x not in (a, b)], 2):
            ing.append(addd(I(a, b, c_), I(a, b, d_), I(c_, d_), I(a, b), coef=[1, 1, 1, -1]))
    r = solve(lhs, eqs + red, extra_ge=ing)
    print("Shannon+Ingleton(atoms):", -r.fun if r.status == 0 else r.message)
