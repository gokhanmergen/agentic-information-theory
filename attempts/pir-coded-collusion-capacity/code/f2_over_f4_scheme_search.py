#!/usr/bin/env python3
"""Search that found the rate-8/13 F2-linear scheme over F4 storage for (N,K,T,M) = (4,2,2,2).

Setting: each server stores, per file, a share in F4^2 (L = 2 stripes); shares a, b, a+b, a+w b.
A query vector is an F2-functional on F4^2, x -> Tr(v . x), encoded by v (4-bit int, see below).

Step 1 (LP1).  Over all 35^4 four-tuples of F2-planes in F4^2 (one query plane per server for a
  single file), compute the redundancy S = 8 - rank of the 8 lifted functionals and the
  GL_2(F4)-orbit of each server pair.  Maximise E[S] of an interference tuple subject to equal
  pair-orbit marginals with a desired tuple of redundancy 0.  Result: 3.0, attained by a single
  pair of templates (V, U) with identical pair orbits.
Step 2 (squeeze).  Servers 1-3 download the 3-dim space {(v,u) in V_n + U_n : lambda(v) = mu(u)}
  fixed by flags l_n = ker lambda in V_n and m_n = ker mu in U_n; server 4 downloads V_4 + U_4.
  Keep the flag choices whose 13 downloads have full rank and solve the privacy LP (each pair view
  must be symmetric under exchanging the files, up to GL_2(F4) x GL_2(F4)).  A vertex solution is
  the uniform mixture of six flag choices.

Exact verification of the resulting scheme: verify_f2_over_f4_scheme.py and
verify_f2_over_f4_scheme_independent.py.  Requires numpy and scipy (HiGHS).  Runtime about 15 s.
"""
import collections
import itertools
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog


def f4mul(x, y):  # F4 codes c0 + 2 c1 <-> c0 + c1 w, w^2 = w + 1
    a0, a1, b0, b1 = x & 1, x >> 1, y & 1, y >> 1
    return ((a0 & b0) ^ (a1 & b1)) | (((a0 & b1) ^ (a1 & b0) ^ (a1 & b1)) << 1)


def smul(s, w):  # vector code x0 | x1 << 2
    return f4mul(s, w & 3) | (f4mul(s, (w >> 2) & 3) << 2)


def tau(w):  # multiplication by w: the twist of server 4 under the trace pairing
    return smul(2, w)


GL = [g for g in itertools.product(range(4), repeat=4) if f4mul(g[0], g[3]) ^ f4mul(g[1], g[2])]


def act(A, w):
    a, b, c, d = A
    x0, x1 = w & 3, (w >> 2) & 3
    return (f4mul(x0, a) ^ f4mul(x1, c)) | ((f4mul(x0, b) ^ f4mul(x1, d)) << 2)


def rank(vecs):
    piv = {}
    for v in vecs:
        while v:
            h = v.bit_length() - 1
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                break
    return len(piv)


def span(vecs):
    s = {0}
    for v in vecs:
        s |= {x ^ v for x in s}
    return frozenset(s)


def lift(j, w):  # server-j functional w -> functional on (a, b) in F2^8
    return [w, w << 4, w | (w << 4), w | (tau(w) << 4)][j]


PLANES = []
for vs in itertools.combinations(range(1, 16), 2):
    S = span(vs)
    if S not in PLANES:
        PLANES.append(S)
assert len(PLANES) == 35 and len(GL) == 180
IDX = {S: i for i, S in enumerate(PLANES)}
BASIS = [sorted(S - {0})[:2] for S in PLANES]
PAIRS = list(itertools.combinations(range(4), 2))


def step1():
    gimg = [[IDX[frozenset(act(A, w) for w in S)] for S in PLANES] for A in GL]
    lab, orbs = {}, {}
    for i in range(35):
        for j in range(35):
            lab[(i, j)] = orbs.setdefault(min((g[i], g[j]) for g in gimg), len(orbs))
    cnt, rep = collections.Counter(), {}
    for t in itertools.product(range(35), repeat=4):
        s = 8 - rank([lift(j, w) for j in range(4) for w in BASIS[t[j]]])
        sig = tuple(lab[(t[a], t[b])] for a, b in PAIRS)
        cnt[(sig, s)] += 1
        rep.setdefault((sig, s), t)
    cls = list(cnt)
    Vc = [c for c in cls if c[1] == 0]
    nO, nV, nU = len(orbs), len(Vc), len(cls)
    A = np.zeros((6 * nO + 2, nV + nU))
    for k in range(6):
        for i, (sig, _) in enumerate(Vc):
            A[k * nO + sig[k], i] += 1
        for i, (sig, _) in enumerate(cls):
            A[k * nO + sig[k], nV + i] -= 1
    A[6 * nO, :nV] = 1
    A[6 * nO + 1, nV:] = 1
    b = np.zeros(6 * nO + 2)
    b[-2:] = 1
    c = np.zeros(nV + nU)
    c[nV:] = [-s for (_, s) in cls]
    r = linprog(c, A_eq=A, b_eq=b, bounds=(0, None), method="highs")
    print("step 1: pair orbits", nO, "classes", len(cls), "max E[S] =", -r.fun)
    v = [Vc[i] for i in range(nV) if r.x[i] > 1e-9]
    u = [cls[i] for i in range(nU) if r.x[nV + i] > 1e-9]
    assert len(v) == 1 and len(u) == 1 and v[0][0] == u[0][0]
    return [PLANES[i] for i in rep[v[0]]], [PLANES[i] for i in rep[u[0]]]


def canon(S, l, T, m):
    return min((tuple(sorted(act(A, w) for w in S)), act(A, l) if l else -1,
                tuple(sorted(act(A, w) for w in T)), act(A, m) if m else -1) for A in GL)


def step2(Vs, Us, full=3):
    cache = {}

    def cc(*a):
        if a not in cache:
            cache[a] = canon(*a)
        return cache[a]

    others = [n for n in range(4) if n != full]
    cands = []
    for lv in itertools.product(*[sorted(Vs[n] - {0}) for n in others]):
        for lu in itertools.product(*[sorted(Us[n] - {0}) for n in others]):
            fl, fu = dict(zip(others, lv)), dict(zip(others, lu))
            vecs = []
            for n in range(4):
                if n == full:
                    vecs += [lift(n, v) for v in sorted(Vs[n] - {0})[:2]]
                    vecs += [lift(n, u) << 8 for u in sorted(Us[n] - {0})[:2]]
                else:
                    v1 = min(x for x in Vs[n] if x not in (0, fl[n]))
                    u1 = min(x for x in Us[n] if x not in (0, fu[n]))
                    vecs += [lift(n, fl[n]), lift(n, fu[n]) << 8, lift(n, v1) | (lift(n, u1) << 8)]
            if rank(vecs) != 13:
                continue
            sv = tuple(cc(Vs[a], fl.get(a), Vs[b], fl.get(b)) for a, b in PAIRS)
            su = tuple(cc(Us[a], fu.get(a), Us[b], fu.get(b)) for a, b in PAIRS)
            cands.append((fl, fu, sv, su))
    rows = collections.defaultdict(lambda: collections.defaultdict(int))
    for i, (_, _, sv, su) in enumerate(cands):
        for k in range(6):
            if sv[k] != su[k]:
                key = (k,) + tuple(sorted([sv[k], su[k]]))
                rows[key][i] += 1 if sv[k] < su[k] else -1
    A = np.zeros((len(rows) + 1, len(cands)))
    for r, d in enumerate(rows.values()):
        for i, v in d.items():
            A[r, i] = v
    A[-1, :] = 1
    b = np.zeros(len(rows) + 1)
    b[-1] = 1
    rng = np.random.default_rng(1)
    best = None
    for _ in range(30):
        out = linprog(rng.random(len(cands)), A_eq=A, b_eq=b, bounds=(0, None), method="highs-ds")
        sup = [i for i in range(len(cands)) if out.x[i] > 1e-9]
        if best is None or len(sup) < len(best):
            best = sup
    # exact check of the uniform mixture on the support
    x = [Fraction(1, len(best)) if i in best else Fraction(0) for i in range(len(cands))]
    for d in rows.values():
        assert sum(Fraction(v) * x[i] for i, v in d.items()) == 0
    print("step 2: decodable flag choices", len(cands), "; privacy LP vertex support", len(best),
          "; uniform mixture exactly private")
    for i in best:
        print("   flags", cands[i][0], cands[i][1])


if __name__ == "__main__":
    Vs, Us = step1()
    print("V =", [sorted(S) for S in Vs])
    print("U =", [sorted(S) for S in Us])
    step2(Vs, Us)
