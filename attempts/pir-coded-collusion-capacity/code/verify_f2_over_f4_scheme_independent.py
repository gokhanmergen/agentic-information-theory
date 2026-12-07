#!/usr/bin/env python3
"""Second, independently coded check of the rate-8/13 (4,2,2,2) MDS-TPIR scheme.

Differences from verify_f2_over_f4_scheme.py: F4 via log/antilog tables; functionals kept as explicit
coefficient pairs over F4 (never as bit-packed ints until the final F2 linear algebra);
queries encoded by their reduced row-echelon matrix; an explicit decoder matrix is solved for
every seed and demand, and applied to the unit databases plus three random databases evaluated
with genuine F4 storage.
"""
import itertools, random
from collections import Counter

# F4 = {0, 1, a, a^2} encoded 0,1,2,3 with a^2 = a + 1
EXP = [1, 2, 3]
LOG = {1: 0, 2: 1, 3: 2}
def add(x, y): return x ^ y
def mul(x, y):
    if x == 0 or y == 0: return 0
    return EXP[(LOG[x] + LOG[y]) % 3]
def trace(z): return add(z, mul(z, z))  # in {0,1}
assert all(trace(z) in (0, 1) for z in range(4))
A = 2
# generator: server n stores s_n = x * G[0][n] + y * G[1][n]
G = [[1, 0, 1, 1], [0, 1, 1, A]]
for S in itertools.combinations(range(4), 2):
    i, j = S
    assert add(mul(G[0][i], G[1][j]), mul(G[0][j], G[1][i])) != 0  # MDS: every 2x2 minor nonzero

def pt(c0, c1): return (c0, c1)
O, I, a, a2 = 0, 1, 2, 3
V = [[pt(I, O), pt(O, I)], [pt(I, O), pt(O, a)], [pt(I, I), pt(I, a)], [pt(a, O), pt(I, I)]]
U = [[pt(I, O), pt(O, I)], [pt(I, O), pt(O, a)], [pt(I, O), pt(a, a2)], [pt(O, I), pt(a, a)]]
def dec(k): return (k & 3, k >> 2)
FLAGS = [({0: 1, 1: 1, 2: 12}, {0: 4, 1: 9, 2: 1}), ({0: 1, 1: 8, 2: 5}, {0: 4, 1: 9, 2: 15}),
         ({0: 4, 1: 9, 2: 9}, {0: 1, 1: 8, 2: 14}), ({0: 4, 1: 9, 2: 5}, {0: 1, 1: 1, 2: 15}),
         ({0: 5, 1: 1, 2: 12}, {0: 5, 1: 1, 2: 1}), ({0: 5, 1: 8, 2: 9}, {0: 5, 1: 8, 2: 14})]
FLAGS = [({n: dec(v) for n, v in fl.items()}, {n: dec(v) for n, v in fu.items()}) for fl, fu in FLAGS]

def vadd(p, q): return (add(p[0], q[0]), add(p[1], q[1]))
def plane(b): return [(0, 0), b[0], b[1], vadd(b[0], b[1])]

GL = [(p, q, r, s) for p, q, r, s in itertools.product(range(4), repeat=4) if add(mul(p, s), mul(q, r))]
def act(g, v):
    p, q, r, s = g
    return (add(mul(v[0], p), mul(v[1], r)), add(mul(v[0], q), mul(v[1], s)))

def template(t):
    """List over servers of downloaded functionals, each a pair (f1, f2) of F4^2 coefficient vectors."""
    fl, fu = FLAGS[t]
    out = []
    for n in range(4):
        if n == 3:
            out.append([(v, (0, 0)) for v in V[n]] + [((0, 0), u) for u in U[n]])
            continue
        Pv, Pu = plane(V[n]), plane(U[n])
        l, m = fl[n], fu[n]
        assert l in Pv[1:] and m in Pu[1:]
        v1 = next(x for x in Pv[1:] if x != l); u1 = next(x for x in Pu[1:] if x != m)
        out.append([(l, (0, 0)), ((0, 0), m), (v1, u1)])
    return out

def tobits(f):  # server functional -> 8 F2 coefficients (file, stripe, F4 coordinate)
    bits = []
    for vec in f:
        for c in vec:
            bits += [c & 1, c >> 1]
    return bits

def rref(rows):
    rows = [r[:] for r in rows]
    out, col = [], 0
    ncol = len(rows[0])
    r0 = 0
    for c in range(ncol):
        p = next((i for i in range(r0, len(rows)) if rows[i][c]), None)
        if p is None: continue
        rows[r0], rows[p] = rows[p], rows[r0]
        for i in range(len(rows)):
            if i != r0 and rows[i][c]:
                rows[i] = [x ^ y for x, y in zip(rows[i], rows[r0])]
        r0 += 1
    return tuple(tuple(r) for r in rows[:r0])

def frombits(b):
    vs = []
    for k in range(2):
        vec = []
        for l in range(2):
            vec.append(b[4 * k + 2 * l] | (b[4 * k + 2 * l + 1] << 1))
        vs.append(tuple(vec))
    return tuple(vs)

def queries(theta, t, gi, hi):
    g, h = GL[gi], GL[hi]
    out = []
    for fs in template(t):
        new = [(act(g, f1), act(h, f2)) for f1, f2 in fs]
        if theta == 2:
            new = [(f2, f1) for f1, f2 in new]
        out.append(rref([tobits(f) for f in new]))
    return out

def store(W):
    # W[m][l] = (x, y) in F4^2 ; share[n][m][l] = x G0n + y G1n
    return [[[add(mul(W[m][l][0], G[0][n]), mul(W[m][l][1], G[1][n])) for l in range(2)] for m in range(2)]
            for n in range(4)]

def answers(qs, W):
    sh = store(W)
    out = []
    for n, q in enumerate(qs):
        for row in q:
            f = frombits(row)
            bit = 0
            for m in range(2):
                for l in range(2):
                    bit ^= trace(mul(f[m][l], sh[n][m][l]))
            out.append(bit)
    return out

def wbits(W, m):
    return [ (W[m][l][r] >> k) & 1 for l in range(2) for r in range(2) for k in range(2)]

def unit_db(e):
    W = [[[0, 0], [0, 0]] for _ in range(2)]
    m, l, r, k = e // 8, (e // 4) % 2, (e // 2) % 2, e % 2
    W[m][l][r] = 1 << k
    return W

UNITS = [unit_db(e) for e in range(16)]

def solve_decoder(Amat, Tmat):
    """Find X (8 x D) over F2 with X * Amat = Tmat, Amat: D x 16, Tmat: 8 x 16; None if impossible."""
    D = len(Amat)
    aug = [Amat[i][:] + [1 if j == i else 0 for j in range(D)] for i in range(D)]
    # row reduce on the first 16 columns, tracking combinations
    piv = []
    r0 = 0
    for c in range(16):
        p = next((i for i in range(r0, D) if aug[i][c]), None)
        if p is None: continue
        aug[r0], aug[p] = aug[p], aug[r0]
        for i in range(D):
            if i != r0 and aug[i][c]:
                aug[i] = [x ^ y for x, y in zip(aug[i], aug[r0])]
        piv.append(c); r0 += 1
    X = []
    for trow in Tmat:
        acc = [0] * (16 + D)
        tr_ = trow[:]
        for k, c in enumerate(piv):
            if tr_[c]:
                tr_ = [x ^ y for x, y in zip(tr_, aug[k][:16])]
                acc = [x ^ y for x, y in zip(acc, aug[k])]
        if any(tr_): return None
        X.append(acc[16:])
    return X

def main():
    rnd = random.Random(2026)
    Q = {1: [], 2: []}
    fails = 0
    for t in range(6):
        for gi in range(180):
            for hi in range(180):
                for theta in (1, 2):
                    qs = queries(theta, t, gi, hi)
                    assert [len(q) for q in qs] == [3, 3, 3, 4]
                    Q[theta].append(tuple(qs))
                    cols = [answers(qs, W) for W in UNITS]
                    Amat = [[cols[e][k] for e in range(16)] for k in range(13)]
                    Tmat = [[1 if e == 8 * (theta - 1) + i else 0 for e in range(16)] for i in range(8)]
                    X = solve_decoder(Amat, Tmat)
                    if X is None:
                        fails += 1; continue
                    for _ in range(3):
                        W = [[[rnd.randrange(4), rnd.randrange(4)] for _ in range(2)] for _ in range(2)]
                        ans = answers(qs, W)
                        got = [sum(x * y for x, y in zip(row, ans)) % 2 for row in X]
                        if got != wbits(W, theta - 1):
                            fails += 1
    print("seeds", 6 * 180 * 180, "decoding failures", fails)
    for S in list(itertools.combinations(range(4), 2)) + [(n,) for n in range(4)]:
        c1 = Counter(tuple(q[n] for n in S) for q in Q[1])
        c2 = Counter(tuple(q[n] for n in S) for q in Q[2])
        print("servers", tuple(n + 1 for n in S), "views equal:", c1 == c2)

main()
