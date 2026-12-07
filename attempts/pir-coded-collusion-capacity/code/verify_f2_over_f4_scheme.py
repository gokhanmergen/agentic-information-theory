#!/usr/bin/env python3
"""Exhaustive verification of an F2-linear MDS-TPIR scheme over F4 storage
for (N, K, T, M) = (4, 2, 2, 2) with rate 8/13.

Model (matches the frozen `HasMDSTPIRRate`):
  * field F = F4 = {0, 1, w, w^2}, w^2 = w + 1; K = 2, L = 2 stripes, M = 2 files;
  * generator G = [[1, 0, 1, 1], [0, 1, 1, w]]  (servers store a, b, a + b, a + w b per stripe);
  * seed u uniform on a finite set; query(theta, u, j) = a subspace R of F2-functionals on server j's
    content (two files x two stripes of F4); the answer is the vector of values of a canonical basis
    of R (|R| = 2^3 or 2^4), so D_j = 8, 8, 8, 16;
  * correctness for every database, every seed and both demands;
  * 2-privacy: for every pair (and hence every single server), the number of seeds producing each
    observed query pair is the same for theta = 1 and theta = 2.
Rate = L*K*log2|F| / sum log2 D_j = 8 / 13.

An F2-functional on a share x = (x_0, x_1) in F4^2 is x -> Tr(v_0 x_0 + v_1 x_1) with v in F4^2,
Tr(z) = z + z^2.  A server functional on both files is a pair (v, v') acting as
Tr(v . x_file1) + Tr(v' . x_file2); it is encoded as the 8-bit integer v | (v' << 4), where a
vector v = (v_0, v_1) is encoded as v_0 | (v_1 << 2) and an F4 element as c_0 + 2 c_1 for c_0 + c_1 w.

Everything below is exact integer / finite-field arithmetic.  Run: python3 verify_f2_over_f4_scheme.py  (about 40 s)
"""
import itertools
from collections import Counter

# ---------- F4 ----------
def fmul(x, y):
    a0, a1, b0, b1 = x & 1, x >> 1, y & 1, y >> 1
    return ((a0 & b0) ^ (a1 & b1)) | (((a0 & b1) ^ (a1 & b0) ^ (a1 & b1)) << 1)

def tr(z):  # Tr_{F4/F2}(z) = z + z^2
    return 1 if z in (2, 3) else 0

W_ = 2  # the primitive element w
GEN = [[1, 0, 1, 1], [0, 1, 1, W_]]

def vsplit(v):
    return v & 3, (v >> 2) & 3

def vjoin(x0, x1):
    return x0 | (x1 << 2)

# ---------- F2 linear algebra on bit-vectors ----------
def reduce_basis(vecs):
    piv = {}
    for v in vecs:
        while v:
            h = v.bit_length() - 1
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                break
    return piv

def rank(vecs):
    return len(reduce_basis(vecs))

def span(vecs):
    s = {0}
    for v in vecs:
        s |= {x ^ v for x in s}
    return s

def canonical(sub):
    """Canonical encoding of a subspace (given by spanning vectors): sorted tuple of all its elements."""
    return tuple(sorted(span(sub)))

def reduced_basis_sorted(sub):
    """A canonical basis: fully reduced echelon basis, sorted.  The server answers with these."""
    piv = reduce_basis(sub)
    keys = sorted(piv, reverse=True)
    rows = [piv[k] for k in keys]
    for i, k in enumerate(keys):
        for j in range(len(rows)):
            if j != i and (rows[j] >> k) & 1:
                rows[j] ^= rows[i]
    return sorted(rows)

# ---------- group GL_2(F4) acting on functional vectors (row vector times matrix) ----------
GL = [(a, b, c, d) for a, b, c, d in itertools.product(range(4), repeat=4)
      if fmul(a, d) ^ fmul(b, c)]
assert len(GL) == 180

def act(A, v):
    a, b, c, d = A
    x0, x1 = vsplit(v)
    return vjoin(fmul(x0, a) ^ fmul(x1, c), fmul(x0, b) ^ fmul(x1, d))

# ---------- the template (demand theta = 1) ----------
def E(x0, x1):
    return vjoin(x0, x1)

O, I, w, w2 = 0, 1, 2, 3
# desired-file query planes V_n and interference planes U_n (F2-planes in F4^2)
V = [[E(I, O), E(O, I)],            # V1 = F2^2
     [E(I, O), E(O, w)],            # V2
     [E(I, I), E(I, w)],            # V3
     [E(w, O), E(I, I)]]            # V4
U = [[E(I, O), E(O, I)],            # U1
     [E(I, O), E(O, w)],            # U2
     [E(I, O), E(w, w2)],           # U3
     [E(O, I), E(w, w)]]            # U4
# six flag configurations (uniform mixture). For servers 0,1,2 the flag (l_n, m_n) gives the
# downloaded space R_n = {(v, u) in V_n + U_n : lambda(v) = mu(u)}, where ker lambda = <l_n>,
# ker mu = <m_n>; server 3 downloads all of V_4 + U_4.
FLAGS = [({0: 1, 1: 1, 2: 12}, {0: 4, 1: 9, 2: 1}),
         ({0: 1, 1: 8, 2: 5}, {0: 4, 1: 9, 2: 15}),
         ({0: 4, 1: 9, 2: 9}, {0: 1, 1: 8, 2: 14}),
         ({0: 4, 1: 9, 2: 5}, {0: 1, 1: 1, 2: 15}),
         ({0: 5, 1: 1, 2: 12}, {0: 5, 1: 1, 2: 1}),
         ({0: 5, 1: 8, 2: 9}, {0: 5, 1: 8, 2: 14})]

def template_spaces(t):
    fl, fu = FLAGS[t]
    R = []
    for n in range(4):
        Vn, Un = span(V[n]), span(U[n])
        if n == 3:
            R.append([v for v in V[n]] + [u << 4 for u in U[n]])
            continue
        l, m = fl[n], fu[n]
        assert l in Vn and l and m in Un and m
        v1 = min(x for x in Vn if x not in (0, l))
        u1 = min(x for x in Un if x not in (0, m))
        R.append([l, m << 4, v1 | (u1 << 4)])
    return R

def swap(f):
    return ((f & 15) << 4) | (f >> 4)

def transform(sub, g, h):
    """Apply g to the file-1 part and h to the file-2 part of each functional."""
    return [act(g, f & 15) | (act(h, f >> 4) << 4) for f in sub]

SEEDS = [(t, gi, hi) for t in range(len(FLAGS)) for gi in range(180) for hi in range(180)]
DIMS = [3, 3, 3, 4]

def query(theta, seed):
    t, gi, hi = seed
    R = template_spaces(t)
    out = []
    for n in range(4):
        sub = transform(R[n], GL[gi], GL[hi])
        if theta == 2:
            sub = [swap(f) for f in sub]
        out.append(canonical(sub))
    return out

# ---------- servers and storage, computed with genuine F4 arithmetic ----------
def storage(Wdb):
    """Wdb[m][l][r] in F4.  Returns share[j][m] = (x_0, x_1) in F4^2."""
    return [[tuple(fmul(Wdb[m][l][0], GEN[0][j]) ^ fmul(Wdb[m][l][1], GEN[1][j]) for l in range(2))
             for m in range(2)] for j in range(4)]

def eval_functional(f, share_j):
    out = 0
    for m, v in ((0, f & 15), (1, f >> 4)):
        v0, v1 = vsplit(v)
        out ^= tr(fmul(v0, share_j[m][0]) ^ fmul(v1, share_j[m][1]))
    return out

def answer(j, share_j, q):
    basis = reduced_basis_sorted(list(q))
    assert len(basis) == DIMS[j]
    return tuple(eval_functional(f, share_j) for f in basis)

# databases as 16-bit integers: bit index 8*m + 4*l + 2*r + c is coefficient c of W[m][l][r]
def db_from_int(x):
    return [[[((x >> (8 * m + 4 * l + 2 * r)) & 1) | (((x >> (8 * m + 4 * l + 2 * r + 1)) & 1) << 1)
              for r in range(2)] for l in range(2)] for m in range(2)]

_BASIS_SHARES = [storage(db_from_int(1 << e)) for e in range(16)]
# MASK[j][f] = the database functional (16-bit mask) computed by server functional f at server j,
# obtained by evaluating f with F4 arithmetic on the 16 unit databases.
MASK = [[sum(eval_functional(f, _BASIS_SHARES[e][j]) << e for e in range(16)) for f in range(256)]
        for j in range(4)]

def answer_matrix(qs):
    """Row k of the result = 16-bit mask of the F2-linear answer bit k as a function of the database."""
    rows = []
    for j in range(4):
        basis = reduced_basis_sorted(list(qs[j]))
        assert len(basis) == DIMS[j]
        rows += [MASK[j][f] for f in basis]
    return rows

def check_linear(qs, trials):
    import random
    A = answer_matrix(qs)
    for x in trials:
        sh = storage(db_from_int(x))
        ans = [b for j in range(4) for b in answer(j, sh[j], qs[j])]
        pred = [bin(r & x).count("1") & 1 for r in A]
        if ans != pred:
            return False
    return True

def decodable(A, theta):
    target = [1 << (8 * (theta - 1) + i) for i in range(8)]
    return rank(A) == rank(A + target)

def main():
    import random
    rnd = random.Random(0)
    # 1. correctness for every seed and both demands (answers are F2-linear in the database; this is
    #    re-checked by direct evaluation on random databases for a sample of seeds)
    bad = 0
    Q = {1: [], 2: []}
    for i, s in enumerate(SEEDS):
        for theta in (1, 2):
            qs = query(theta, s)
            Q[theta].append(qs)
            A = answer_matrix(qs)
            if len(A) != 13 or not decodable(A, theta):
                bad += 1
            if i % 9973 == 0:
                assert check_linear(qs, [rnd.getrandbits(16) for _ in range(64)])
    print("seeds:", len(SEEDS), " correctness failures:", bad)
    # full-database brute force for the six untransformed templates
    for t in range(len(FLAGS)):
        for theta in (1, 2):
            assert check_linear(query(theta, (t, 0, 0)), range(1 << 16))
    print("brute force over all 2^16 databases for the 6 templates: linear-answer model confirmed")
    # 2. privacy: every pair of servers
    ok = True
    for (i, j) in itertools.combinations(range(4), 2):
        c1, c2 = Counter(), Counter()
        for q1, q2 in zip(Q[1], Q[2]):
            c1[(q1[i], q1[j])] += 1
            c2[(q2[i], q2[j])] += 1
        print("pair", (i + 1, j + 1), "distinct views:", len(c1), " equal:", c1 == c2)
        ok &= (c1 == c2)
    print("2-privacy:", ok)
    for j in range(4):
        print('server', j + 1, 'distinct queries', len(set(q[j] for q in Q[1])), 'equal singles:', Counter(q[j] for q in Q[1]) == Counter(q[j] for q in Q[2]))
    print("rate = 8 /", sum(DIMS), "=", 8 / sum(DIMS))

if __name__ == "__main__":
    main()
