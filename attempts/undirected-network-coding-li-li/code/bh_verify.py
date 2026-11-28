"""Independent re-verification of the Braverman-He deterministic certificate
(arXiv:2610.10108v1, Sec. 4 and Appendix A): a causal scalar linear network code over
F_9 on a 182-vertex, 735-edge subgraph of the PG(2,9) incidence graph that delivers
157 unicast sessions using each physical edge once, while every session has hop
distance >= 5, so fractional routing is <= 735/785 = 147/157.

Everything is recomputed from the conventions printed in the paper:
  F_9 = F_3[theta]/(theta^2+1), eta_r = (r mod 3) + floor(r/3) theta;
  T = v_0..v_90; point P_i has label i, line L_j label 91+j;
  candidate edge e_{10i+r} = {i, 91 + j_{i,r}} with j_{i,0} < ... < j_{i,9};
  R, pi, C, J from Appendix A / Sec. 4; B = R \\ (C u J).
The code is simulated symbolically: every edge value is a vector in F_9^157 (its
coefficients on the 157 source symbols).
"""
import sys
from collections import deque

# ---------- F_9 = {a + 3b} <-> a + b*theta, theta^2 = -1 ----------
def f9(a, b):
    return (a % 3) + 3 * (b % 3)

def comps(x):
    return x % 3, x // 3

ADD = [[f9(comps(x)[0] + comps(y)[0], comps(x)[1] + comps(y)[1]) for y in range(9)] for x in range(9)]
def _mul(x, y):
    a, b = comps(x); c, d = comps(y)
    return f9(a * c - b * d, a * d + b * c)
MUL = [[_mul(x, y) for y in range(9)] for x in range(9)]
NEG = [f9(-comps(x)[0], -comps(x)[1]) for x in range(9)]
INV = [None] + [next(y for y in range(1, 9) if MUL[x][y] == 1) for x in range(1, 9)]
assert all(MUL[x][INV[x]] == 1 for x in range(1, 9))
# eta_r = (r mod 3) + floor(r/3) theta  ==  integer code r
eta = list(range(9))

def dot(p, q):
    s = 0
    for a, b in zip(p, q):
        s = ADD[s][MUL[a][b]]
    return s

# ---------- T ----------
T = [(0, 0, 1)] + [(0, 1, eta[r]) for r in range(9)] + [(1, eta[r], eta[s]) for r in range(9) for s in range(9)]
assert len(T) == 91 and len(set(T)) == 91

# ---------- candidate edges ----------
cand = []  # index q -> (point label, line label)
for i in range(91):
    js = sorted(j for j in range(91) if dot(T[i], T[j]) == 0)
    assert len(js) == 10
    for r in range(10):
        cand.append((i, 91 + js[r]))
assert len(cand) == 910
# lexicographic check (paper: "Order these edges lexicographically by the indices of p and l")
assert cand == sorted(cand)

R = [7, 8, 9, 30, 31, 38, 39, 56, 57, 60, 68, 75, 79, 84, 88, 94, 102, 103, 117, 122, 127, 128, 141,
     151, 154, 155, 157, 163, 164, 166, 167, 168, 176, 179, 183, 187, 203, 207, 208, 212, 215, 221,
     224, 225, 231, 234, 236, 237, 238, 242, 243, 251, 253, 266, 282, 290, 300, 309, 318, 321, 324,
     325, 330, 333, 338, 341, 349, 380, 386, 387, 389, 396, 398, 400, 401, 406, 407, 409, 411, 412,
     418, 425, 426, 428, 439, 444, 454, 458, 464, 465, 468, 470, 476, 480, 481, 492, 502, 503, 504,
     513, 517, 521, 522, 527, 539, 541, 544, 548, 552, 557, 559, 569, 579, 583, 585, 588, 592, 593,
     598, 602, 603, 606, 607, 612, 619, 620, 632, 634, 643, 646, 670, 672, 673, 674, 682, 685, 688,
     694, 695, 701, 702, 703, 709, 716, 718, 737, 746, 754, 757, 759, 773, 790, 821, 835, 837, 838,
     839, 841, 842, 843, 846, 850, 853, 856, 857, 861, 862, 882, 884, 885, 887, 900, 901, 904, 907]
PI = [93, 23, 16, 143, 107, 54, 88, 38, 157, 40, 171, 124, 123, 118, 90, 32, 15, 146, 114, 179, 181,
      39, 128, 0, 119, 83, 21, 6, 132, 160, 17, 79, 22, 42, 41, 174, 5, 167, 26, 96, 8, 61, 168, 101,
      75, 43, 102, 127, 99, 12, 30, 57, 147, 92, 138, 159, 113, 31, 172, 7, 116, 78, 28, 126, 19, 120,
      89, 117, 9, 14, 122, 56, 72, 115, 153, 47, 65, 103, 74, 137, 97, 10, 110, 154, 135, 95, 4, 125,
      86, 139, 34, 162, 80, 87, 129, 27, 134, 140, 36, 13, 148, 149, 82, 37, 176, 91, 73, 1, 51, 141,
      105, 109, 35, 44, 130, 66, 11, 98, 121, 25, 76, 169, 49, 53, 150, 2, 104, 29, 158, 69, 180, 81,
      52, 106, 112, 131, 164, 63, 71, 170, 155, 24, 64, 156, 62, 48, 46, 145, 163, 45, 77, 175, 33,
      142, 18, 178, 166, 144, 152, 55, 67, 70, 177, 85, 111, 20, 136, 84, 100, 58, 151, 68, 50, 133,
      165, 94, 60, 173, 3, 59, 161, 108]
C = [102, 163, 164, 341, 386, 406, 476, 513, 862]
J = [103, 349, 470, 517, 603, 606, 674, 716, 861]

assert len(R) == 175 and len(set(R)) == 175
assert len(PI) == 182 and sorted(PI) == list(range(182))
assert set(C) <= set(R) and set(J) <= set(R) and not (set(C) & set(J))
Rs, Cs, Js = set(R), set(C), set(J)
B = [q for q in R if q not in Cs and q not in Js]
assert len(B) == 157
pos = {v: t for t, v in enumerate(PI)}
phys = [q for q in range(910) if q not in Rs]
assert len(phys) == 735

# orientation: physical earlier->later, deleted later->earlier
def tail_head(q):
    u, v = cand[q]
    a, b = (u, v) if pos[u] < pos[v] else (v, u)  # a earlier
    return (a, b) if q not in Rs else (b, a)

indeg = [0] * 182; outdeg = [0] * 182; dpC = [0] * 182; dmJ = [0] * 182
for q in range(910):
    a, b = tail_head(q)
    outdeg[a] += 1; indeg[b] += 1
    if q in Cs: dpC[a] += 1
    if q in Js: dmJ[b] += 1
assert all(indeg[v] == 5 and outdeg[v] == 5 for v in range(182)), "degree condition fails"
assert all(dpC[v] == dmJ[v] for v in range(182)), "C/J balance fails"

# ---------- local evaluation coordinates ----------
def solve2(u, w, y):
    """find (lam, mu) with y = lam*u + mu*w (u, w independent in F_9^3)"""
    for lam in range(9):
        for mu in range(9):
            if all(ADD[MUL[lam][u[k]]][MUL[mu][w[k]]] == y[k] for k in range(3)):
                return lam, mu
    raise ValueError

def powf(x, n):
    r = 1
    for _ in range(n):
        r = MUL[r][x]
    return r

def label_triple(v):
    return T[v] if v < 91 else T[v - 91]

coord = {}  # (vertex, edge q) -> basis row of 5 F_9 values
inc = {v: [] for v in range(182)}
for q in range(910):
    for v in cand[q]:
        inc[v].append(q)
for v in range(182):
    z = label_triple(v)
    perp = [y for y in T if dot(z, y) == 0]
    u, w = perp[0], perp[1]
    for q in inc[v]:
        other = cand[q][1] if v == cand[q][0] else cand[q][0]
        y = label_triple(other)
        lam, mu = solve2(u, w, y)
        if v >= 91:  # line vertex: Q(lam^3, mu^3)
            lam, mu = powf(lam, 3), powf(mu, 3)
        coord[(v, q)] = [MUL[powf(lam, 4 - r)][powf(mu, r)] for r in range(5)]

# ---------- symbolic causal simulation ----------
K = len(B)
bidx = {q: i for i, q in enumerate(B)}
ZERO = [0] * K

def vadd(a, b):
    return [ADD[x][y] for x, y in zip(a, b)]

def vscale(c, a):
    return [MUL[c][x] for x in a]

def mat_inv5(M):
    n = 5
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            raise ValueError("singular interpolation")
        A[col], A[piv] = A[piv], A[col]
        iv = INV[A[col][col]]
        A[col] = [MUL[iv][x] for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [ADD[x][NEG[MUL[f][y]]] for x, y in zip(A[r], A[col])]
    return [row[n:] for row in A]

val = {}       # physical edge q -> symbolic vector
decoded = {}   # B-edge q -> decoded vector at t_q
for v in PI:
    known = []
    for q in inc[v]:
        a, b = tail_head(q)
        if q not in Rs and b == v:
            known.append((q, val[q]))
        elif q in bidx and b == v:      # incoming B edge at its earlier endpoint s_q
            e = ZERO[:]; e[bidx[q]] = 1
            known.append((q, e))
        elif q in Cs:
            known.append((q, ZERO))
    assert len(known) == 5, (v, len(known))
    Minv = mat_inv5([coord[(v, q)] for q, _ in known])
    coeffs = []
    for r in range(5):
        acc = ZERO
        for k, (q, vec) in enumerate(known):
            if Minv[r][k]:
                acc = vadd(acc, vscale(Minv[r][k], vec))
        coeffs.append(acc)
    def evaluate(q):
        acc = ZERO
        for r, c in enumerate(coord[(v, q)]):
            if c:
                acc = vadd(acc, vscale(c, coeffs[r]))
        return acc
    for q in inc[v]:
        a, b = tail_head(q)
        if a != v:
            continue
        if q not in Rs:
            val[q] = evaluate(q)
        elif q in bidx:
            decoded[q] = evaluate(q)

assert len(val) == 735 and len(decoded) == 157
bad = [q for q in B if decoded[q] != [1 if i == bidx[q] else 0 for i in range(K)]]
print("sessions decoded correctly:", K - len(bad), "of", K)

# ---------- routing bound: hop distances in G ----------
adj = {v: [] for v in range(182)}
for q in phys:
    u, v = cand[q]
    adj[u].append(v); adj[v].append(u)
def bfs(s):
    d = {s: 0}; dq = deque([s])
    while dq:
        x = dq.popleft()
        for y in adj[x]:
            if y not in d:
                d[y] = d[x] + 1; dq.append(y)
    return d
dists = []
for q in B:
    a, b = tail_head(q)          # deleted edge oriented later->earlier: a = t_q, b = s_q
    s, t = b, a
    dists.append(bfs(s).get(t, 10**9))
print("min hop distance s_q -> t_q:", min(dists), " sum:", sum(dists))
print("|E(G)| =", len(phys), " routing bound 735/(157*5) =", len(phys), "/", 5 * K)
# terminal structure (for the Lean model: sources/sinks may coincide across sessions)
srcs = [tail_head(q)[1] for q in B]; dsts = [tail_head(q)[0] for q in B]
print("distinct sources:", len(set(srcs)), " distinct sinks:", len(set(dsts)),
      " vertices that are both:", len(set(srcs) & set(dsts)))
print("connected:", len(bfs(0)) == 182)
sys.exit(0 if not bad and min(dists) >= 5 else 1)
