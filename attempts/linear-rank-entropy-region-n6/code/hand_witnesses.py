"""Hand-designed witnesses for S4xS2 rays the samplers missed (exact rank over GF(101))."""
import pickle, numpy as np
from fractions import Fraction
from symslice import *
p = 10007
rng = np.random.default_rng(11)
R = lambda d: rng.integers(0, p, d)
comb = lambda B: sum(c * v for c, v in zip(rng.integers(1, p, len(B)), B)) % p

def h_of(Vs):
    h = np.zeros(64)
    for m in MASKS:
        h[m] = rank_np(np.array([v for i in range(6) if m >> i & 1 for v in Vs[i]], dtype=np.int64), p)
    return h

cons = {}
# (a) C generic plane inside W5+W6, V_i = C + <u_i>
e = np.eye(6, dtype=np.int64); Y = [e[0], e[1], e[2], e[3]]; C = [comb(Y), comb(Y)]
cons["plane-in-Y"] = [C + [R(6)] for _ in range(4)] + [[e[0], e[1]], [e[2], e[3]]]
# (b) four planes V_i, Y = differences of x_i in V_i + generic vector, W5+W6 = Y
e8 = np.eye(8, dtype=np.int64); V = [[e8[2*i], e8[2*i+1]] for i in range(4)]
x = [(V[i][0] + rng.integers(1, p) * V[i][1]) % p for i in range(4)]
Yb = [(x[0] - x[1]) % p, (x[0] - x[2]) % p, (x[0] - x[3]) % p, R(8)]
cons["difference-space"] = V + [[comb(Yb), comb(Yb)], [comb(Yb), comb(Yb)]]
# (c) a_i four points on a line A, V_i = <a_i, b_i>, W5, W6 generic planes in F^6
A = [R(6), R(6)]
cons["points-on-line"] = [[comb(A), R(6)] for _ in range(4)] + [[R(6), R(6)], [R(6), R(6)]]
# (d) Y generic 4-space, V_i = <y_i, u_i> with y_i in Y; W5 + W6 = Y
Yd = [R(6) for _ in range(4)]
cons["meet-Y"] = [[comb(Yd), R(6)] for _ in range(4)] + [[comb(Yd), comb(Yd)], [comb(Yd), comb(Yd)]]

# (e) A line with a_i, V_i = <a_i, g, g'>, Y = A + 2 generic, W5 + W6 = Y   (F^10)
A10 = [R(10), R(10)]; Ye = A10 + [R(10), R(10)]
cons["line-in-Y"] = [[comb(A10), R(10), R(10)] for _ in range(4)] + [[comb(Ye), comb(Ye)], [comb(Ye), comb(Ye)]]
# (f) V_i independent 3-spaces in F^12, y_i in V_i, Y = <y_1..y_4, g, g'>, W5 + W6 = Y
e12 = np.eye(12, dtype=np.int64); V12 = [[e12[3*i + t] for t in range(3)] for i in range(4)]
yv = [comb(V12[i]) for i in range(4)]; Yf = yv + [R(12), R(12)]
cons["points-span-Y"] = V12 + [[comb(Yf) for _ in range(3)], [comb(Yf) for _ in range(3)]]
# (g) both W's are difference spaces: W5 = sum-zero combos of x_i, x_i' in V_i; W6 of z_i, z_i'
def diffspace(vecs):  # vecs: list over i of one vector each -> 3 differences
    return [(vecs[0] - vecs[k]) % p for k in (1, 2, 3)]
xs = [[comb(V12[i]) for i in range(4)] for _ in range(4)]
cons["double-difference"] = V12 + [diffspace(xs[0]) + diffspace(xs[1]), diffspace(xs[2]) + diffspace(xs[3])]

# (h) four generic 4-spaces in F^12; each W = span of one vector w_ij in V_i+V_j per pair
G12 = [[R(12) for _ in range(4)] for _ in range(4)]
pairvecs = lambda: [(comb(G12[i]) + comb(G12[j])) % p for i in range(4) for j in range(i + 1, 4)]
cons["pair-vectors"] = G12 + [pairvecs(), pairvecs()]
# (i) four generic 4-spaces in F^14; W = D(x) + D(x') + generic
G14 = [[R(14) for _ in range(4)] for _ in range(4)]
dsp = lambda: diffspace([comb(G14[i]) for i in range(4)])
cons["two-diff-plus-one"] = G14 + [dsp() + dsp() + [R(14)], dsp() + dsp() + [R(14)]]

# (j) hyperplane trick: H5, H6 generic 9-spaces in F^12; V_i = <a,b in H5^H6, c in H5, d in H6>; W5 in H5, W6 in H6
H5 = [R(12) for _ in range(9)]; H6 = [R(12) for _ in range(9)]
def inter(Ab, Bb):  # basis of span(Ab) cap span(Bb) via nullspace mod p
    import sympy
    M = sympy.Matrix([list(map(int, v)) for v in Ab] + [list(map(int, (-w) % p)) for w in Bb]).T
    ns = M.nullspace(iszerofunc=lambda x: x % p == 0) if False else None
    return None
# simpler: H5 cap H6 contains span(K) if we build them from a common 6-space K
K = [R(12) for _ in range(6)]
H5 = K + [R(12) for _ in range(3)]; H6 = K + [R(12) for _ in range(3)]
cons["hyperplanes"] = [[comb(K), comb(K), comb(H5), comb(H6)] for _ in range(4)] + \
    [[comb(H5) for _ in range(6)], [comb(H6) for _ in range(6)]]
# (k) graph spaces in F^16 = (+)V_i : W = {(A_1 u, .., A_4 u)}, u in F^6
e16 = np.eye(16, dtype=np.int64); V16 = [[e16[4*i + t] for t in range(4)] for i in range(4)]
def graph_space(maps):
    return [np.concatenate([Ai[:, c] for Ai in maps]) % p for c in range(6)]
def rank3():
    return (rng.integers(0, p, (4, 3)) @ rng.integers(0, p, (3, 6))) % p
cons["graph-rank3"] = V16 + [graph_space([rank3() for _ in range(4)]), graph_space([rank3() for _ in range(4)])]
def coplanar_kernel_maps():
    Kb = rng.integers(0, p, (6, 3))                     # plane K = col span
    maps = []
    for _ in range(4):
        ker = (Kb @ rng.integers(0, p, (3, 2))) % p     # 2-dim kernel inside K
        # map F^6 -> F^4 with this kernel: rows = random combos of a basis of ker^perp; use sympy
        import sympy
        Mk = sympy.Matrix(ker.T.tolist())
        perp = Mk.nullspace()  # over Q; scale to integers then reduce mod p
        rows = []
        for v in perp:
            den = sympy.ilcm(*[sympy.fraction(x)[1] for x in v])
            rows.append([int(x * den) % p for x in v])
        maps.append(np.array(rows, dtype=np.int64) % p)
    return maps
cons["graph-coplanar-kernels"] = V16 + [graph_space(coplanar_kernel_maps()), graph_space(coplanar_kernel_maps())]

# (l) hyperplane trick in F^14: K 6-space, H5 = K + 4, H6 = K + 4; W5 in H5, W6 in H6 (7-dim)
K14 = [R(14) for _ in range(6)]
H5b = K14 + [R(14) for _ in range(4)]; H6b = K14 + [R(14) for _ in range(4)]
cons["hyperplanes-14"] = [[comb(K14), comb(K14), comb(H5b), comb(H6b)] for _ in range(4)] + \
    [[comb(H5b) for _ in range(7)], [comb(H6b) for _ in range(7)]]

if __name__ == "__main__":
    sl = Slice([4, 2])
    L = int(np.lcm.reduce(sl.cnt.astype(int)))
    out = {}
    for name, Vs in cons.items():
        v = normalise([Fraction(int(round(z * L))) for z in sl.avg(h_of(Vs))])
        out[v] = ("recipe", len(Vs[0][0]), [[list(map(int, z)) for z in Vs[i]] for i in range(6)])
        print(name, v)
    pickle.dump(out, open("hand_wit_4_2.pkl", "wb"))
