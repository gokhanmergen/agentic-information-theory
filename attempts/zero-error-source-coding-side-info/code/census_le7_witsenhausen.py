"""
Census of Witsenhausen's rate chi_inf(G) = 2^{R_0(G)} on all graphs with 1..7 vertices.

Companion to attempts/zero-error-source-coding-side-info/2026-12-06-claude-opus-5-5-seven-vertex-census.md

What it does (all graph-theoretic steps are exact; SDP steps are turned into exact
rational certificates checked with Fraction arithmetic):
  1. Enumerates the 1252 graphs on 1..7 vertices (networkx graph atlas), computes each core
     by exhaustive homomorphism search, and groups graphs by core (isomorphism class).
  2. For each core prints omega, chi, number of graphs with that core.
  3. For the cores with omega < chi on 7 vertices it prints: twin structure, an explicit
     homomorphism to W_5 (if any), alpha of the strong cube, and RIGOROUS rational brackets
     lo <= theta(complement of G) <= hi (primal PSD certificate / dual lambda_max certificate).
  4. Checks numerically the explicit orthonormal representations used for Q11 and Q13
     (the proof in the attempt file is by hand; this is a float sanity check).
  5. Optional (--tabu): the failed tabu-search attempt to 33-colour Q12^{boxtimes 3}.

Requirements: networkx, numpy, scipy, cvxpy (CLARABEL).  Runtime ~1 min (without --tabu).
"""
import sys, itertools, random, math
from fractions import Fraction as Fr
import numpy as np, networkx as nx, cvxpy as cp
from networkx.generators.atlas import graph_atlas_g
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

# ---------- homomorphisms and cores ----------
def find_hom(G, H):
    Gn = sorted(G.nodes(), key=lambda v: -G.degree(v)); Hn = list(H.nodes()); f = {}
    def bt(i):
        if i == len(Gn): return True
        v = Gn[i]
        for h in Hn:
            if all(H.has_edge(f[u], h) for u in G[v] if u in f):
                f[v] = h
                if bt(i + 1): return True
                del f[v]
        return False
    return dict(f) if bt(0) else None

def core(G):
    C = G.copy(); changed = True
    while changed:
        changed = False
        for v in list(C.nodes()):
            H = C.copy(); H.remove_node(v)
            if H.number_of_nodes() and find_hom(C, H) is not None:
                C = H; changed = True; break
    return nx.convert_node_labels_to_integers(C)

def omega(G): return max(len(c) for c in nx.find_cliques(G))
def chi(G):
    for k in range(1, G.number_of_nodes() + 1):
        if find_hom(G, nx.complete_graph(k)) is not None: return k

# ---------- exact PSD test and theta(complement) certificates ----------
def psd_exact(M):
    n = len(M); A = [r[:] for r in M]
    for k in range(n):
        d = A[k][k]
        if d < 0: return False
        if d == 0:
            if any(A[k][j] != 0 for j in range(k + 1, n)): return False
            continue
        for i in range(k + 1, n):
            f = A[i][k] / d
            if f:
                for j in range(k + 1, n): A[i][j] -= f * A[k][j]
    return True

def thetabar_lower(G):
    """Rational lower bound on theta(complement G): sum(Y)/tr(Y) for an exactly-PSD rational Y
    supported on the diagonal and the edges of G."""
    n = G.number_of_nodes(); V = sorted(G.nodes())
    non = [(i, j) for i in range(n) for j in range(i + 1, n) if not G.has_edge(V[i], V[j])]
    X = cp.Variable((n, n), symmetric=True)
    cp.Problem(cp.Maximize(cp.sum(X)), [X >> 0, cp.trace(X) == 1] + [X[i, j] == 0 for i, j in non]).solve(solver='CLARABEL')
    D = 10**9; Xr = [[Fr(round(X.value[i, j] * D), D) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i): Xr[i][j] = Xr[j][i]
    for i, j in non: Xr[i][j] = Xr[j][i] = Fr(0)
    delta = Fr(1, 10**7)
    while True:
        Y = [[Xr[i][j] + (delta if i == j else 0) for j in range(n)] for i in range(n)]
        if psd_exact(Y): break
        delta *= 2
    return sum(map(sum, Y)) / sum(Y[i][i] for i in range(n))

def thetabar_upper(G):
    """Rational upper bound T on theta(complement G): T*I - A exactly PSD with A_ii = 1 and
    A_ij = 1 on edges of G (Lovasz's min-lambda_max characterisation)."""
    n = G.number_of_nodes(); V = sorted(G.nodes())
    free = [(i, j) for i in range(n) for j in range(i + 1, n) if not G.has_edge(V[i], V[j])]
    A = cp.Variable((n, n), symmetric=True); t = cp.Variable()
    cons = [t * np.eye(n) - A >> 0] + [A[i, i] == 1 for i in range(n)] + \
           [A[i, j] == 1 for i in range(n) for j in range(i + 1, n) if G.has_edge(V[i], V[j])]
    cp.Problem(cp.Minimize(t), cons).solve(solver='CLARABEL')
    D = 10**9; Ar = [[Fr(1)] * n for _ in range(n)]
    for i, j in free: Ar[i][j] = Ar[j][i] = Fr(round(A.value[i, j] * D), D)
    T = Fr(round(t.value * D) + 1, D)
    while not psd_exact([[(T if i == j else 0) - Ar[i][j] for j in range(n)] for i in range(n)]):
        T += Fr(1, 10**7)
    return T

def alpha_milp(H):
    H = nx.convert_node_labels_to_integers(H); n = H.number_of_nodes(); cl = list(nx.find_cliques(H))
    A = lil_matrix((len(cl), n))
    for r, c in enumerate(cl):
        for v in c: A[r, v] = 1
    res = milp(-np.ones(n), constraints=LinearConstraint(A.tocsr(), -np.inf, 1),
               integrality=np.ones(n), bounds=Bounds(0, 1))
    assert res.status == 0
    return int(round(-res.fun))

# ---------- main census ----------
def main():
    graphs = [g for g in graph_atlas_g() if 1 <= g.number_of_nodes() <= 7]
    print("graphs on 1..7 vertices:", len(graphs))
    reps, count = [], []
    for g in graphs:
        c = core(g)
        for i, r in enumerate(reps):
            if nx.is_isomorphic(r, c): count[i] += 1; break
        else: reps.append(c); count.append(1)
    print("distinct cores:", len(reps))
    W5 = nx.wheel_graph(6)  # vertex 0 = apex
    C5 = nx.cycle_graph(5)
    residual = []
    for i, c in enumerate(reps):
        w, x = omega(c), chi(c); n = c.number_of_nodes()
        tag = ""
        if nx.is_isomorphic(c, nx.complete_graph(n)): tag = f"K_{n}"
        elif nx.is_isomorphic(c, C5): tag = "C_5"
        elif nx.is_isomorphic(c, W5): tag = "W_5"
        elif nx.is_isomorphic(c, nx.cycle_graph(7)): tag = "C_7"
        elif nx.is_isomorphic(c, nx.complement(nx.cycle_graph(7))): tag = "complement(C_7)"
        elif nx.is_isomorphic(c, nx.complement(nx.disjoint_union(nx.complement(C5), nx.empty_graph(2)))): tag = "C_5 join K_2"
        else: tag = "Q"; residual.append(c)
        print(f"core {i:2d}: n={n} m={c.number_of_edges():2d} omega={w} chi={x} #graphs={count[i]:3d} {tag}")
    print("\n--- 7-vertex cores built from C_5 plus two vertices (labels Q*) ---")
    for c in residual + [nx.complement(nx.cycle_graph(7))]:
        c = nx.convert_node_labels_to_integers(c)
        tw = [(u, v) for u, v in c.edges() if set(c[u]) | {u} == set(c[v]) | {v}]
        f = find_hom(c, W5)
        lo, hi = thetabar_lower(c), thetabar_upper(c)
        a1 = max(len(s) for s in nx.find_cliques(nx.complement(c)))
        c3 = nx.strong_product(nx.strong_product(c, c), c)
        print(f"edges={sorted(c.edges())}")
        print(f"   alpha={a1} alpha(G^3)={alpha_milp(c3)} true twins={tw} hom->W5 (0=apex)={f}")
        print(f"   theta(complement) in [{float(lo):.9f}, {float(hi):.9f}]  (1+sqrt5={1+5**.5:.9f})")
    check_descriptions(residual)
    for name, g in [("C_7", nx.cycle_graph(7)), ("C_5 join K_2", reps[[i for i, r in enumerate(reps) if r.number_of_nodes() == 7 and r.number_of_edges() == 16][0]])]:
        print(f"{name}: theta(complement) in [{float(thetabar_lower(g)):.9f}, {float(thetabar_upper(g)):.9f}]")
    # ---- float sanity check of the hand-made orthonormal representations (Q11, Q13) ----
    t = 2 * math.pi / 5; h = 5 ** -0.25; r = math.sqrt(1 - h * h)
    # Lovasz umbrella: u_i at azimuth i*2pi/5, height h = 5^(-1/4); then u_i . u_{i+2} =
    # r^2 cos(4pi/5) + h^2 = 0, i.e. cycle-distance-2 pairs (the non-edges of C_5) are orthogonal.
    u = [np.array([r * math.cos(i * t), r * math.sin(i * t), h]) for i in range(5)]
    d = np.array([0, 0, 1.0])
    for i in range(5):
        assert abs(u[i] @ u[(i + 2) % 5]) < 1e-12
    def proj(v):  # unit vector along d minus its v-component
        z = d - (d @ v) * v; return z / np.linalg.norm(z)
    # Q11: y = true twin of c1 (N(y) = {c0,c1,c2}); x adjacent to all c_i except c1; x,y non-adjacent
    vecs = {f"c{i}": u[i] for i in range(5)}; vecs["y"] = u[1]; vecs["x"] = proj(u[1])
    nonadj = [("y", "c3"), ("y", "c4"), ("x", "y"), ("x", "c1")] + [(f"c{i}", f"c{(i+2)%5}") for i in range(5)]
    assert all(abs(vecs[p] @ vecs[q]) < 1e-12 for p, q in nonadj)
    print("Q11 orthonormal rep value:", sum((d @ v) ** 2 for v in vecs.values()))
    # Q13: x adjacent to all except c1, y adjacent to all except c3; x,y non-adjacent
    vecs = {f"c{i}": u[i] for i in range(5)}; vecs["y"] = u[1]; vecs["x"] = proj(u[1])
    nonadj = [("x", "c1"), ("y", "c3"), ("x", "y")] + [(f"c{i}", f"c{(i+2)%5}") for i in range(5)]
    assert all(abs(vecs[p] @ vecs[q]) < 1e-12 for p, q in nonadj)
    print("Q13 orthonormal rep value:", sum((d @ v) ** 2 for v in vecs.values()))

def c5_plus_two(Nx, Ny):
    """C_5 on c0..c4 (=0..4) plus non-adjacent vertices x=5, y=6 with given cycle neighbourhoods."""
    g = nx.cycle_graph(5); g.add_nodes_from([5, 6])
    g.add_edges_from((5, i) for i in Nx); g.add_edges_from((6, i) for i in Ny)
    return g

DESCRIPTIONS = {
    "Q9":  ({4, 0, 1}, {1, 2, 3}),     # x = clique-twin of c0, y = clique-twin of c2  (C_5 with c0,c2 doubled)
    "Q10": ({0, 2, 3, 4}, {1, 2, 3}),  # x misses c1, y = clique-twin of c2
    "Q11": ({0, 2, 3, 4}, {0, 1, 2}),  # x misses c1, y = clique-twin of c1
    "Q12": ({0, 2, 3, 4}, {1, 3, 4}),  # x misses c1, y adjacent to c1,c3,c4
    "Q13": ({0, 2, 3, 4}, {0, 1, 2, 4}),  # x misses c1, y misses c3
    "Q14": ({0, 2, 3, 4}, {0, 1, 3, 4}),  # x misses c1, y misses c2
}

def explicit_w5_hom(g):
    W = nx.wheel_graph(6)  # hub 0, rim 1-2-3-4-5-1
    f = {i: i + 1 for i in range(5)}; f[5] = 0; f[6] = 0
    return all(W.has_edge(f[a], f[b]) for a, b in g.edges())

def check_descriptions(residual):
    matched = []
    for name, (Nx, Ny) in DESCRIPTIONS.items():
        g = c5_plus_two(Nx, Ny)
        idx = [i for i, r in enumerate(residual) if nx.is_isomorphic(r, g)]
        assert len(idx) == 1, name
        matched.append(idx[0])
        gb = nx.complement(g)
        cohom_c5 = find_hom(gb, nx.complement(nx.cycle_graph(5))) is not None   # => Theta(g) <= sqrt5
        cover3 = find_hom(gb, nx.complete_graph(3)) is not None                  # => Theta(g) <= 3
        print(f"{name}: alpha={max(len(c) for c in nx.find_cliques(gb))}, "
              f"complement->complement(C5) hom: {cohom_c5}, 3-clique cover: {cover3}")
        lo, hi = thetabar_lower(g), thetabar_upper(g)
        print(f"{name}: matches residual core #{idx[0]}; core? {core(g).number_of_nodes() == 7}; "
              f"explicit hom to W5 (c_i -> rim i, x,y -> hub) valid: {explicit_w5_hom(g)}; "
              f"theta(complement) in [{float(lo):.9f}, {float(hi):.9f}]")
    assert sorted(matched) == list(range(len(residual)))

def tabucol(H, k, iters, seed):
    rng = random.Random(seed); n = H.number_of_nodes(); nb = [list(H[v]) for v in range(n)]
    col = [rng.randrange(k) for _ in range(n)]; C = np.zeros((n, k), dtype=np.int32)
    for v in range(n):
        for w in nb[v]: C[v, col[w]] += 1
    conf = sum(C[v, col[v]] for v in range(n)) // 2; tabu = np.zeros((n, k), dtype=np.int64); best = conf
    for it in range(iters):
        if conf == 0: return col
        cv = [v for v in range(n) if C[v, col[v]] > 0]; bd = None; mv = []
        for v in cv:
            cur = C[v, col[v]]
            for c in range(k):
                if c == col[v]: continue
                dd = C[v, c] - cur
                if tabu[v, c] > it and not conf + dd < best: continue
                if bd is None or dd < bd: bd, mv = dd, [(v, c)]
                elif dd == bd: mv.append((v, c))
        if not mv: continue
        v, c = rng.choice(mv); old = col[v]
        for w in nb[v]: C[w, old] -= 1; C[w, c] += 1
        col[v] = c; conf += bd; tabu[v, old] = it + int(0.6 * len(cv)) + rng.randrange(10); best = min(best, conf)
    return None

if __name__ == "__main__":
    main()
    if "--tabu" in sys.argv:
        Q12 = nx.Graph([(0, 3), (0, 4), (0, 6), (1, 3), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (4, 5)])
        H = nx.convert_node_labels_to_integers(nx.strong_product(nx.strong_product(Q12, Q12), Q12), ordering='sorted')
        for seed in range(3):
            print("tabu Q12^3 with 33 colours, seed", seed, "->", "found" if tabucol(H, 33, 200000, seed) else "not found")
