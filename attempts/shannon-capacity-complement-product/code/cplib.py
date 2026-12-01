"""Shared helpers for the complement-product search.

Conventions
-----------
Graphs are 0/1 symmetric numpy adjacency matrices A (zero diagonal).
A matrix M over a field F *fits* G (Haemers 1979/1981) if M[u,u] != 0 for all u and
M[u,v] = 0 whenever u != v are NON-adjacent in G.  Then alpha(G^k) <= rank(M)^k, so
Theta(G) <= rank_F(M).
"""
import itertools
import numpy as np


# ---------------------------------------------------------------- finite-field rank
def rank_mod_p(M, p):
    """Exact rank of an integer matrix over F_p (p prime) by Gaussian elimination."""
    A = np.array(M, dtype=np.int64) % p
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c] % p:
                piv = i
                break
        if piv is None:
            continue
        A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        nz = np.nonzero(A[:, c])[0]
        for i in nz:
            if i != r:
                A[i] = (A[i] - A[i, c] * A[r]) % p
        r += 1
        if r == rows:
            break
    return r


def fits(M, A):
    """Check M fits graph A: nonzero diagonal, zero on non-adjacent distinct pairs."""
    n = A.shape[0]
    if any(M[i, i] == 0 for i in range(n)):
        return False
    nonadj = (A == 0) & ~np.eye(n, dtype=bool)
    return not np.any(np.asarray(M)[nonadj] != 0)


def fits_mod_p(M, A, p):
    Mp = np.array(M, dtype=np.int64) % p
    return fits(Mp, A)


# ---------------------------------------------------------------- Lovasz theta (numerical)
def theta(A, solver=None):
    """Numerical Lovasz theta: max <J,B> s.t. B psd, tr B = 1, B_uv = 0 on edges."""
    import cvxpy as cp
    n = A.shape[0]
    B = cp.Variable((n, n), symmetric=True)
    cons = [B >> 0, cp.trace(B) == 1]
    iu = np.argwhere(np.triu(A, 1))
    if len(iu):
        cons.append(B[iu[:, 0], iu[:, 1]] == 0)
    prob = cp.Problem(cp.Maximize(cp.sum(B)), cons)
    prob.solve(solver=solver or cp.CLARABEL)
    return prob.value


# ---------------------------------------------------------------- coherent closure (2-WL)
def wl2_classes(A, max_iter=50):
    """Return an n x n integer colour matrix: the coarsest coherent configuration
    refining {diagonal, edges, non-edges} (2-dim Weisfeiler-Leman). Every matrix
    sum_c x_c [colour == c] commutes with Aut(G); the colour classes are unions of orbitals."""
    n = A.shape[0]
    C = np.where(np.eye(n, dtype=bool), 0, np.where(A > 0, 1, 2)).astype(np.int64)
    ncol = len(np.unique(C))
    for _ in range(max_iter):
        k = C.max() + 1
        # count paths u -c1-> w -c2-> v for all colour pairs via one-hot products
        onehots = [(C == c).astype(np.int64) for c in range(k)]
        sig = {}
        newC = np.zeros_like(C)
        prods = {}
        for c1 in range(k):
            for c2 in range(k):
                prods[(c1, c2)] = onehots[c1] @ onehots[c2]
        keys = sorted(prods)
        stack = np.stack([prods[key] for key in keys], axis=-1)
        for u in range(n):
            for v in range(n):
                t = (int(C[u, v]),) + tuple(stack[u, v].tolist())
                if t not in sig:
                    sig[t] = len(sig)
                newC[u, v] = sig[t]
        nn = len(sig)
        C = newC
        if nn == ncol:
            break
        ncol = nn
    return C


def complement(A):
    n = A.shape[0]
    return (1 - A - np.eye(n, dtype=A.dtype)).astype(A.dtype)


# ---------------------------------------------------------------- graph constructions
def paley(q):
    # q prime or q = 9, 25 handled via explicit field
    if q in (9, 25):
        p = {9: 3, 25: 5}[q]
        # F_{p^2} = F_p[i]/(i^2 - nr) with nr a non-residue mod p
        nr = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) == p - 1)
        els = [(a, b) for a in range(p) for b in range(p)]
        def mul(x, y):
            return ((x[0] * y[0] + nr * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)
        sq = {mul(x, x) for x in els if x != (0, 0)}
        n = len(els)
        A = np.zeros((n, n), dtype=np.int64)
        for i, x in enumerate(els):
            for j, y in enumerate(els):
                d = ((x[0] - y[0]) % p, (x[1] - y[1]) % p)
                if d in sq:
                    A[i, j] = 1
        return A
    sq = {(x * x) % q for x in range(1, q)}
    return np.array([[1 if (i - j) % q in sq else 0 for j in range(q)] for i in range(q)], dtype=np.int64)


def triangular(m):
    V = list(itertools.combinations(range(m), 2))
    return np.array([[1 if (a != b and set(a) & set(b)) else 0 for b in V] for a in V], dtype=np.int64)


def johnson(m, k, adj_sizes):
    """Generalised Johnson graph on k-subsets of [m]; adjacent iff |a & b| in adj_sizes."""
    V = list(itertools.combinations(range(m), k))
    S = [set(v) for v in V]
    return np.array([[1 if (a is not b and len(a & b) in adj_sizes) else 0 for b in S] for a in S], dtype=np.int64)


def rook(m):
    V = [(i, j) for i in range(m) for j in range(m)]
    return np.array([[1 if (a != b and (a[0] == b[0] or a[1] == b[1])) else 0 for b in V] for a in V], dtype=np.int64)


def cayley_abelian(orders, S):
    """Cayley graph on Z_{o1} x ... with symmetric connection set S (tuples)."""
    V = list(itertools.product(*[range(o) for o in orders]))
    idx = {v: i for i, v in enumerate(V)}
    n = len(V)
    A = np.zeros((n, n), dtype=np.int64)
    Sset = set(tuple(s) for s in S)
    for v in V:
        for s in Sset:
            w = tuple((a + b) % o for a, b, o in zip(v, s, orders))
            A[idx[v], idx[w]] = 1
    return A


def clebsch():
    S = [tuple(1 if j == i else 0 for j in range(4)) for i in range(4)] + [(1, 1, 1, 1)]
    return cayley_abelian((2, 2, 2, 2), S)


def shrikhande():
    S = [(0, 1), (0, 3), (1, 0), (3, 0), (1, 1), (3, 3)]
    return cayley_abelian((4, 4), S)


def circulant(n, S):
    S = {s % n for s in S} | {(-s) % n for s in S}
    return np.array([[1 if (j - i) % n in S else 0 for j in range(n)] for i in range(n)], dtype=np.int64)


def schlafli_intersection():
    """Intersection graph of the 27 lines on a smooth cubic surface: srg(27,10,1,5).
    Lines a_i, b_i (i=0..5), c_ij (i<j).  a_i~b_j (i!=j); a_i~c_jk, b_i~c_jk iff i in {j,k};
    c_ij~c_kl iff {i,j},{k,l} disjoint.  Its complement is the Schlafli graph srg(27,16,10,8)."""
    V = [("a", i) for i in range(6)] + [("b", i) for i in range(6)] + \
        [("c", i, j) for i in range(6) for j in range(i + 1, 6)]
    def meet(x, y):
        if x == y:
            return False
        if x[0] == "c" and y[0] == "c":
            return not ({x[1], x[2]} & {y[1], y[2]})
        if x[0] == "c":
            x, y = y, x
        if y[0] == "c":
            return x[1] in (y[1], y[2])
        return x[0] != y[0] and x[1] != y[1]
    return np.array([[1 if meet(x, y) else 0 for y in V] for x in V], dtype=np.int64), V
