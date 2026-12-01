"""Minrank upper bounds from the coherent (2-WL) algebra of a graph.

For a graph G with coherent colour classes C_0..C_{k-1}, every matrix
M = sum_c x_c [C == c] with x_c = 0 on classes lying in non-edges, and x_c != 0 on the
classes lying on the diagonal, fits G.  We minimise rank over:
  * F_p for small primes p (exhaustive over x up to a global scalar, or random sampling);
  * R (commutative case): kill a set of common eigenspaces by linear algebra.
"""
import itertools
import numpy as np
from cplib import rank_mod_p, wl2_classes, fits_mod_p, complement


def class_info(A):
    n = A.shape[0]
    C = wl2_classes(A)
    k = C.max() + 1
    diag_cls = sorted({int(C[i, i]) for i in range(n)})
    edge_cls = sorted({int(c) for c in np.unique(C[A > 0])})
    return C, k, diag_cls, edge_cls


def best_rank_Fp(A, p, max_enum=200000, rng=None):
    """Return (rank, coefficient dict) of the lowest-rank fitting matrix in the coherent
    algebra over F_p found by exhaustive enumeration (or random sampling if too many)."""
    n = A.shape[0]
    C, k, dcl, ecl = class_info(A)
    mats = {c: (C == c).astype(np.int64) for c in dcl + ecl}
    best = (n, None)
    nd, ne = len(dcl), len(ecl)
    total = (p - 1) ** nd * p ** ne
    rng = rng or np.random.default_rng(0)

    def gen():
        if total <= max_enum:
            for dv in itertools.product(range(1, p), repeat=nd):
                if dv[0] != 1:  # scale so first diagonal coefficient = 1
                    continue
                for ev in itertools.product(range(p), repeat=ne):
                    yield dv, ev
        else:
            for _ in range(max_enum):
                dv = (1,) + tuple(rng.integers(1, p, size=nd - 1))
                ev = tuple(rng.integers(0, p, size=ne))
                yield dv, ev

    for dv, ev in gen():
        M = sum(int(a) * mats[c] for a, c in zip(dv, dcl)) + sum(int(b) * mats[c] for b, c in zip(ev, ecl))
        r = rank_mod_p(M, p)
        if r < best[0]:
            best = (r, (dict(zip(dcl, dv)), dict(zip(ecl, ev))))
    return best, C


def best_rank_real_commutative(A, tol=1e-7):
    """Real minrank over the coherent algebra when it is commutative (association scheme).
    Returns (rank, coefficient vector) or None if the algebra is non-commutative / non-homogeneous."""
    n = A.shape[0]
    C, k, dcl, ecl = class_info(A)
    if len(dcl) != 1:
        return None
    mats = [(C == c).astype(float) for c in range(k)]
    for X in mats:
        for Y in mats:
            if np.abs(X @ Y - Y @ X).max() > 1e-9:
                return None
    # simultaneous eigenvectors via a generic combination
    rng = np.random.default_rng(1)
    Msym = sum(rng.standard_normal() * (X + X.T) for X in mats)
    w, V = np.linalg.eigh(Msym)
    # group eigenvalues
    groups = []
    order = np.argsort(w)
    cur = [order[0]]
    for a, b in zip(order[:-1], order[1:]):
        if abs(w[b] - w[a]) < 1e-6:
            cur.append(b)
        else:
            groups.append(cur)
            cur = [b]
    groups.append(cur)
    # eigenvalue of each class matrix on each eigenspace (complex for non-symmetric classes)
    P = np.zeros((len(groups), k), dtype=complex)
    mult = []
    for j, g in enumerate(groups):
        U = V[:, g]
        mult.append(len(g))
        for c in range(k):
            # restrict class matrix to the eigenspace: U^T X U (may be 2x2 rotation for non-sym)
            R = U.T @ mats[c] @ U
            ev = np.linalg.eigvals(R)
            P[j, c] = ev[0]
    allowed = dcl + ecl
    best = (n, None)
    J = len(groups)
    # Enumerate subsets T of eigenspaces to kill (by decreasing total multiplicity)
    subsets = []
    for r in range(1, J):
        for T in itertools.combinations(range(J), r):
            subsets.append(T)
    subsets.sort(key=lambda T: -sum(mult[t] for t in T))
    for T in subsets:
        if n - sum(mult[t] for t in T) >= best[0]:
            break
        Pm = P[list(T)][:, allowed]
        # null space over C (realness: for symmetric-closed sets this is fine for a bound screen)
        Pr = np.vstack([Pm.real, Pm.imag])
        u, s, vh = np.linalg.svd(Pr)
        rank = int((s > tol).sum())
        N = vh[rank:].T
        if N.shape[1] == 0:
            continue
        # need diagonal coefficient (index 0 in allowed) nonzero for some null vector
        if np.abs(N[0]).max() > tol:
            x = N @ N[0]
            M = sum(xi * mats[c] for xi, c in zip(x, allowed))
            rk = np.linalg.matrix_rank(M, tol=1e-6)
            if rk < best[0]:
                best = (rk, dict(zip(allowed, x)))
    return best
