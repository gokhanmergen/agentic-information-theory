"""Checks for attempts/zero-error-broadcast-channel/2026-12-06-claude-opus-5-5-split-letter.md.

G10 = complement of the line graph of B10, where B10 = K_{3,3} minus the edge u1w1, plus two
pendant edges e = u1p and f = qw1.  Letters = the 10 edges of B10; two letters are adjacent
(confusable) in G10 iff the edges are disjoint.

1. G10 is perfect (SPGT: no induced odd hole / odd antihole), alpha = 3, the maximum independent
   sets are the six stars, there is no swap, every partition into 3 cliques puts e, f together
   (so the edge ef is unsplit), every other edge is split, and e_e - e_f lies in
   span{chi_S - chi_T} (exact rational rank).  => Conjecture P is false.
2. The 18-vertex cubic example: two copies of K33 - edge joined by two edges; the two join edges
   get the same colour in every 3-edge-colouring (backtracking enumeration).
3. Sanity checks of the fibre lemma for n = 2 (MILP, HiGHS): lambda_2 = 9 (max valid set where words
   with different phi-images must be distinguishable), alpha((G10 - ef)^2), and the restricted
   swap test in G10^2.
4. The explicit rate gap mu(rho) = max_P (rho - log2(1 + 4 2^-P)) / (P + 1).
Everything in 1-2 is exact integer/rational arithmetic; 3 uses MILP (reliable, not a certificate).
Run: python3 conjecture_p_counterexample.py   (about 1 min; needs numpy, scipy)
"""
import itertools
import math
from fractions import Fraction

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

# ---------------------------------------------------------------- G10
EDGES = [("u1", "w2"), ("u1", "w3"), ("u2", "w1"), ("u2", "w2"), ("u2", "w3"),
         ("u3", "w1"), ("u3", "w2"), ("u3", "w3"), ("u1", "p"), ("q", "w1")]
E_, F_ = 8, 9  # the letters e = u1p and f = qw1
N = len(EDGES)


def conf(a, b):  # adjacency in G10 (confusable) = disjoint edges
    return a != b and not (set(EDGES[a]) & set(EDGES[b]))


def masks(n, adj):
    nb = [0] * n
    for a in range(n):
        for b in range(n):
            if adj(a, b):
                nb[a] |= 1 << b
    return nb


def popc(x):
    return bin(x).count("1")


def is_induced_cycle(S, nb):
    vs = [v for v in range(len(nb)) if S >> v & 1]
    if any(popc(nb[v] & S) != 2 for v in vs):
        return False
    seen, fr = 1 << vs[0], 1 << vs[0]
    while fr:
        nf = 0
        for v in range(len(nb)):
            if fr >> v & 1:
                nf |= nb[v] & S
        nf &= ~seen
        seen |= nf
        fr = nf
    return seen == S


def perfect(n, nb):
    cnb = [((~nb[v]) & ((1 << n) - 1)) & ~(1 << v) for v in range(n)]
    for S in range(1 << n):
        c = popc(S)
        if c >= 5 and c % 2 == 1 and (is_induced_cycle(S, nb) or is_induced_cycle(S, cnb)):
            return False
    return True


def independent_sets(n, nb):
    ind = [False] * (1 << n)
    ind[0] = True
    for S in range(1, 1 << n):
        v = (S & -S).bit_length() - 1
        R = S & (S - 1)
        ind[S] = ind[R] and not (nb[v] & R)
    return ind


def clique_partitions(n, adj, k):
    """All maps col: V -> [k] whose colour classes are cliques, with col[0] = 0 (symmetry)."""
    out, col = [], [None] * n

    def rec(v):
        if v == n:
            out.append(tuple(col))
            return
        for c in range(k):
            if v == 0 and c != 0:
                continue
            if all(col[u] != c or adj(u, v) for u in range(v)):
                col[v] = c
                rec(v + 1)
        col[v] = None
    rec(0)
    return out


def rank_frac(rows):
    rows = [list(map(Fraction, r)) for r in rows]
    r, ncol = 0, len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                fac = rows[i][c] / rows[r][c]
                rows[i] = [x - fac * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def check_G10():
    nb = masks(N, conf)
    ind = independent_sets(N, nb)
    alpha = max(popc(S) for S in range(1 << N) if ind[S])
    maxs = [S for S in range(1 << N) if ind[S] and popc(S) == alpha]
    swap = any(not (S >> v & 1) and popc(nb[v] & S) == 1 for S in maxs for v in range(N))
    parts = clique_partitions(N, conf, alpha)
    ef_together = all(c[E_] == c[F_] for c in parts)
    unsplit = [(a, b) for a in range(N) for b in range(a + 1, N)
               if conf(a, b) and all(c[a] == c[b] for c in parts)]
    S0 = maxs[0]
    diffs = [[(S >> v & 1) - (S0 >> v & 1) for v in range(N)] for S in maxs[1:]]
    target = [0] * N
    target[E_], target[F_] = 1, -1
    in_D = rank_frac(diffs + [target]) == rank_frac(diffs)
    stars = sorted(sorted(EDGES[v] for v in range(N) if S >> v & 1) for S in maxs)
    print("G10: n=%d alpha=%d perfect=%s #max_indep=%d swap=%s #3-clique-partitions=%d"
          % (N, alpha, perfect(N, nb), len(maxs), swap, len(parts)))
    print("  max indep sets (stars):", ["/".join(a + b for a, b in s) for s in stars])
    print("  e,f together in every partition:", ef_together,
          " unsplit edges:", [(EDGES[a], EDGES[b]) for a, b in unsplit])
    print("  e_e - e_f in span{chi_S - chi_T}:", in_D, " dim D =", rank_frac(diffs))
    return nb


# ---------------------------------------------------------------- cubic 18-vertex example
def cubic18():
    # copy c in {0,1}: U_c = {0,1,2}, W_c = {0,1,2}; K33 minus (0,0); join u0^0-w0^1, w0^0-u0^1
    ed = []
    for c in range(2):
        for i in range(3):
            for j in range(3):
                if (i, j) != (0, 0):
                    ed.append((("u", c, i), ("w", c, j)))
    ed.append((("u", 0, 0), ("w", 1, 0)))  # e
    ed.append((("u", 1, 0), ("w", 0, 0)))  # f
    m = len(ed)

    def adj(a, b):
        return a != b and not (set(ed[a]) & set(ed[b]))
    parts = clique_partitions(m, adj, 3)  # = proper 3-edge-colourings with edge 0 coloured 0
    ok = all(c[m - 2] == c[m - 1] for c in parts)
    nb = masks(m, adj)
    print("cubic18: edges=%d  #3-edge-colourings(normalised)=%d  join edges same colour in all: %s"
          % (m, len(parts), ok))
    print("  perfect (SPGT, exhaustive over odd subsets):", perfect(m, nb))


# ---------------------------------------------------------------- n = 2 MILPs
def mis_milp(nv, edges):
    c = -np.ones(nv)
    if edges:
        A = np.zeros((len(edges), nv))
        for r, (a, b) in enumerate(edges):
            A[r, a] = A[r, b] = 1
        cons = [LinearConstraint(A, -np.inf, 1)]
    else:
        cons = []
    res = milp(c, constraints=cons, integrality=np.ones(nv), bounds=Bounds(0, 1))
    return round(-res.fun)


def phi(a):
    return -1 if a in (E_, F_) else a  # merge e and f


def checks_n2():
    words = list(itertools.product(range(N), repeat=2))
    idx = {w: i for i, w in enumerate(words)}

    def conf_word(x, y, adjl):
        return x != y and all(a == b or adjl(a, b) for a, b in zip(x, y))

    def conf_minus(a, b):
        return conf(a, b) and {a, b} != {E_, F_}
    # lambda_2: x ~ y iff confusable in G10^2 and phi(x) != phi(y)
    ed_lam = [(i, j) for i in range(len(words)) for j in range(i + 1, len(words))
              if conf_word(words[i], words[j], conf)
              and tuple(map(phi, words[i])) != tuple(map(phi, words[j]))]
    ed_g = [(i, j) for i in range(len(words)) for j in range(i + 1, len(words))
            if conf_word(words[i], words[j], conf)]
    ed_gm = [(i, j) for i in range(len(words)) for j in range(i + 1, len(words))
             if conf_word(words[i], words[j], conf_minus)]
    print("n=2: alpha(G10^2) =", mis_milp(len(words), ed_g),
          " lambda_2 (fibre-valid sets) =", mis_milp(len(words), ed_lam),
          " alpha((G10-ef)^2) =", mis_milp(len(words), ed_gm))
    # restricted swap test: pairs differing only by e<->f substitutions (the only rigid pairs)
    nbr = {i: set() for i in range(len(words))}
    for i, j in ed_g:
        nbr[i].add(j)
        nbr[j].add(i)
    best = 0
    for a, b in ed_g:
        x, y = words[a], words[b]
        if all(p == q or {p, q} == {E_, F_} for p, q in zip(x, y)):
            common = [v for v in range(len(words)) if v not in nbr[a] and v not in nbr[b]
                      and v not in (a, b)]
            loc = {v: k for k, v in enumerate(common)}
            sub = [(loc[i], loc[j]) for i, j in ed_g if i in loc and j in loc]
            best = max(best, mis_milp(len(common), sub) if common else 0)
    print("  restricted swap test in G10^2: max common independent set =", best, "(swap needs 8)")


def mu(rho):
    return max((rho - math.log2(1 + 4 * 2.0 ** (-P))) / (P + 1) for P in range(1, 200))


if __name__ == "__main__":
    check_G10()
    cubic18()
    checks_n2()
    for rho in (1.0, 0.5, 0.1, 0.01, 0.001):
        print("rho=%-6g  C_rho(G10) <= log2(3) - %.3e" % (rho, mu(rho)))
