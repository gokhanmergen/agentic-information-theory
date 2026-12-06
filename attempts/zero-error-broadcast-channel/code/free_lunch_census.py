"""Free-lunch census for small graphs with alpha(G) = clique-partition number (so Theta = alpha).

Usage:  python3 free_lunch_census.py            (all graphs on <= 7 vertices, networkx atlas)

For every graph G with at least one edge and alpha(G) = chi_bar(G) (minimum number of cliques
partitioning V; this holds e.g. for perfect graphs and gives Theta(G) = alpha(G)):

  SWAP  : there are adjacent a, b and an independent set I, |I| = alpha - 1, with I+a and I+b
          independent.  Then {a,b} plus the singletons of I is an independent family with
          alpha parts, and rho*(G) >= 1/alpha > 0 (attempt file, Proposition 4).
  SPLIT : every edge ab is split by some partition of V into alpha cliques.  Then
          rho*(G) = 0 (Lean: rate_gap_of_clique_covers).
  EXACT : for graphs in neither class, test exactly (rational LDL^T) whether I + xA - J/alpha is
          PSD for some x in {1/2,...,1/9}; if so, a separating optimal representation exists and
          rho*(G) = 0 rigorously (Lean: OrthoRep.rate_gap).
  SDP   : neither of the above; we solve the SDP  max t  s.t.  [[1, h^T], [h, gamma]] PSD,
          gamma_aa = 1, gamma_ab = 0 on non-edges, h_a >= 1/sqrt(alpha), gamma_ab <= 1 - t on
          edges.  t > 0 means a separating optimal representation exists (rho* = 0 by the Lean
          theorem OrthoRep.rate_gap, but only up to the numerical SDP certificate).
          t ~ 0 means every optimal representation has a coincident pair.

What it establishes: SWAP and SPLIT are exact combinatorial certificates (and are checked to be
mutually exclusive, as Proposition 5 predicts).  SDP outcomes are floating-point evidence only.
"""
import itertools
import sys

from fractions import Fraction

import networkx as nx
import numpy as np

try:
    import cvxpy as cp
except ImportError:  # SDP step optional
    cp = None


def independent_sets(G, size):
    nodes = list(G.nodes())
    for S in itertools.combinations(nodes, size):
        if all(not G.has_edge(u, v) for u, v in itertools.combinations(S, 2)):
            yield S


def alpha(G):
    n = G.number_of_nodes()
    for k in range(n, 0, -1):
        for _ in independent_sets(G, k):
            return k
    return 0


def clique_partitions(G):
    """All partitions of V(G) into cliques (as lists of frozensets)."""
    nodes = list(G.nodes())

    def rec(i, blocks):
        if i == len(nodes):
            yield [frozenset(b) for b in blocks]
            return
        v = nodes[i]
        for b in blocks:
            if all(G.has_edge(v, w) for w in b):
                b.append(v)
                yield from rec(i + 1, blocks)
                b.pop()
        blocks.append([v])
        yield from rec(i + 1, blocks)
        blocks.pop()

    yield from rec(0, [])


def has_swap(G, a):
    for I in independent_sets(G, a - 1):
        Iset = set(I)
        free = [v for v in G.nodes() if v not in Iset and all(not G.has_edge(v, w) for w in I)]
        for u, v in itertools.combinations(free, 2):
            if G.has_edge(u, v):
                return (u, v, I)
    return None


def all_edges_split(G, a):
    covers = [P for P in clique_partitions(G) if len(P) == a]
    split = set()
    for P in covers:
        lab = {v: i for i, B in enumerate(P) for v in B}
        for u, v in G.edges():
            if lab[u] != lab[v]:
                split.add(frozenset((u, v)))
    unsplit = [e for e in G.edges() if frozenset(e) not in split]
    return len(covers), unsplit


def rational_psd(M):
    """Exact LDL^T test of positive semidefiniteness for a symmetric Fraction matrix."""
    n = len(M)
    M = [row[:] for row in M]
    for k in range(n):
        d = M[k][k]
        if d < 0:
            return False
        if d == 0:
            if any(M[k][j] != 0 for j in range(k + 1, n)):
                return False
            continue
        for i in range(k + 1, n):
            f = M[i][k] / d
            for j in range(k + 1, n):
                M[i][j] -= f * M[k][j]
    return True


def exact_uniform_certificate(G, a):
    """Find x in {1/2,1/3,...,1/9} with I + x A - J/a PSD (exact). Such x gives a separating
    representation: Gram matrix I + x A, handle overlaps exactly 1/sqrt(a), beta = x < 1."""
    nodes = list(G.nodes())
    for den in range(2, 10):
        x = Fraction(1, den)
        M = [[Fraction(int(u == v)) + (x if G.has_edge(u, v) else 0) - Fraction(1, a)
              for v in nodes] for u in nodes]
        if rational_psd(M):
            return x
    return None


def sdp_separation(G, theta):
    nodes = list(G.nodes())
    n = len(nodes)
    idx = {v: i + 1 for i, v in enumerate(nodes)}
    Z = cp.Variable((n + 1, n + 1), PSD=True)
    t = cp.Variable()
    cons = [Z[0, 0] == 1]
    for v in nodes:
        cons += [Z[idx[v], idx[v]] == 1, Z[0, idx[v]] >= 1 / np.sqrt(theta)]
    for u, v in itertools.combinations(nodes, 2):
        if G.has_edge(u, v):
            cons += [Z[idx[u], idx[v]] <= 1 - t]
        else:
            cons += [Z[idx[u], idx[v]] == 0]
    prob = cp.Problem(cp.Maximize(t), cons)
    prob.solve(solver=cp.CLARABEL)
    return prob.status, float(t.value) if t.value is not None else float("nan")


def main(maxn=7):
    stats = {"graphs_with_edges": 0, "alpha_eq_chibar": 0, "swap": 0, "split": 0,
             "both": 0, "neither": 0}
    undecided = []
    for G in nx.graph_atlas_g():
        n = G.number_of_nodes()
        if n == 0 or n > maxn or G.number_of_edges() == 0:
            continue
        stats["graphs_with_edges"] += 1
        a = alpha(G)
        chibar = min(len(P) for P in clique_partitions(G))
        if a != chibar:
            continue
        stats["alpha_eq_chibar"] += 1
        sw = has_swap(G, a)
        ncov, unsplit = all_edges_split(G, a)
        if sw and not unsplit:
            stats["both"] += 1
        elif sw:
            stats["swap"] += 1
        elif not unsplit:
            stats["split"] += 1
        else:
            stats["neither"] += 1
            undecided.append((G, a, unsplit))
    print("census over all graphs on <=%d vertices with >=1 edge (networkx atlas)" % maxn)
    for k, v in stats.items():
        print("  %-18s %d" % (k, v))
    if undecided:
        print("undecided graphs (neither SWAP nor SPLIT):")
        for G, a, unsplit in undecided:
            line = "  n=%d alpha=%d edges=%s unsplit=%s" % (
                G.number_of_nodes(), a, sorted(G.edges()), unsplit)
            x = exact_uniform_certificate(G, a)
            line += "  exact certificate I + %s A - J/%d PSD: %s" % (x, a, x is not None)
            if cp is not None:
                status, t = sdp_separation(G, a)
                line += "  SDP status=%s t*=%.6f" % (status, t)
            print(line)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
