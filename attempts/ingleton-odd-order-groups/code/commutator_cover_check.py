"""Sanity checks for the commutator-cover lemma (2026-12-12 claude-opus-5-5 attempt).

For each test p-group G we enumerate the full subgroup lattice and check:

  Lemma 2 (cover lemma): for every subgroup K,
      [K,K] * gamma_3(G) * (G')^p  >=  G'   implies   K >= G'.

  We also compute, for every subgroup H, the invariants
      d(H) = log_p |H : Phi(H)|,  w(H) = log_p |H' : gamma_3(H) (H')^p|,  c(H) = class,
  and check  w(H) <= d(H)(d(H)-1)/2  and  |H| >= p^(d + w + c - 2)  (for nonabelian H),
  the two counting facts used in Theorem 4.

These are consistency checks of lemmas whose proofs are in the attempt file;
they do not test the Ingleton inequality itself (that was done for these
groups in verify_subgroup_action.py and earlier searches).

Run from the repository root:
    python3 attempts/ingleton-odd-order-groups/code/commutator_cover_check.py
"""

import os
import sys
from itertools import product
from math import comb

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_subgroup_action import (  # noqa: E402
    all_subgroups,
    cyclic_wreath_three,
    element_indices,
    generated_subgroup,
    scalar_semidirect,
    table_from_elements,
)


def direct_product_with_cyclic(table, n):
    m = len(table)
    elements = list(product(range(m), range(n)))
    return table_from_elements(
        elements, lambda a, b: (table[a[0]][b[0]], (a[1] + b[1]) % n)
    )


def unitriangular(n, p):
    """UT_n(F_p) as tuples of the strictly upper entries."""
    positions = [(i, j) for i in range(n) for j in range(i + 1, n)]

    def to_matrix(t):
        m = [[int(i == j) for j in range(n)] for i in range(n)]
        for (i, j), v in zip(positions, t):
            m[i][j] = v
        return m

    def multiply(a, b):
        x, y = to_matrix(a), to_matrix(b)
        z = [[sum(x[i][k] * y[k][j] for k in range(n)) % p for j in range(n)] for i in range(n)]
        return tuple(z[i][j] for i, j in positions)

    elements = list(product(range(p), repeat=len(positions)))
    return table_from_elements(elements, multiply)


class Group:
    def __init__(self, table, p):
        self.t = table
        self.p = p
        self.inv = [row.index(0) for row in table]

    def comm(self, a, b):
        t, inv = self.t, self.inv
        return t[t[t[inv[a]][inv[b]]][a]][b]

    def comm_subgroup(self, A, B):
        gens = {self.comm(a, b) for a in element_indices(A) for b in element_indices(B)}
        return generated_subgroup(self.t, sorted(gens))

    def power_subgroup(self, A):
        gens = set()
        for a in element_indices(A):
            x = 0
            for _ in range(self.p):
                x = self.t[x][a]
            gens.add(x)
        return generated_subgroup(self.t, sorted(gens))

    def join(self, *subs):
        gens = set()
        for s in subs:
            gens.update(element_indices(s))
        return generated_subgroup(self.t, sorted(gens))

    def invariants(self, H):
        """Return (d, w, c, derived, gamma3) for subgroup H (bitmask)."""
        p = self.p
        D = self.comm_subgroup(H, H)
        Phi = self.join(D, self.power_subgroup(H))
        d = log_p(H.bit_count() // Phi.bit_count(), p)
        gammas = [H, D]
        while gammas[-1].bit_count() > 1:
            nxt = self.comm_subgroup(gammas[-1], H)
            if nxt == gammas[-1]:
                raise AssertionError("not nilpotent")
            gammas.append(nxt)
        c = len(gammas) - 1  # gammas = [H, gamma_2, ..., gamma_{c+1} = 1]
        g3 = gammas[2] if len(gammas) > 2 else 1
        N = self.join(g3, self.power_subgroup(D))
        w = log_p(D.bit_count() // N.bit_count(), p)
        return d, w, c, D, g3, N


def log_p(n, p):
    k = 0
    while n > 1:
        assert n % p == 0
        n //= p
        k += 1
    return k


def check(name, table, p):
    G = Group(table, p)
    universe = (1 << len(table)) - 1
    subgroups = all_subgroups(table)
    d, w, c, Gd, g3, N = G.invariants(universe)
    cover_hits = 0
    for K in subgroups:
        KK = G.comm_subgroup(K, K)
        if G.join(KK, N) & Gd == Gd:  # [K,K] N >= G'
            cover_hits += 1
            assert K & Gd == Gd, (name, "cover lemma fails")
    nonab = 0
    for H in subgroups:
        dh, wh, ch, Dh, _, _ = G.invariants(H)
        assert wh <= comb(dh, 2)
        if Dh != 1:
            nonab += 1
            assert H.bit_count() >= p ** (dh + wh + ch - 2), (name, dh, wh, ch)
    print(
        f"{name}: |G|={len(table)}, d={d}, w={w}, class={c}, subgroups={len(subgroups)}, "
        f"covering subgroups={cover_hits} (all contain G'), nonabelian subgroups checked={nonab}"
    )


def main():
    check("C3 wr C3", cyclic_wreath_three(), 3)
    check("(C9)^2 rtimes C3 (scalar 4)", scalar_semidirect(9, 4, 3), 3)
    check("(C3 wr C3) x C3", direct_product_with_cyclic(cyclic_wreath_three(), 3), 3)
    check("UT_3(F_5)", unitriangular(3, 5), 5)
    check("UT_4(F_3)", unitriangular(4, 3), 3)


if __name__ == "__main__":
    main()
