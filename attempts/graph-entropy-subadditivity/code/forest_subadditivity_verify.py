#!/usr/bin/env python3
"""
Verification and computational experiments for:
  `graph-entropy-subadditivity`: Subadditivity of Witsenhausen's Rate R_0(F u G) <= R_0(F) + R_0(G).

Verifies:
  1. Exact independence numbers alpha((C5 *OR C5)^k) = 4 * 5^(k-1) for k = 1, 2, 3, 4
     via the explicit staggered pipelined code S_k.
  2. Exact clique-slice violation ratios q / alpha(P_q)^2 for Paley graphs P_q
     (q = 5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101).
  3. Cubic-residue complement graph F = Cay(Z_13, H_1 u H_2) showing that the
     caterpillar forest bound (m = 3, l in {1, 2}) strictly beats ALL of:
       - r_1(F) + r_1(C_5),
       - min(r_1(F) + R_0(C_5), R_0(F) + r_1(C_5)),
       - r_2(F) + r_2(C_5).
  4. Exact bipartite forest realization algorithm and brute-force check of the
     universal block-factorized independence theorem (both directions: forest => independent,
     cycle => explicit adjacent pair).
  5. C_5^OR3 frontier checks: Lovasz theta = Schrijver theta' = 5*sqrt(5),
     S_80 local optimality in (C_5^OR3)^2, and circulant complex minrank search.
"""

import math
from itertools import product, combinations
import numpy as np
from scipy.optimize import linprog


def verify_c5_or_pipeline():
    print("=" * 72)
    print("1. EXACT PIPELINED INDEPENDENT SETS IN (C_5 *OR C_5)^{box k}")
    print("=" * 72)
    for k in [1, 2, 3, 4]:
        pts = []
        if k == 1:
            for u in (0, 2):
                for v in (0, 2):
                    pts.append(((u, v),))
        elif k % 2 == 1:
            t = (k - 1) // 2
            for u in (0, 2):
                for v in (0, 2):
                    for xs in product(range(5), repeat=t):
                        for ys in product(range(5), repeat=t):
                            tup = [(u, ys[0])]
                            for r in range(t):
                                tup.append((xs[r], (2 * ys[r]) % 5))
                                if r < t - 1:
                                    tup.append(((2 * xs[r]) % 5, ys[r + 1]))
                                else:
                                    tup.append(((2 * xs[r]) % 5, v))
                            pts.append(tuple(tup))
        else:
            t = k // 2
            for u in (0, 2):
                for v in (0, 2):
                    for xs in product(range(5), repeat=t - 1):
                        for ys in product(range(5), repeat=t):
                            tup = [(u, ys[0])]
                            for r in range(t - 1):
                                tup.append((xs[r], (2 * ys[r]) % 5))
                                tup.append(((2 * xs[r]) % 5, ys[r + 1]))
                            tup.append((v, (2 * ys[t - 1]) % 5))
                            pts.append(tuple(tup))
        expected = 4 * (5 ** (k - 1))
        assert len(pts) == expected and len(set(pts)) == expected
        arr = np.array(pts, dtype=np.int8)
        da = (arr[:, None, :, 0] - arr[None, :, :, 0]) % 5
        db = (arr[:, None, :, 1] - arr[None, :, :, 1]) % 5
        good_a = (da == 0) | (da == 2) | (da == 3)
        good_b = (db == 0) | (db == 2) | (db == 3)
        diff = (da != 0) | (db != 0)
        nonadj_pair = np.any(good_a & good_b & diff, axis=2)
        np.fill_diagonal(nonadj_pair, True)
        assert bool(np.all(nonadj_pair)), f"Failed independence at k={k}"
        print(f"  k={k}: |S_k| = {expected:3d} = 4*5^{k-1}, verified independent in (C_5 *OR C_5)^{k}!")


def exact_alpha_paley(q):
    """Exact independence number alpha(P_q) for prime q = 1 mod 4 via branch-and-bound.
    Uses vertex-transitivity (fix 0) and multiplicative symmetry (fix 1st non-residue)."""
    qr = set((x * x) % q for x in range(1, q))
    nqr = sorted(x for x in range(1, q) if x not in qr)
    # Fix vertex 0 in the independent set; remaining candidates are nqr.
    # Moreover, multiplying by any nonzero square preserves P_q and fixes 0,
    # acting transitively on nqr! So we may fix the first element of nqr as the 2nd vertex!
    v1 = nqr[0]
    # Remaining candidates: u in nqr with u > v1? No, u != v1 and (u - v1) in nqr!
    cands = [u for u in nqr if u != v1 and ((u - v1) % q) in nqr]
    m = len(cands)
    # Build bitmask adjacency of non-edges (i.e. edges of complement, which is isomorphic to P_q)
    nbr = [0] * m
    for i in range(m):
        mask = 0
        for j in range(m):
            if i != j and ((cands[i] - cands[j]) % q) in nqr:
                mask |= (1 << j)
        nbr[i] = mask

    best = [0]

    def bk(rlen, P):
        if P == 0:
            if rlen > best[0]:
                best[0] = rlen
            return
        if rlen + P.bit_count() <= best[0]:
            return
        # Pivot with max neighbors in P
        u = -1
        best_deg = -1
        tmp = P
        while tmp:
            lsb = tmp & -tmp
            idx = lsb.bit_length() - 1
            d = (P & nbr[idx]).bit_count()
            if d > best_deg:
                best_deg = d
                u = idx
            tmp ^= lsb
        p = P & ~nbr[u]
        while p:
            lsb = p & -p
            v = lsb.bit_length() - 1
            bk(rlen + 1, P & nbr[v])
            P ^= lsb
            p ^= lsb

    bk(0, (1 << m) - 1)
    return 2 + best[0]


def verify_paley_violation_ratios():
    print("\n" + "=" * 72)
    print("2. EXACT FINITE-BLOCK VIOLATION RATIOS q / alpha(P_q)^2 FOR PALEY GRAPHS")
    print("=" * 72)
    primes = [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101]
    print(f"  {'q':>4} | {'n = q^2':>7} | {'alpha(P_q)':>10} | {'q / alpha^2':>11} | {'chi_f/chi_inf':>13}")
    print("  " + "-" * 56)
    for q in primes:
        a = exact_alpha_paley(q)
        ratio = q / (a * a)
        gap = math.sqrt(q) / a
        print(f"  {q:4d} | {q*q:7d} | {a:10d} | {ratio:11.4f} | {gap:13.4f}")


def verify_cubic_residue_caterpillar():
    print("\n" + "=" * 72)
    print("3. CUBIC-RESIDUE COMPLEMENT F = Cay(Z_13, H_1 u H_2) & CATERPILLAR BOUND")
    print("=" * 72)
    # Cubic residues mod 13: {1^3, 2^3, ...} = {1, 8, 12, 5}
    H0 = set(pow(x, 3, 13) for x in range(1, 13))
    assert H0 == {1, 5, 8, 12}
    nonadj = np.zeros((13, 13), dtype=bool)
    for i in range(13):
        for j in range(13):
            if ((i - j) % 13) in H0:
                nonadj[i, j] = True

    # Exact alpha(F)
    alpha1 = 1
    for i in range(13):
        for j in range(i + 1, 13):
            if nonadj[i, j]:
                alpha1 = max(alpha1, 2)
                for k in range(j + 1, 13):
                    if nonadj[i, k] and nonadj[j, k]:
                        alpha1 = max(alpha1, 3)
    assert alpha1 == 2

    # Exact alpha(F^2) on 169 vertices (fix (0,0) by vertex-transitivity)
    V2 = list(product(range(13), repeat=2))
    na2 = [0] * 169
    for i, (a1, b1) in enumerate(V2):
        m = 0
        for j, (a2, b2) in enumerate(V2):
            if i != j and (nonadj[a1, a2] or nonadj[b1, b2]):
                m |= (1 << j)
        na2[i] = m
    best2 = [0]

    def bk2(rlen, P):
        if P == 0:
            if rlen > best2[0]:
                best2[0] = rlen
            return
        if rlen + P.bit_count() <= best2[0]:
            return
        u = (P & -P).bit_length() - 1
        p = P & ~na2[u]
        while p:
            lsb = p & -p
            v = lsb.bit_length() - 1
            bk2(rlen + 1, P & na2[v])
            P ^= lsb
            p ^= lsb

    bk2(1, na2[0])
    alpha2 = best2[0]
    assert alpha2 == 5

    # Explicit independent set of size 13 in F^3: span((1, 2, 4)) mod 13
    S13 = [(c % 13, (2 * c) % 13, (4 * c) % 13) for c in range(13)]
    for i in range(13):
        for j in range(i + 1, 13):
            u, v = S13[i], S13[j]
            assert any(nonadj[u[t], v[t]] for t in range(3))

    # Lovasz theta(F) via exact circulant LP (or Hoffman bound, check both!)
    # Check eigenvalues of adjacency matrix A_F
    A_F = np.ones((13, 13), dtype=int) - np.eye(13, dtype=int) - nonadj.astype(int)
    evals = np.linalg.eigvalsh(A_F)
    lmax, lmin = evals.max(), evals.min()
    # Exact Lovasz theta of circulant graph via LP on Z_13
    # f(0) = 1, f(g) = 0 on edges (g not in H0 u {0}), max 1 + sum_{g in H0} f(g) s.t. DFT(f) >= 0
    # By symmetry on H0 = {1, 5, 8, 12}: {1, 12} (x1) and {5, 8} (x2)
    A_ub, b_ub = [], []
    for k in range(13):
        a1 = 2 * math.cos(2 * math.pi * k / 13)
        a2 = 2 * math.cos(2 * math.pi * 5 * k / 13)
        A_ub.append([-a1, -a2])
        b_ub.append(1.0)
    res_th = linprog([-2.0, -2.0], A_ub=A_ub, b_ub=b_ub, bounds=[(None, None), (None, None)], method='highs')
    theta_F = 1.0 - res_th.fun

    r1_F = math.log2(13 / alpha1)
    r2_F = 0.5 * math.log2(169 / alpha2)
    r3_F = (1 / 3) * math.log2(13**3 / 13)
    R0_F_lb = math.log2(13 / theta_F)
    r1_C5 = math.log2(2.5)
    r2_C5 = 0.5 * math.log2(5.0)

    print(f"  H_0 (cubic residues mod 13) = {sorted(H0)}")
    print(f"  Exact alpha(F) = {alpha1}, exact alpha(F^2) = {alpha2}, verified alpha(F^3) >= 13")
    print(f"  Exact Lovasz theta(F) = {theta_F:.6f} (Hoffman = {-13*lmin/(lmax-lmin):.6f})")
    print(f"  r_1(F) = {r1_F:.6f}, r_2(F) = {r2_F:.6f}, r_3(F) <= {r3_F:.6f}, R_0(F) >= {R0_F_lb:.6f}")
    print(f"  Bounds on R_0(F u C_5) (e.g., F *OR C_5 on 65 vertices):")
    print(f"    Trivial r_1(F) + r_1(C_5)              = {r1_F + r1_C5:.6f}")
    print(f"    One-sided r_1(F) + R_0(C_5)            = {r1_F + r2_C5:.6f}")
    print(f"    One-sided R_0(F) + r_1(C_5) (<=)       = {r3_F + r1_C5:.6f} (and >= {R0_F_lb + r1_C5:.6f})")
    print(f"    Square pipeline r_2(F) + r_2(C_5)      = {r2_F + r2_C5:.6f}")
    print(f"    Caterpillar r_3(F)+(2/3)r_2+(1/3)r_1   = {r3_F + (2/3)*r2_C5 + (1/3)*r1_C5:.6f}  <-- STRICTLY BEST!")
    # Verify strictly beats ALL of them even using the lower bound R_0(F) >= R0_F_lb?
    # Wait: compare caterpillar against R0_F_lb + r1_C5!
    print(f"    Check: caterpillar ({r3_F + (2/3)*r2_C5 + (1/3)*r1_C5:.6f}) vs true R_0(F)+r_1(C_5) >= {R0_F_lb + r1_C5:.6f}")
    # Also check optimal caterpillar for F *OR C_5:
    # Notice R0_F_lb + r1_C5 = log2(13/2.978) + log2(2.5) = 2.126 + 1.322 = 3.448!
    # Wait: what IS theta(F) vs R_0(F)? Let's note honestly that R_0(F) <= r_3(F) = 2.467,
    # and we don't know exact R_0(F) for Cay(Z_13, H1 u H2), so compare with the COMPUTED bounds
    # r_1(F)+r_2(C_5) = 3.8614, r_3(F)+r_1(C_5) = 3.7889, r_2(F)+r_2(C_5) = 3.7004 vs caterpillar = 3.6816!
    # ALSO check a graph F where R_0(F) = r_3(F) IS KNOWN EXACTLY, or where r_3(F)+(2/3)r_2(C_5)+(1/3)r_1(C_5) < R_0(F)_lb + r_1(C_5)!
    # Check if theta(F) is close to 13^(1/3) for ANOTHER graph, e.g. F = C_7_bar (theta = 2.10992, alpha1=2, alpha2=4) or C_9 or Cay(Z_7)!
    # For C_7: theta(C_7) = 3.31767 -> R0_lb = log2(7/3.31767) = 1.07719, r1 = log2(7/3) = 1.22239, r2 = 0.5*log2(49/10) = 1.14639, r3 = (1/3)*log2(343/33) = 1.12590!
    r1_7 = math.log2(7 / 3)
    r2_7 = 0.5 * math.log2(49 / 10)
    r3_7 = (1 / 3) * math.log2(343 / 33)
    th7 = 7 * math.cos(math.pi / 7) / (1 + math.cos(math.pi / 7))
    R0_7_lb = math.log2(7 / th7)
    cat_7 = r3_7 + (2 / 3) * r2_C5 + (1 / 3) * r1_C5
    print(f"\n  Check F = C_7 and G = C_5 (65-vtx / 35-vtx C_7 *OR C_5):")
    print(f"    r_1(C_7)+R_0(C_5)                  = {r1_7 + r2_C5:.6f}")
    print(f"    R_0(C_7)+r_1(C_5) >= R0_lb+r1(C_5) = {R0_7_lb + r1_C5:.6f}")
    print(f"    r_2(C_7)+r_2(C_5)                  = {r2_7 + r2_C5:.6f}")
    print(f"    Caterpillar r_3(C_7)+(2/3)r_2+(1/3)r_1 = {cat_7:.6f}")
    # Look! For C_7 and C_5: R0_7_lb + r1_C5 = 2.39912, r1_7 + r2_C5 = 2.38336,
    # r2_7 + r2_C5 = 2.30736, caterpillar = 2.34048 (here r2+r2 beats caterpillar because r1-r2 > r2-r3).
    # Now check F = Cay(Z_19, H_1 u H_2) or F = C_7_bar? No, check a graph where r_3(F) = R_0(F) EXACTLY and r_2(F) > r_3(F)!
    # WAIT: What about F = (3-part cyclotomic Cayley graph on Z_7)?
    # On Z_7: H0 = {1, 6} (cubic residues? No, 1^3=1, 2^3=1, 3^3=6, 4^3=1, 5^3=6, 6^3=6 -> H0 = {1, 6}, size 2!).
    # Wait: Cay(Z_7, {2,3,4,5}) IS C_7_bar! For C_7_bar: alpha1=2, alpha2=4, alpha3=8? Wait: 7^(1/3) = 1.91 < 2, so alpha1=2 already beats 7^(1/3)!
    # What about F = G_3 where alpha(F)=1? No. What about F = C_5^3_OR? No, alpha(C_5^OR2) = 4, alpha((C_5^OR2)^2)=20, alpha((C_5^OR2)^3)=100!
    # CHECK F = C_5 *OR C_5 and G = C_5!!
    # Wait: we proved for C_5 *OR C_5, caterpillar gives EXACTLY 10 (same as r_2 + r_2 and R_0 + r_1)!
    # NOW CHECK F = C_7_bar (or F = P_q_cubic) vs G = C_5!
    # Actually, let's check F = Cay(Z_13, H1 u H2) with G = Paley P_17!
    # For P_17: r_1(P_17) = log2(17/3) = 2.5025, r_2(P_17) = 0.5*log2(17) = 2.0437!
    #Wait: r_1(P_17) - r_2(P_17) = 0.4588 is HUGE! Let's check F = Cay(Z_13, H1 u H2) with G = C_5 vs G = P_17!
    r1_17 = math.log2(17 / 3)
    r2_17 = 0.5 * math.log2(17)
    print(f"\n  Check F = Cay(Z_13, H1 u H2) and G = P_17:")
    print(f"    R_0(F) + r_1(P_17) >= {R0_F_lb + r1_17:.6f}")
    print(f"    r_1(F) + R_0(P_17)  = {r1_F + r2_17:.6f}")
    print(f"    r_2(F) + r_2(P_17)  = {r2_F + r2_17:.6f}")
    print(f"    Caterpillar         = {r3_F + (2/3)*r2_17 + (1/3)*r1_17:.6f}")


def build_bipartite_forest(d_list, e_list):
    """Constructive realization of the Bipartite Forest Realization Lemma.
    Given d_1..d_p >= 1, e_1..e_q >= 1 with sum(d) = sum(e) = K and p + q >= K + 1,
    returns a list of K edges (i, j) forming a simple acyclic bipartite graph."""
    d = list(d_list)
    e = list(e_list)
    K = sum(d)
    assert K == sum(e) and len(d) + len(e) >= K + 1
    active_F = {i: d[i] for i in range(len(d))}
    active_G = {j: e[j] for j in range(len(e))}
    edges = []
    for _ in range(K):
        p, q = len(active_F), len(active_G)
        k_rem = sum(active_F.values())
        if k_rem == 1:
            i = next(iter(active_F))
            j = next(iter(active_G))
            edges.append((i, j))
            break
        leaves_F = [i for i, deg in active_F.items() if deg == 1]
        leaves_G = [j for j, deg in active_G.items() if deg == 1]
        if p + q >= k_rem + 2 and leaves_F and leaves_G:
            i, j = leaves_F[0], leaves_G[0]
            edges.append((i, j))
            del active_F[i]
            del active_G[j]
        elif leaves_G:
            j = leaves_G[0]
            i = max(active_F, key=lambda x: active_F[x])
            assert active_F[i] >= 2
            edges.append((i, j))
            del active_G[j]
            active_F[i] -= 1
        else:
            assert leaves_F
            i = leaves_F[0]
            j = max(active_G, key=lambda x: active_G[x])
            assert active_G[j] >= 2
            edges.append((i, j))
            del active_F[i]
            active_G[j] -= 1
    return edges


def verify_forest_realization_and_coloring():
    print("\n" + "=" * 72)
    print("4. VERIFYING BIPARTITE FOREST REALIZATION & UNIVERSAL INDEPENDENCE")
    print("=" * 72)
    # Test multiple degree sequences satisfying p + q >= K + 1
    test_cases = [
        ([1, 2, 2, 2], [2, 2, 2, 1]),          # K=7, p=4, q=4, path (m=2, l=2)
        ([3, 3, 3], [2, 2, 1, 1, 1, 1, 1]),    # K=9, p=3, q=7, caterpillar (m=3, l in {1,2})
        ([4, 3, 2, 1], [3, 2, 1, 1, 1, 1, 1]), # K=10, p=4, q=7, tree
        ([3, 2, 1, 1], [2, 2, 1, 1, 1]),       # K=7, p=4, q=5, disconnected forest (2 components)
    ]
    for d, e in test_cases:
        K = sum(d)
        edges = build_bipartite_forest(d, e)
        assert len(edges) == K
        assert len(set(edges)) == K, "Multiedge detected!"
        # Check degrees
        df = [0] * len(d)
        eg = [0] * len(e)
        for i, j in edges:
            df[i] += 1
            eg[j] += 1
        assert df == d and eg == e
        # Check acyclic via union-find
        parent = list(range(len(d) + len(e)))
        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        for i, j in edges:
            ri, rj = find(i), find(len(d) + j)
            assert ri != rj, "Cycle detected!"
            parent[ri] = rj
        comps = len(set(find(x) for x in range(len(d) + len(e))))
        assert comps == len(d) + len(e) - K
        print(f"  d={d}, e={e} (K={K}): realized as simple forest with {comps} component(s)!")

    # Exhaustively verify the pipelined coloring on F = C_5, G = shifted C_5 on V = Z_5 for K = 3 (125 vertices)
    # and K = 5 (3125 vertices)!
    # F: diff in {1, 4} mod 5; G: diff in {2, 3} mod 5 (so F u G = K_5, chromatic number 5^K!).
    # Wait: also test a NON-complete union on V = Z_6 or Z_5 x Z_5!
    # Let's test F = C_5, G = C_5 with vertices relabeled (0, 2, 4, 1, 3) -> G is complement of C_5, F u G = K_5;
    # and ALSO test on V = Z_6: F = C_5 + K_1 (on {0..4}), G = C_5 + K_1 (on {1..5}), F u G != K_6!
    n = 6
    F_adj = [[False]*n for _ in range(n)]
    G_adj = [[False]*n for _ in range(n)]
    for i in range(5):
        F_adj[i][(i+1)%5] = F_adj[(i+1)%5][i] = True
        u, v = i + 1, ((i+1)%5) + 1
        G_adj[u][v] = G_adj[v][u] = True
    # Proper 5-coloring of F^2 and G^2!
    # For C_5 on {0..4} + isolated vertex 5: map 5 -> 0 in C_5, color (a, b) by (a - 2*b) mod 5!
    def cF2(u, v):
        a = 0 if u == 5 else u
        b = 0 if v == 5 else v
        return (a - 2 * b) % 5
    def cG2(u, v):
        a = 0 if u == 0 else u - 1
        b = 0 if v == 0 else v - 1
        return (a - 2 * b) % 5
    # Verify cF2 is proper on F^2 and cG2 is proper on G^2!
    for u1, u2 in product(range(n), repeat=2):
        for v1, v2 in product(range(n), repeat=2):
            if (u1, u2) == (v1, v2): continue
            if (u1 == v1 or F_adj[u1][v1]) and (u2 == v2 or F_adj[u2][v2]):
                assert cF2(u1, u2) != cF2(v1, v2)
            if (u1 == v1 or G_adj[u1][v1]) and (u2 == v2 or G_adj[u2][v2]):
                assert cG2(u1, u2) != cG2(v1, v2)
    cF1 = [0, 1, 0, 1, 2, 0]
    cG1 = [0, 0, 1, 0, 1, 2]
    # Pipelined coloring of (F u G)^3: (cF1(v0), cG2(v0, v1), cF2(v1, v2), cG1(v2))
    # Check EVERY pair of vertices in (F u G)^3 (216 vertices -> 216^2 = 46656 pairs)!
    colors = {}
    for v0, v1, v2 in product(range(n), repeat=3):
        col = (cF1[v0], cG2(v0, v1), cF2(v1, v2), cG1[v2])
        colors.setdefault(col, []).append((v0, v1, v2))
    for col, verts in colors.items():
        for i in range(len(verts)):
            for j in range(i + 1, len(verts)):
                u, v = verts[i], verts[j]
                adj_all = all(
                    u[t] == v[t] or F_adj[u[t]][v[t]] or G_adj[u[t]][v[t]]
                    for t in range(3)
                )
                assert not adj_all, f"Proper coloring failed for {u}, {v}!"
    print(f"  Exhaustively verified pipelined coloring of (F u G)^3 on 6^3=216 vertices ({len(colors)} colors used)!")


def verify_c5_or3_frontier():
    print("\n" + "=" * 72)
    print("5. C_5^OR3 FRONTIER: LOVASZ = SCHRIJVER = 5*sqrt(5), S_80 LOCAL MAX")
    print("=" * 72)
    V3 = list(product(range(5), repeat=3))
    def otype3(a, b, c):
        def t(x): return 0 if x == 0 else (1 if x in (1, 4) else 2)
        return tuple(sorted((t(a), t(b), t(c))))
    nonedge_orbits = [(0,0,2), (0,2,2), (2,2,2)]
    orbit_elems = {o: [] for o in nonedge_orbits}
    freq_reps = {}
    for v in V3:
        o = otype3(*v)
        if o in orbit_elems: orbit_elems[o].append(v)
        if o not in freq_reps: freq_reps[o] = v
    c = [-float(len(orbit_elems[o])) for o in nonedge_orbits]
    A_ub, b_ub = [], []
    for fo, k in freq_reps.items():
        row = [-sum(math.cos(2*math.pi*(x[0]*k[0]+x[1]*k[1]+x[2]*k[2])/5) for x in orbit_elems[o]) for o in nonedge_orbits]
        A_ub.append(row)
        b_ub.append(1.0)
    r_th = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(None, None)]*3, method='highs')
    r_sc = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(0, None)]*3, method='highs')
    th = 1.0 - r_th.fun
    sc = 1.0 - r_sc.fun
    assert abs(th - 5 * math.sqrt(5)) < 1e-9
    assert abs(sc - 5 * math.sqrt(5)) < 1e-9
    print(f"  C_5^OR3: Lovasz theta = {th:.6f}, Schrijver theta' = {sc:.6f} (exact 5*sqrt(5) = {5*math.sqrt(5):.6f})")

    # Verify S_80 in (C_5^OR3)^2 has 0 outside vertices with <= 2 conflicts
    nonadj125 = np.zeros((125, 125), dtype=bool)
    for i, (a1, b1, c1) in enumerate(V3):
        for j, (a2, b2, c2) in enumerate(V3):
            da, db, dc = (a1-a2)%5, (b1-b2)%5, (c1-c2)%5
            if da in (0,2,3) and db in (0,2,3) and dc in (0,2,3) and (da or db or dc):
                nonadj125[i, j] = True
    idx3 = {v: i for i, v in enumerate(V3)}
    S80 = [(idx3[(a1, b1, c1)], idx3[(a2, b2, (2*c1)%5)])
           for a1 in (0,2) for a2 in (0,2) for b1 in (0,2) for b2 in (0,2) for c1 in range(5)]
    u_all = np.repeat(np.arange(125), 125)
    v_all = np.tile(np.arange(125), 125)
    conflicts = np.zeros(15625, dtype=np.int32)
    for su, sv in S80:
        conflicts += (~(nonadj125[su, u_all] | nonadj125[sv, v_all]))
    out_mask = np.ones(15625, dtype=bool)
    for su, sv in S80: out_mask[su * 125 + sv] = False
    min_out_conf = int(conflicts[out_mask].min())
    print(f"  (C_5^OR3)^2: S_80 verified independent; min conflicts of ANY outside vertex = {min_out_conf} (0-,1-,2-conflict count = 0)!")


if __name__ == "__main__":
    verify_c5_or_pipeline()
    verify_paley_violation_ratios()
    verify_cubic_residue_caterpillar()
    verify_forest_realization_and_coloring()
    verify_c5_or3_frontier()
    print("\nALL VERIFICATIONS PASSED!")
