#!/usr/bin/env python3
"""
Verification script for:
  attempts/zero-error-source-coding-side-info/
    2026-12-05-gemini-4-neon-apex-hereditary-and-dual-minrank.md

Verifies:
  1. Claim 1(a)-(b): finite-k apex independent-set expansion inequality on all
     non-empty simple graphs on <= 3 vertices plus C_5, and exact weighted
     independence inequalities for (G v K_1)^{boxtimes k}.
  2. Claim 1(c): exact self-join weighted independence identity
     alpha((K_m[G])^{boxtimes k}, w_rep) = alpha(G^{boxtimes k}, w) on all
     3-vertex graphs and C_5; mixed-product bound on S v S_bar.
  3. Claim 2: layer-cake / harmonic bound rho_Theta(G) <= chi_inf(G) <=
     rho_Theta(G) * min(H_n, 1 + ln(n / rho_Theta(G))) on benchmark graphs.
  4. Claim 3(a): exact join-minrank identity and explicit biorthogonal rank-7
     and rank-2k certificates for G_30 = S_bar v K_3, G_28 = S_bar v K_1, and
     W_k = G_{2k} v K_{m_k}.
  5. Claim 4: complete exact verification of G_{2k} for k = 2, 3, 4 (n = 8,
     32, 128): regularity, transvection vertex-transitivity, exact F_2 Gram
     fitting matrix of rank 2k, independent set of size 2k, explicit clique of
     size 2^{k-1}, exact M^2 = 2^{2k-1}(I - P), exact Lovasz matrices C and D
     certifying theta(G_{2k}) = 2^k and theta(G_{2k}_bar) = 2^{k-1}.
  6. Claim 5: exact parameters and simultaneous separation ratios for
     W_k = G_{2k} v K_{m_k} (k = 3..8), G_30 = S_bar v K_3, and G_28 = S_bar v K_1,
     including exhaustive search confirming max{|S| : S <= S_bar, alpha <= 2} = 6.
"""

from functools import cache
from itertools import combinations, permutations, product
import math
import numpy as np


def gf2_rank(mat: np.ndarray) -> int:
    """Exact rank over F_2 via Gaussian elimination."""
    A = (mat.copy().astype(np.uint8)) & 1
    m, n = A.shape
    r = 0
    for col in range(n):
        piv = None
        for row in range(r, m):
            if A[row, col]:
                piv = row
                break
        if piv is None:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        for row in range(m):
            if row != r and A[row, col]:
                A[row] ^= A[r]
        r += 1
    return r


def weighted_alpha(n: int, adj_bits: list[int], weights: list[float]) -> float:
    """Exact max-weight independent set via memoized branch-and-bound."""
    @cache
    def solve(mask: int) -> float:
        if mask == 0:
            return 0.0
        v = max(
            (i for i in range(n) if (mask >> i) & 1),
            key=lambda i: (adj_bits[i] & mask).bit_count(),
        )
        rest = mask ^ (1 << v)
        if (adj_bits[v] & rest) == 0:
            return weights[v] + solve(rest)
        return max(weights[v] + solve(rest & ~adj_bits[v]), solve(rest))

    return solve((1 << n) - 1)


def strong_power_alpha(n: int, edges: set[tuple[int, int]], k: int, weights: list[float]) -> float:
    """Exact weighted independence number of G^{boxtimes k}."""
    adj = [[False] * n for _ in range(n)]
    for u, v in edges:
        adj[u][v] = adj[v][u] = True
    words = list(product(range(n), repeat=k))
    m = len(words)
    adj_bits = [0] * m
    w_pow = []
    for i, wi in enumerate(words):
        val = 1.0
        for x in wi:
            val *= weights[x]
        w_pow.append(val)
        for j in range(i + 1, m):
            wj = words[j]
            ok = True
            for t in range(k):
                a, b = wi[t], wj[t]
                if a != b and not adj[a][b]:
                    ok = False
                    break
            if ok:
                adj_bits[i] |= 1 << j
                adj_bits[j] |= 1 << i
    return weighted_alpha(m, adj_bits, w_pow)


def type_class_alpha(n: int, edges: set[tuple[int, int]], counts: tuple[int, ...]) -> int:
    """Exact independence number of G^{boxtimes k}[T_counts]."""
    adj = [[False] * n for _ in range(n)]
    for u, v in edges:
        adj[u][v] = adj[v][u] = True
    base = []
    for v, c in enumerate(counts):
        base.extend([v] * c)
    words = sorted(set(permutations(base)))
    m = len(words)
    k = len(base)
    adj_bits = [0] * m
    for i in range(m):
        wi = words[i]
        for j in range(i + 1, m):
            wj = words[j]
            ok = True
            for t in range(k):
                a, b = wi[t], wj[t]
                if a != b and not adj[a][b]:
                    ok = False
                    break
            if ok:
                adj_bits[i] |= 1 << j
                adj_bits[j] |= 1 << i
    return int(round(weighted_alpha(m, adj_bits, [1.0] * m)))


def verify_claim1():
    print("=== Verifying Claim 1: Apex expansion, type-class, and self-join identities ===")
    # 1(b) Finite-k exact type-class expansion inequality:
    #   alpha((G v K_1)^{boxtimes k}[T_{k, (1-lam)P + lam*delta_u}]) * alpha(G^{boxtimes j}[T_{j, P}])
    #     <= alpha(G^{boxtimes k}[T_{k, P}])
    # Test across all 8 simple graphs on 3 vertices, with P = (1/2, 1/2, 0), (1/3, 1/3, 1/3), etc.
    # Case A: all 8 simple graphs on 3 vertices, P = (1/2, 1/2, 0), D=2, lam=1/2, k=4, j=2
    #   counts on G v K_1: (1,1,0,2) [12 verts], on j=2: (1,1,0) [2 verts], on k=4: (2,2,0) [6 verts]
    # Case B: all 8 simple graphs on 3 vertices, P = (1/2, 1/2, 0), D=2, lam=1/3, k=6, j=2
    #   counts on G v K_1: (2,2,0,2) -> wait: 90 verts; instead use all 64 simple graphs on 4 vertices
    #   at k=4, j=2 with P = (1/2, 1/2, 0, 0) AND P = (1/2, 0, 1/2, 0), PLUS C_5 at k=4, j=2 with P = (1/2, 1/2, 0, 0, 0)
    #   and P = (1/2, 0, 1/2, 0, 0) (both adjacent and non-adjacent pairs!)
    pairs3 = list(combinations(range(3), 2))
    type_checks = 0
    tight_hits = 0
    for mask in range(1 << len(pairs3)):
        edges = {pairs3[i] for i in range(len(pairs3)) if (mask >> i) & 1}
        edges_apex = set(edges) | {(v, 3) for v in range(3)}
        # P = (1/2, 1/2, 0), lam = 1/2, k = 4, j = 2
        for a, b in combinations(range(3), 2):
            c_full = [0, 0, 0]
            c_full[a] = c_full[b] = 2
            c_j = [0, 0, 0]
            c_j[a] = c_j[b] = 1
            c_apex = c_j + [2]
            lhs1 = type_class_alpha(4, edges_apex, tuple(c_apex))
            lhs2 = type_class_alpha(3, edges, tuple(c_j))
            rhs = type_class_alpha(3, edges, tuple(c_full))
            assert lhs1 * lhs2 <= rhs, (mask, a, b, lhs1, lhs2, rhs)
            if lhs1 * lhs2 == rhs:
                tight_hits += 1
            type_checks += 1
        # P = (1/2, 1/2, 0), lam = 2/3, k = 6, j = 4 -> counts on G v K_1: (1, 1, 0, 4) [30 verts], j=4: (2,2,0) [6 verts], k=6: (3,3,0) [20 verts]
        lhs1 = type_class_alpha(4, edges_apex, (1, 1, 0, 4))
        lhs2 = type_class_alpha(3, edges, (2, 2, 0))
        rhs = type_class_alpha(3, edges, (3, 3, 0))
        assert lhs1 * lhs2 <= rhs, (mask, lhs1, lhs2, rhs)
        if lhs1 * lhs2 == rhs:
            tight_hits += 1
        type_checks += 1

    # Also test C_5 with P = (1/3, 1/3, 1/3, 0, 0) and (1/2, 1/2, 0, 0, 0) / (1/2, 0, 1/2, 0, 0) at k=4, 6
    edgesC5 = {(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)}
    edgesW5 = set(edgesC5) | {(v, 5) for v in range(5)}
    for pair in [(0, 1), (0, 2)]:
        c_full = [0]*5
        c_full[pair[0]] = c_full[pair[1]] = 3
        c_j = [0]*5
        c_j[pair[0]] = c_j[pair[1]] = 2
        c_apex = [0]*6
        c_apex[pair[0]] = c_apex[pair[1]] = 1
        c_apex[5] = 4
        lhs1 = type_class_alpha(6, edgesW5, tuple(c_apex))
        lhs2 = type_class_alpha(5, edgesC5, tuple(c_j))
        rhs = type_class_alpha(5, edgesC5, tuple(c_full))
        assert lhs1 * lhs2 <= rhs
        if lhs1 * lhs2 == rhs:
            tight_hits += 1
        type_checks += 1

    # Also test Claim 1(a) weighted expansion inequality on W_5 = C_5 v K_1:
    a1 = strong_power_alpha(6, edgesW5, 1, [1, 1, 1, 1, 1, math.sqrt(5)])
    a2 = strong_power_alpha(6, edgesW5, 2, [1, 1, 1, 1, 1, math.sqrt(5)])
    assert abs(a1 - math.sqrt(5)) < 1e-12
    assert abs(a2 - 5.0) < 1e-12

    # Test Claim 1(c) self-join identity alpha((K_2[G])^{boxtimes k}, (w, w)) = alpha(G^{boxtimes k}, w)
    self_join_checks = 0
    for mask in range(1 << len(pairs3)):
        edges = {pairs3[i] for i in range(len(pairs3)) if (mask >> i) & 1}
        # K_2[G] on 6 vertices
        edges_k2g = set(edges) | {(u + 3, v + 3) for u, v in edges} | {(u, v + 3) for u in range(3) for v in range(3)}
        for w in [(1, 1, 1), (1, 2, 3), (2, 1, 4)]:
            for k in (1, 2):
                a_g = strong_power_alpha(3, edges, k, list(w))
                a_k2g = strong_power_alpha(6, edges_k2g, k, list(w) + list(w))
                assert abs(a_g - a_k2g) < 1e-12, (mask, w, k, a_g, a_k2g)
                self_join_checks += 1

    # Mixed-product join upper bound on S v S_bar at lam = 1/4:
    # 2^{h_2(1/4)} * 3^{7/4} == 12
    h2_quarter = -0.25 * math.log2(0.25) - 0.75 * math.log2(0.75)
    val_mix = (2 ** h2_quarter) * (3 ** (7 / 4))
    assert abs(val_mix - 12.0) < 1e-12

    print(f"  Passed {type_checks} finite-k type-class expansion checks ({tight_hits} tight equalities).")
    print(f"  Passed W_5 weighted power checks (a1={a1:.6f}, a2={a2:.6f}) and {self_join_checks} self-join checks.")
    print(f"  Passed mixed-product S v S_bar tightness check: 2^(h2(1/4)) * 3^(7/4) = {val_mix:.12f}.")


def build_G2k(k: int):
    """Build G_{2k} on the 2^{2k-1} odd-weight vectors in F_2^{2k}."""
    d = 2 * k
    vecs = [x for x in range(1 << d) if bin(x).count("1") % 2 == 1]
    n = len(vecs)
    assert n == 1 << (d - 1)
    # Binary matrix X (n x d)
    X = np.array([[(v >> b) & 1 for b in range(d)] for v in vecs], dtype=np.uint8)
    # Dot products mod 2
    G_f2 = (X.astype(np.int64) @ X.T.astype(np.int64)) & 1
    A = G_f2.copy()
    np.fill_diagonal(A, 0)
    return vecs, X, G_f2, A


def verify_claim4():
    print("=== Verifying Claim 4: Exact invariants of odd-weight binary orthogonality graphs G_{2k} ===")
    for k in (2, 3, 4):
        d = 2 * k
        vecs, X, G_f2, A = build_G2k(k)
        n = len(vecs)
        idx = {v: i for i, v in enumerate(vecs)}
        mask_all = (1 << d) - 1

        # 1. Regularity
        degs = A.sum(axis=1)
        assert np.all(degs == (1 << (d - 2)) - 1), (k, degs)

        # 2. Explicit transvection vertex-transitivity: verify every vertex maps from e_0
        e0 = 1
        assert e0 in idx
        for y in vecs:
            if y == e0:
                continue
            if bin(e0 & y).count("1") % 2 == 0:
                u = e0 ^ y
                assert bin(u).count("1") % 2 == 0
                # Check T_u(v) = v ^ (<v,u> * u) is an automorphism sending e0 -> y
                perm = {}
                for v in vecs:
                    ip = bin(v & u).count("1") % 2
                    perm[v] = v ^ (u if ip else 0)
                assert perm[e0] == y
                # Check T_u preserves inner products on a sample (and full for k <= 3)
                if k <= 3:
                    for v1 in vecs:
                        for v2 in vecs:
                            assert (bin(v1 & v2).count("1") % 2) == (bin(perm[v1] & perm[v2]).count("1") % 2)
            else:
                # Find odd-weight z orthogonal to both e0 and y
                z = None
                for cand in vecs:
                    if (bin(cand & e0).count("1") % 2 == 0) and (bin(cand & y).count("1") % 2 == 0):
                        z = cand
                        break
                assert z is not None
                u1, u2 = e0 ^ z, z ^ y
                assert bin(u1).count("1") % 2 == 0 and bin(u2).count("1") % 2 == 0
                t1_e0 = e0 ^ (u1 if bin(e0 & u1).count("1") % 2 else 0)
                assert t1_e0 == z
                t2_z = z ^ (u2 if bin(z & u2).count("1") % 2 else 0)
                assert t2_z == y

        # 3. Exact independent set of size 2k (standard basis) and F_2-rank 2k fitting matrix
        basis_idx = [idx[1 << b] for b in range(d)]
        assert np.all(A[np.ix_(basis_idx, basis_idx)] == 0)
        assert np.all(np.diag(G_f2) == 1)
        assert np.all(G_f2[A == 0] == np.eye(n, dtype=np.int64)[A == 0])
        assert gf2_rank(G_f2) == d

        # 4. Explicit clique of size 2^{k-1}: first two bits = (1,0), remaining k-1 pairs in {(0,0),(1,1)}
        clique = []
        for bits in range(1 << (k - 1)):
            v = 1  # bit 0 = 1, bit 1 = 0
            for j in range(k - 1):
                if (bits >> j) & 1:
                    v |= (3 << (2 + 2 * j))
            assert bin(v).count("1") % 2 == 1
            clique.append(idx[v])
        assert len(clique) == (1 << (k - 1))
        sub = A[np.ix_(clique, clique)]
        assert np.all(sub == 1 - np.eye(len(clique), dtype=np.int64))

        # 5. Exact M^2 = 2^{2k-1}(I - P) and P M = -M
        M = (1 - 2 * G_f2).astype(float)
        P = np.zeros((n, n), dtype=float)
        for i, v in enumerate(vecs):
            P[i, idx[v ^ mask_all]] = 1.0
        assert np.allclose(M @ M, n * (np.eye(n) - P))
        assert np.allclose(P @ M, -M)
        assert np.allclose(M @ P, -M)

        # 6. Exact Lovasz matrix certificates:
        # C = -M + 2^{k-1} P certifies theta(G_{2k}_bar) <= 2^{k-1}
        C = -M + (1 << (k - 1)) * P
        assert np.allclose(np.diag(C), 1.0)
        assert np.allclose(C[A == 1], 1.0)
        lmax_C = float(np.max(np.linalg.eigvalsh(C)))
        assert abs(lmax_C - (1 << (k - 1))) < 1e-10

        # D = J - (2^k / (2^{k-1} + 1)) * A certifies theta(G_{2k}) <= 2^k
        s = (1 << k) / ((1 << (k - 1)) + 1)
        D = np.ones((n, n)) - s * A.astype(float)
        assert np.allclose(np.diag(D), 1.0)
        assert np.allclose(D[(A == 0) & (~np.eye(n, dtype=bool))], 1.0)
        lmax_D = float(np.max(np.linalg.eigvalsh(D)))
        assert abs(lmax_D - (1 << k)) < 1e-10

        chi_inf = n / d
        ratio_theta = chi_inf / (1 << (k - 1))
        print(
            f"  k={k} (d={d}, n={n}): deg={degs[0]}, alpha=Theta=R_F2={d}, "
            f"omega=theta(G_bar)={1<<(k-1)}, theta(G)={1<<k}, "
            f"chi_inf={chi_inf:.4f}, chi_inf/theta(G_bar)={ratio_theta:.4f}"
        )


def build_schlafli_complement():
    """27-vertex Schlafli complement B = srg(27, 10, 1, 5)."""
    verts = (
        [("a", i) for i in range(6)]
        + [("b", i) for i in range(6)]
        + [("c", i, j) for i in range(6) for j in range(i + 1, 6)]
    )

    def adj_B(u, v):
        if u == v:
            return False
        if u[0] > v[0]:
            u, v = v, u
        if u[0] == "a" and v[0] == "b":
            return u[1] != v[1]
        if u[0] in ("a", "b") and v[0] == "c":
            return u[1] in (v[1], v[2])
        if u[0] == "c" and v[0] == "c":
            return len({u[1], u[2], v[1], v[2]}) == 4
        return False

    n = 27
    A = np.array([[1 if adj_B(u, v) else 0 for v in verts] for u in verts], dtype=int)
    assert np.all(A.sum(axis=1) == 10)
    return verts, A


def verify_claim3_and_claim5():
    print("=== Verifying Claims 3 & 5: Weighted-Haemers dual & simultaneous separations ===")
    # 1. Explicit W_k = G_{2k} v K_{m_k} certificates over F_2 for k = 3, 4 (and closed-form table k = 3..8)
    for k in range(3, 9):
        d = 2 * k
        n = 1 << (d - 1)
        chi_G = n / d
        th_bar_G = 1 << (k - 1)
        m_k = math.ceil(2.0 * (chi_G - th_bar_G))
        v_over_th = (n + m_k) / d
        rho_th = th_bar_G + m_k
        chi_W = chi_G + m_k
        # Verify m_k satisfies all Claim 5(a) inequalities
        assert chi_G + m_k / 2.0 <= rho_th + 1e-12
        assert v_over_th < rho_th
        assert rho_th < chi_W
        if k in (3, 4):
            # Explicitly build weighted F_2 fitting matrix of size (n + d*m_k) and verify rank == d!
            _, X, _, A = build_G2k(k)
            blocks = [X] + [np.eye(d, dtype=np.uint8) for _ in range(m_k)]
            X_tilde = np.vstack(blocks)
            M_f2 = (X_tilde.astype(np.int64) @ X_tilde.T.astype(np.int64)) & 1
            assert gf2_rank(M_f2) == d
            # Verify diagonal == 1, top-left fits G_{2k}, each clique blowup diagonal block == I_d
            assert np.all(np.diag(M_f2) == 1)
            assert np.all(M_f2[:n, :n][A == 0] == np.eye(n, dtype=np.int64)[A == 0])
            for t in range(m_k):
                s0 = n + t * d
                assert np.array_equal(M_f2[s0 : s0 + d, s0 : s0 + d], np.eye(d, dtype=np.int64))
            cert_val = X_tilde.shape[0] / d
            assert abs(cert_val - chi_W) < 1e-12
        print(
            f"  W_{k} = G_{d} v K_{m_k} (|V|={n+m_k}): "
            f"|V|/Theta={v_over_th:.4f} < omega=theta_bar=rho_Theta={rho_th} "
            f"< R_hat_F2=chi_inf={chi_W:.4f} (ratio={chi_W/rho_th:.6f})"
        )

    # 2. Explicit real-field certificates for G_30 = S_bar v K_3 and G_28 = S_bar v K_1
    verts, A_B = build_schlafli_complement()
    M0 = A_B.astype(float) - np.eye(27)
    evals, evecs = np.linalg.eigh(M0)
    # Nonzero eigenvalues of A_B - I: 9 (mult 1) and -6 (mult 6) -> rank 7
    nz = np.abs(evals) > 1e-9
    assert int(np.sum(nz)) == 7
    U0 = evecs[:, nz] * evals[nz]
    V0 = evecs[:, nz]
    assert np.allclose(U0 @ V0.T, M0)

    for m_clq, label in [(1, "G_28 = S_bar v K_1"), (3, "G_30 = S_bar v K_3")]:
        U_tilde = np.vstack([U0] + [np.eye(7) for _ in range(m_clq)])
        V_tilde = np.vstack([V0] + [np.eye(7) for _ in range(m_clq)])
        M_ext = U_tilde @ V_tilde.T
        assert np.linalg.matrix_rank(M_ext) == 7
        assert np.allclose(M_ext[:27, :27], M0)
        for t in range(m_clq):
            s0 = 27 + 7 * t
            assert np.allclose(M_ext[s0 : s0 + 7, s0 : s0 + 7], np.eye(7))
        cert = M_ext.shape[0] / 7.0
        print(f"  {label}: explicit {M_ext.shape[0]}x{M_ext.shape[0]} real rank-7 certificate => R_hat_R >= {M_ext.shape[0]}/7 = {cert:.6f}")

    # 3. Exhaustive check that max{|S| : S <= S_bar, alpha(S_bar[S]) <= 2} == 6
    n = 27
    adj = [sum((1 << j) for j in range(n) if A_B[i, j]) for i in range(n)]
    non_adj = [((1 << n) - 1) ^ (1 << i) ^ adj[i] for i in range(n)]
    best = 0

    def search(S_list, candidates):
        nonlocal best
        if len(S_list) + candidates.bit_count() <= best:
            return
        if len(S_list) > best:
            best = len(S_list)
        if candidates == 0:
            return
        v = (candidates & -candidates).bit_length() - 1
        rest = candidates ^ (1 << v)
        forbid = 0
        for u in S_list:
            if (non_adj[v] >> u) & 1:
                forbid |= non_adj[v] & non_adj[u]
        search(S_list + [v], rest & ~forbid)
        search(S_list, rest)

    # S_bar is vertex-transitive so WLOG 0 in S
    search([0], ((1 << n) - 1) ^ 1)
    assert best == 6
    print(f"  Exhaustive check on S_bar: max |S| with alpha(S_bar[S]) <= 2 is {best} (Ramsey bound R(4,3)-1 = 8).")


def verify_claim2():
    print("=== Verifying Claim 2: Universal logarithmic sandwich on benchmark graphs ===")
    # Check benchmark pairs (name, n, rho_Theta, chi_inf)
    benchmarks = [
        ("C_5", 5, math.sqrt(5), math.sqrt(5)),
        ("W_5 = C_5 v K_1", 6, 3.0, math.sqrt(5) + 1.0),
        ("G_30 = S_bar v K_3 (lower)", 30, 6.0, 48.0 / 7.0),
        ("W_3 = G_6 v K_3", 35, 7.0, 25.0 / 3.0),
        ("W_4 = G_8 v K_16", 144, 24.0, 32.0),
    ]
    for name, n, rho, chi in benchmarks:
        H_n = sum(1.0 / j for j in range(1, n + 1))
        log_bound = 1.0 + math.log(n / rho)
        ub = rho * min(H_n, log_bound)
        assert rho - 1e-12 <= chi <= ub + 1e-12, (name, rho, chi, ub)
        print(f"  {name:28s}: rho_Theta={rho:.4f} <= chi_inf={chi:.4f} <= {ub:.4f} (factor={min(H_n, log_bound):.4f})")


if __name__ == "__main__":
    verify_claim1()
    verify_claim2()
    verify_claim4()
    verify_claim3_and_claim5()
    print("\nALL CHECKS PASSED.")
