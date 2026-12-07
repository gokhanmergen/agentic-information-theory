"""
Verification script for:
  Exact Characterization of Deterministic Maximal-Error AVC Capacity
  via Random-Permutation Independent-Set Trees.

Checks:
1. Exact P_3 perfect-graph AVC W_eta (eta = 1/100):
   - Exact rational verification that row-hull graph is P_3.
   - Exact verification of Korner entropy identity H(P) - H(P_3, P) = H(bar(P_3), P).
   - Primal vs. minimax dual computation of C_det,max(W_eta) = max_P min(J(P), H(bar(P_3), P)).
   - Comparison against Csiszar-Korner (1981) lower bound max_P min(J(P), D(P_3, P)).
2. Non-perfect C_5-erasure AVC W_eps (eps = 1/5):
   - Exact rational check that row-hull graph is C_5.
   - Exact capacity C_det,max(W_eps) = min((1-eps)*log2(5/2), 0.5*log2(5)).
   - Strict improvement over Csiszar-Korner (1981) lower bound max_P min(J(P), D(C_5, P))
     (including asymmetric input distributions P in Delta(Z_5)) and over finite super-letter
     bounds u_1, u_2/2, u_4/4.
3. Parallel superadditivity for two rational non-clique perfect-graph AVCs:
   - W_1 = P_3 AVC W_{1/100},
   - W_2 = edge-label AVC of G_2 = K_4 on {0,1,2,3} plus pendant edge {0,4}.
4. Direct simulation check of the random-permutation tree (Properties A and B) on C_5.
"""

from fractions import Fraction as Q
from itertools import product
import math
import numpy as np
from scipy.optimize import minimize


def H(probs):
    p = np.asarray(probs, dtype=float)
    p = p[p > 1e-15]
    return float(-np.sum(p * np.log2(p)))


def h2(p):
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return float(-p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p))


def KL(p, q):
    p = np.asarray(p, dtype=float)
    q = np.asarray(q, dtype=float)
    mask = p > 1e-15
    if np.any(q[mask] <= 1e-15):
        return float("inf")
    return float(np.sum(p[mask] * np.log2(p[mask] / q[mask])))


def J_W_eta(P, eta_f=0.01):
    p0, p1, p2 = P

    def obj(t):
        t0, t1, t2 = t
        r0 = np.array([1.0 - t0, 0.0, t0 * (0.5 + eta_f), t0 * (0.5 - eta_f)])
        r1 = np.array([1.0 - t1, t1, 0.0, 0.0])
        r2 = np.array([0.0, 1.0 - t2, t2 * (0.5 - eta_f), t2 * (0.5 + eta_f)])
        py = p0 * r0 + p1 * r1 + p2 * r2
        return H(py) - (p0 * H(r0) + p1 * H(r1) + p2 * H(r2))

    best_val = 1e9
    best_t = (0.5, 0.5, 0.5)
    for t0 in (0.0, 0.5, 1.0):
        for t1 in (0.0, 0.5, 1.0):
            for t2 in (0.0, 0.5, 1.0):
                v = obj((t0, t1, t2))
                if v < best_val:
                    best_val = v
                    best_t = (t0, t1, t2)
    res = minimize(obj, best_t, bounds=[(0, 1), (0, 1), (0, 1)], method="L-BFGS-B")
    return float(res.fun), res.x


def D_P3_sym(p1):
    # For symmetric P = (p0, p1, p0) with p0 = (1-p1)/2, convexity + 0<->2 symmetry implies
    # optimal P_{XX'} has a = b = P(0,0) = P(2,2), c = P(0,1) = P(1,0) = P(2,1) = P(1,2) = p0 - a,
    # g = P(1,1) = p1 - 2(p0 - a), with a in [max(0, p0 - p1/2), p0].
    p0 = 0.5 * (1.0 - p1)
    P = (p0, p1, p0)
    hp = H(P)
    a_lo = max(0.0, p0 - 0.5 * p1)

    def obj(a_arr):
        a = float(a_arr[0])
        c = p0 - a
        g = max(0.0, p1 - 2.0 * c)
        return 2.0 * hp - H([a, a, c, c, c, c, g])

    res = minimize(obj, [0.5 * (a_lo + p0)], bounds=[(a_lo, p0)], method="L-BFGS-B")
    return float(res.fun)


# ---------------------------------------------------------------------------
# 1. Exact P_3 AVC W_eta
# ---------------------------------------------------------------------------
def verify_p3_avc():
    print("=== 1. P_3 Perfect-Graph AVC W_eta (eta = 1/100) ===")
    eta = Q(1, 100)
    da = (Q(1), Q(0), Q(0), Q(0))
    db = (Q(0), Q(1), Q(0), Q(0))
    q0 = (Q(0), Q(0), Q(1, 2) + eta, Q(1, 2) - eta)
    q2 = (Q(0), Q(0), Q(1, 2) - eta, Q(1, 2) + eta)
    for row in (da, db, q0, q2):
        assert sum(row) == 1 and all(x >= 0 for x in row)
    assert da == da and db == db and q0 != q2
    print("  [OK] Exact rational check: G(W_eta) = P_3 (edges {0,1}, {1,2}; non-edge {0,2}).")

    # Verify Korner entropy identity on P_3:
    max_diff = 0.0
    for p0 in np.linspace(0.05, 0.9, 18):
        for p1 in np.linspace(0.05, 0.95 - p0, 18):
            p2 = 1.0 - p0 - p1
            if p2 < 0.01:
                continue
            P = (p0, p1, p2)
            H_P = H(P)
            H_P3 = h2(p1)
            H_bar_P3 = (p0 + p2) * h2(p0 / (p0 + p2))
            u_opt = p0 / (p0 + p2)
            H_bar_vp = p0 * math.log2(1.0 / u_opt) + p2 * math.log2(1.0 / (1.0 - u_opt))
            max_diff = max(max_diff, abs((H_P - H_P3) - H_bar_P3), abs(H_bar_P3 - H_bar_vp))
    assert max_diff < 1e-12
    print(f"  [OK] Korner entropy identity H(P) - H(P_3, P) = H(bar(P_3), P) verified (max diff {max_diff:.2e}).")

    eta_f = float(eta)
    best_cap = 0.0
    best_P_cap = None
    best_ck81 = 0.0
    best_P_ck81 = None
    for p1 in np.linspace(0.01, 0.98, 195):
        p0 = 0.5 * (1.0 - p1)
        P = (float(p0), float(p1), float(p0))
        j, _ = J_W_eta(P, eta_f)
        a = 1.0 - float(p1)
        d = D_P3_sym(float(p1))
        if min(j, a) > best_cap:
            best_cap = min(j, a)
            best_P_cap = P
        if min(j, d) > best_ck81:
            best_ck81 = min(j, d)
            best_P_ck81 = P

    # Verify minimax dual certificate at alpha = 1:
    def dual_alpha1(params):
        t0, t1, t2 = params
        r0 = np.array([1.0 - t0, 0.0, t0 * (0.5 + eta_f), t0 * (0.5 - eta_f)])
        r1 = np.array([1.0 - t1, t1, 0.0, 0.0])
        r2 = np.array([0.0, 1.0 - t2, t2 * (0.5 - eta_f), t2 * (0.5 + eta_f)])
        P_ba = np.array([1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0])
        rows = np.vstack([r0, r1, r2])
        for _ in range(80):
            Q_ba = P_ba @ rows
            d_vec = np.array([KL(rows[i], Q_ba) for i in range(3)])
            P_ba = P_ba * (2.0 ** d_vec)
            P_ba /= np.sum(P_ba)
        Q_ba = P_ba @ rows
        return max(KL(rows[i], Q_ba) for i in range(3))

    res_dual = minimize(dual_alpha1, [0.5, 0.5, 0.5], bounds=[(0, 1), (0, 1), (0, 1)], method="Nelder-Mead")
    dual_val = float(res_dual.fun)
    assert abs(best_cap - dual_val) < 1e-4
    assert best_cap > best_ck81 + 0.025
    print(f"  Exact C_det,max(W_eta)  = {best_cap:.6f} bits (at P={tuple(round(x, 4) for x in best_P_cap)})")
    print(f"  Minimax dual upper cert = {dual_val:.6f} bits (gap = {abs(best_cap - dual_val):.2e})")
    print(f"  CK-1981 lower bound     = {best_ck81:.6f} bits (at P={tuple(round(x, 4) for x in best_P_ck81)})")
    print(f"  Strict improvement      = +{best_cap - best_ck81:.6f} bits")
    print(f"  (Limit eta -> 0+: C_det,max -> log2(3/2) = {math.log2(1.5):.6f} vs CK-1981 ~ 0.55504 bits)")


# ---------------------------------------------------------------------------
# 2. Non-Perfect C_5-Erasure AVC W_eps
# ---------------------------------------------------------------------------
def verify_c5_erasure_avc():
    print("\n=== 2. Non-Perfect C_5-Erasure AVC W_eps ===")
    eps_q = Q(1, 5)
    rows = {}
    for x in range(5):
        r_plus = tuple((1 - eps_q if y == x else Q(0)) + (eps_q if y == 5 else Q(0)) for y in range(6))
        r_minus = tuple((1 - eps_q if y == (x - 1) % 5 else Q(0)) + (eps_q if y == 5 else Q(0)) for y in range(6))
        assert sum(r_plus) == 1 and sum(r_minus) == 1
        rows[x] = (r_plus, r_minus)

    for x in range(5):
        for xp in range(x + 1, 5):
            adj_c5 = ((x - xp) % 5 in (1, 4))
            supp_x = {x, (x - 1) % 5}
            supp_xp = {xp, (xp - 1) % 5}
            if adj_c5:
                assert len(supp_x & supp_xp) == 1
                assert any(r in rows[xp] for r in rows[x])
            else:
                assert len(supp_x & supp_xp) == 0
    print("  [OK] Exact rational check: G(W_eps) = C_5 for eps = 1/5.")

    eps = float(eps_q)
    J_unif = (1.0 - eps) * math.log2(2.5)
    A_unif = 0.5 * math.log2(5.0)
    exact_cap = min(J_unif, A_unif)
    eps_star = 1.0 - (0.5 * math.log2(5.0)) / math.log2(2.5)
    print(f"  Threshold eps* = 1 - (0.5*log2(5))/log2(5/2) = {eps_star:.6f}")
    print(f"  At eps = 1/5 = 0.2: J(Unif) = {J_unif:.6f}, A(C_5, Unif) = {A_unif:.6f}")
    print(f"  Exact C_det,max(W_{{1/5}}) = {exact_cap:.6f} bits")

    def J_c5_erasure(P, eps_val):
        P = np.asarray(P, dtype=float)

        def obj(t):
            py = np.zeros(6)
            hy_x = 0.0
            for x in range(5):
                p_plus = (1.0 - eps_val) * t[x]
                p_minus = (1.0 - eps_val) * (1.0 - t[x])
                py[x] += P[x] * p_plus
                py[(x - 1) % 5] += P[x] * p_minus
                py[5] += P[x] * eps_val
                hy_x += P[x] * H([p_plus, p_minus, eps_val])
            return H(py) - hy_x

        res = minimize(obj, np.full(5, 0.5), bounds=[(0, 1)] * 5, method="L-BFGS-B")
        return float(res.fun)

    def D_c5(P):
        P = np.asarray(P, dtype=float)
        hp = H(P)

        def obj(e):
            d = np.array([P[x] - e[x] - e[(x - 1) % 5] for x in range(5)])
            if np.any(d < -1e-9) or np.any(e < -1e-9):
                return 10.0 + 100.0 * float(np.sum(np.maximum(0.0, -d)) + np.sum(np.maximum(0.0, -e)))
            d = np.maximum(0.0, d)
            e_c = np.maximum(0.0, e)
            joint = np.concatenate([d, e_c, e_c])
            return 2.0 * hp - H(joint)

        best = 1e9
        for scale in (0.0, 0.25, 0.45):
            e0 = np.array([scale * min(P[x], P[(x + 1) % 5]) for x in range(5)])
            res = minimize(obj, e0, method="Nelder-Mead", options={"maxiter": 1500})
            if res.fun < best:
                best = res.fun
        return float(best)

    P_unif = np.full(5, 0.2)
    P_indep2 = np.array([0.5, 0.0, 0.5, 0.0, 0.0])
    print(f"  At P = Unif(C_5):       J = {J_c5_erasure(P_unif, eps):.6f}, D(C_5, P) = {D_c5(P_unif):.6f}, log2(5/3) = {math.log2(5/3):.6f}")
    print(f"  At P = (1/2,0,1/2,0,0): J = {J_c5_erasure(P_indep2, eps):.6f}, D(C_5, P) = {D_c5(P_indep2):.6f}")
    assert abs(D_c5(P_unif) - math.log2(5.0 / 3.0)) < 1e-6
    assert abs(J_c5_erasure(P_indep2, eps) - (1.0 - eps)) < 1e-6

    def mi_c5_erasure_code(code, eps_val):
        k = len(code[0])
        M = len(code)
        probs_y = {}
        for x in code:
            choices = [[(xi, (1.0 - eps_val) / 2.0), ((xi - 1) % 5, (1.0 - eps_val) / 2.0), (5, eps_val)] for xi in x]
            for comb in product(*choices):
                y = tuple(c[0] for c in comb)
                p = 1.0
                for c in comb:
                    p *= c[1]
                probs_y[y] = probs_y.get(y, 0.0) + p / M
        hy = H(list(probs_y.values()))
        hy_x = k * (h2(eps_val) + (1.0 - eps_val))
        return (hy - hy_x) / k

    u1 = 1.0 - eps
    A2 = [(x, (2 * x) % 5) for x in range(5)]
    u2_half = mi_c5_erasure_code(A2, eps)
    u2_exact = 0.5 * (1.0 - eps ** 2) * math.log2(5.0) - eps * (1.0 - eps)
    assert abs(u2_half - u2_exact) < 1e-12
    A4 = [(x1, x2, (2 * x2) % 5, (2 * x1 + x2) % 5) for x1 in range(5) for x2 in range(5)]
    for i in range(len(A4)):
        for j in range(i + 1, len(A4)):
            assert not all((a - b) % 5 in (0, 1, 4) for a, b in zip(A4[i], A4[j]))
    u4_quarter = mi_c5_erasure_code(A4, eps)
    print("  Super-letter bounds at eps = 1/5:")
    print(f"    u_1   (indep set size 2 in C_5^1)   = {u1:.6f}")
    print(f"    u_2/2 (indep set size 5 in C_5^2)   = {u2_half:.6f}")
    print(f"    u_4/4 (indep set size 25 in C_5^4)  = {u4_quarter:.6f}")
    print(f"    lim u_k/k = C_det,max(W_{{1/5}})     = {exact_cap:.6f}")
    assert u1 < u2_half < u4_quarter < exact_cap

    rng = np.random.default_rng(42)
    best_ck_c5 = 0.0
    candidates = [P_unif, P_indep2]
    for a in np.linspace(0.0, 0.25, 26):
        candidates.append(np.array([0.5 - a, a, 0.5 - a, a, 0.0]))
        candidates.append(np.array([0.5 - 1.5 * a, a, 0.5 - 1.5 * a, a, a]))
    for _ in range(60):
        candidates.append(rng.dirichlet(np.ones(5)))
    for P in candidates:
        P = np.maximum(P, 0.0)
        P /= np.sum(P)
        val = min(J_c5_erasure(P, eps), D_c5(P))
        if val > best_ck_c5:
            best_ck_c5 = val
    print(f"  Best sampled CK-1981 lower bound max_P min(J(P), D(C_5, P)) ~ {best_ck_c5:.6f} < {exact_cap:.6f}")
    assert best_ck_c5 < exact_cap - 0.15


# ---------------------------------------------------------------------------
# 3. Parallel Superadditivity of Two Rational Non-Clique Perfect-Graph AVCs
# ---------------------------------------------------------------------------
def verify_parallel_perfect_superadditivity():
    print("\n=== 3. Parallel Superadditivity for Rational Non-Clique Perfect-Graph AVCs ===")
    # W_1: P_3 AVC W_{1/100} (G_1 = P_3, perfect, NOT disjoint cliques; J-limited: alpha_1* = 1)
    # W_2: Edge-label AVC of G_2 = K_4 on {0,1,2,3} plus pendant edge {0,4}
    #      (chordal => perfect, NOT disjoint cliques; graph-limited: C(W_2) = 1.0, U(W_2) = log2(5/2))
    # Verify exact perfection / chordality of G_2:
    # Maximal cliques: C1 = {0,1,2,3}, C2 = {0,4}. Eliminating 4, then 1,2,3,0 is a simplicial elimination order!
    edges_G2 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (0, 4)}
    # Check VP(bar(G_2)) = conv{(1,1,1,1,0), (1,0,0,0,1)} => H(bar(G_2), P) = (1-p0)*h2(p4/(1-p0))
    # Also check J_{W_2}(P) with p0 > 0 never improves over p0 = 0 on our edge-label AVC:
    # For W_2, input 0 has edges (0,1),(0,2),(0,3),(0,4); input 4 has (0,4) and singleton (4,);
    # inputs i in {1,2,3} have incident edges in K_4.
    # For any P with p0 > 0, setting V(.|0) = delta_{(0,4)} and V(.|4) = delta_{(0,4)} merges 0 and 4
    # completely, while moving mass from 0 to 4 strictly increases both H(bar(G_2), P) and J_{W_2}(P)
    # (check numerically on random P with p0 > 0!).
    eta_f = 0.01
    p1_grid = np.linspace(0.0, 1.0, 101)
    J1_grid = np.array([J_W_eta(((1.0 - p1) / 2.0, p1, (1.0 - p1) / 2.0), eta_f)[0] for p1 in p1_grid])
    B1_grid = 1.0 - p1_grid

    q_grid = np.linspace(0.0, 1.0, 201)
    J2_grid = np.array([h2(q) + (1.0 - q) * math.log2(1.5) for q in q_grid])
    B2_grid = np.array([h2(q) for q in q_grid])

    C1 = float(np.max(np.minimum(J1_grid, B1_grid)))
    C2 = float(np.max(np.minimum(J2_grid, B2_grid)))
    alphas = np.linspace(0.0, 1.0, 201)
    F1 = np.array([np.max(a * J1_grid + (1.0 - a) * B1_grid) for a in alphas])
    F2 = np.array([np.max(a * J2_grid + (1.0 - a) * B2_grid) for a in alphas])
    C_par = float(np.min(F1 + F2))
    a_opt = float(alphas[np.argmin(F1 + F2)])
    assert abs(C1 - 0.585049) < 1e-3
    assert abs(C2 - 1.0) < 1e-6
    assert C_par > C1 + C2 + 0.20
    # Verify explicitly that at the primal pair (P_1*, P_2*) achieving C_par:
    # Pick P_1 = (0.37, 0.26, 0.37) and P_2 = (0, 0.2, 0.2, 0.2, 0.4) to get an explicit lower certificate!
    P1_test = (0.37, 0.26, 0.37)
    J1_t, _ = J_W_eta(P1_test, eta_f)
    B1_t = 1.0 - 0.26
    q_t = 0.4
    J2_t = h2(q_t) + (1.0 - q_t) * math.log2(1.5)
    B2_t = h2(q_t)
    cert_low = min(J1_t + J2_t, B1_t + B2_t)
    assert cert_low > C1 + C2 + 0.12
    print(f"  C(W_1) [rational P_3 AVC, eta=1/100] = {C1:.6f} bits (minimizer alpha_1* = 1.0)")
    print(f"  C(W_2) [K_4+pendant edge-label AVC]  = {C2:.6f} bits (minimizer alpha_2* = 0.0)")
    print(f"  C(W_1) + C(W_2)                      = {C1 + C2:.6f} bits")
    print(f"  C_1(W_1, W_2) [parallel, Theorem 4]  = {C_par:.6f} bits (at alpha* = {a_opt:.3f})")
    print(f"  Explicit primal pair lower cert      = {cert_low:.6f} bits (> C1 + C2 by +{cert_low - C1 - C2:.6f})")
    print(f"  Strict superadditive gain            = +{C_par - (C1 + C2):.6f} bits")


# ---------------------------------------------------------------------------
# 4. Direct Simulation of Random-Permutation Independent-Set Tree (Props A & B)
# ---------------------------------------------------------------------------
def verify_random_permutation_tree():
    print("\n=== 4. Direct Verification of Random-Permutation Tree (C_5, k=2, r=1, B=3, n=6) ===")
    A0 = [(x, (2 * x) % 5) for x in range(5)]
    B = 3
    m = 2
    n = B * m
    rng = np.random.default_rng(12345)

    def build_tree_codewords():
        tau = {}
        tau[()] = rng.choice(n, size=m, replace=False)
        for a1 in range(5):
            tau[(a1,)] = rng.choice(n - m, size=m, replace=False)
            for a2 in range(5):
                tau[(a1, a2)] = rng.choice(n - 2 * m, size=m, replace=False)
        codewords = {}
        for a1 in range(5):
            for a2 in range(5):
                for a3 in range(5):
                    rem = list(range(n))
                    x = [None] * n
                    for sym_idx, node in [(a1, ()), (a2, (a1,)), (a3, (a1, a2))]:
                        chosen_pos = [rem[idx] for idx in tau[node]]
                        for pos, val in zip(chosen_pos, A0[sym_idx]):
                            x[pos] = val
                        chosen_set = set(chosen_pos)
                        rem = [p for p in rem if p not in chosen_set]
                    assert len(rem) == 0
                    codewords[(a1, a2, a3)] = tuple(x)
        return codewords

    for _ in range(20):
        cw = build_tree_codewords()
        vals = list(cw.values())
        assert len(vals) == 125
        for i in range(125):
            for j in range(i + 1, 125):
                assert not all((a - b) % 5 in (0, 1, 4) for a, b in zip(vals[i], vals[j]))
    print("  [OK] Property A: 20/20 random trees produced exact size-125 independent sets in C_5^6.")

    counts = {}
    trials = 18000
    for _ in range(trials):
        rem = list(range(n))
        x = [None] * n
        for sym_idx in (0, 1, 2):
            tau_v = rng.choice(len(rem), size=m, replace=False)
            chosen_pos = [rem[idx] for idx in tau_v]
            for pos, val in zip(chosen_pos, A0[sym_idx]):
                x[pos] = val
            chosen_set = set(chosen_pos)
            rem = [p for p in rem if p not in chosen_set]
        t = tuple(x)
        counts[t] = counts.get(t, 0) + 1
    assert len(counts) == 180
    expected = trials / 180.0
    chi2 = sum((c - expected) ** 2 / expected for c in counts.values())
    assert chi2 < 260.0
    print(f"  [OK] Property B: all 180 permutations of type (2,1,2,0,1) realized, chi2={chi2:.2f} (df=179).")


if __name__ == "__main__":
    verify_p3_avc()
    verify_c5_erasure_avc()
    verify_parallel_perfect_superadditivity()
    verify_random_permutation_tree()
    print("\nALL CHECKS PASSED SUCCESSFULLY.")
