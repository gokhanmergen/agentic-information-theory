#!/usr/bin/env python3
"""
Verification script for the Universal sqrt(2) - 1 Barrier Theorem for
Separated-Scale Hierarchical Binary Deletion Codes.

Verifies:
1. Exact rational algebraic identities underlying the three-branch dual lower
   envelope Psi(p, q; a), its symmetry, separate convexity, and phase-boundary
   equivalences.
2. Exact closed-form attainment of Lambda_*(p_X, p_Y) across the entire unit
   square [0, 1]^2 (hyperbolic BGH phase via (p_L, p_R, u) and pure-run phase).
3. Same-half lower bound Lambda_*(p_X, p_Y) >= 2 - sqrt(2) and q >= 3 codebook
   pair count floor((q-1)^2 / 4).
4. Pointwise verification phi_{X,Y}(a) >= Psi(p_X, p_Y; a) and
   Lambda(X, Y) >= Lambda_*(p_X, p_Y) across random multi-level, multi-state,
   asymmetric hierarchies (all L=2,3 interleavings and branching scale trees).
5. Concrete finite binary string LCS checks verifying convergence to Lambda_*
   at (0.5, 0.5), (0.4, 0.4), and (0.3, 0.3), plus exact toroidal max-ratio-cycle
   checks on primitive necklaces of length <= 6.
"""

from fractions import Fraction
from itertools import combinations
import math
import numpy as np


# ------------------------------------------------------------------------------
# Exact dual-curve operations for piecewise-linear convex non-increasing curves
# ------------------------------------------------------------------------------

def eval_pl(pts, a):
    if len(pts) == 1:
        return 0.0
    if a <= pts[0][0]:
        return pts[0][1]
    if a >= pts[-1][0]:
        return pts[-1][1]
    for i in range(len(pts) - 1):
        a0, b0 = pts[i]
        a1, b1 = pts[i + 1]
        if a0 <= a <= a1:
            return b1 if a1 == a0 else b0 + (b1 - b0) * (a - a0) / (a1 - a0)
    return 0.0


def simplify_pl(pts):
    cleaned = []
    for a, b in pts:
        if cleaned and abs(a - cleaned[-1][0]) < 1e-13:
            cleaned[-1] = (a, min(b, cleaned[-1][1]))
        else:
            cleaned.append((a, b))
    while len(cleaned) >= 2 and cleaned[-1][1] < 1e-13 and cleaned[-2][1] < 1e-13:
        cleaned.pop()
    if len(cleaned) <= 2:
        return cleaned
    out = [cleaned[0]]
    for i in range(1, len(cleaned) - 1):
        a0, b0 = out[-1]
        a1, b1 = cleaned[i]
        a2, b2 = cleaned[i + 1]
        if abs((b1 - b0) / (a1 - a0) - (b2 - b1) / (a2 - a1)) > 1e-11:
            out.append((a1, b1))
    out.append(cleaned[-1])
    return out


def mix_Y_phi(w_phis):
    a_set = {0.0}
    for w, pts in w_phis:
        if w > 1e-15:
            for a, _ in pts:
                a_set.add(a)
    a_sorted = sorted(a_set)
    return simplify_pl([
        (a, sum(w * eval_pl(pts, a) for w, pts in w_phis if w > 1e-15))
        for a in a_sorted
    ])


def swap_phi(pts):
    if len(pts) == 1 and pts[0] == (0.0, 0.0):
        return [(0.0, 0.0)]
    sw = [(b, a) for a, b in reversed(pts)]
    if sw[0][0] > 1e-13:
        sw.insert(0, (0.0, sw[0][1]))
    return simplify_pl(sw)


def mix_X_phi(w_phis):
    return swap_phi(mix_Y_phi([(w, swap_phi(pts)) for w, pts in w_phis]))


def diag_lam(pts):
    for i in range(len(pts) - 1):
        a0, b0 = pts[i]
        a1, b1 = pts[i + 1]
        d0, d1 = b0 - a0, b1 - a1
        if d0 >= -1e-13 and d1 <= 1e-13:
            if abs(d0 - d1) < 1e-14:
                return 0.5 * (a0 + a1)
            return a0 + d0 / (d0 - d1) * (a1 - a0)
    return 0.0


def area_phi(pts):
    return sum(
        0.5 * (pts[i][1] + pts[i + 1][1]) * (pts[i + 1][0] - pts[i][0])
        for i in range(len(pts) - 1)
    )


P1 = [(0.0, 1.0), (1.0, 0.0)]
P0 = [(0.0, 0.0)]


# ------------------------------------------------------------------------------
# Exact closed-form universal barrier Psi(p, q; a) and Lambda_*(p, q)
# ------------------------------------------------------------------------------

def Psi(p, q, a):
    b1 = 0.0 if p <= 1e-15 else q * max(0.0, 1.0 - a / p)
    b2 = 0.0 if 1.0 - p <= 1e-15 else (1.0 - q) * max(0.0, 1.0 - a / (1.0 - p))
    val = max(b1, b2)
    if a < p and a < 1.0 - p and a < 1.0 - 1e-15:
        A = p * q + (1.0 - p) * (1.0 - q)
        b3 = (A - a) / (1.0 - a)
        if b3 > val:
            val = b3
    return val


def Lambda_star(p, q):
    l1 = p * q / (p + q) if (p + q) > 0 else 0.0
    l2 = (1.0 - p) * (1.0 - q) / (2.0 - p - q) if (2.0 - p - q) > 0 else 0.0
    A = p * q + (1.0 - p) * (1.0 - q)
    l3 = 1.0 - math.sqrt(max(0.0, 1.0 - A))
    if l3 <= min(p, 1.0 - p, q, 1.0 - q) + 1e-12:
        return 2.0 * l3, "BGH"
    return 2.0 * max(l1, l2), "PURE"


def verify_exact_identities():
    # 1. Exact rational verification of the two symmetry identities and phase equivalence
    fracs = [Fraction(k, 10) for k in range(1, 10)]
    for p in fracs:
        for q in fracs:
            A = p * q + (1 - p) * (1 - q)
            for a in fracs:
                for b in fracs:
                    lhs2 = (1 - p) * (1 - q) - (1 - q) * a - (1 - p) * b
                    rhs2 = ((1 - a) * (1 - b) - (1 - A)) + (p - a) * (b - q)
                    assert lhs2 == rhs2
                    lhs1 = p * q - q * a - p * b
                    rhs1 = ((1 - a) * (1 - b) - (1 - A)) + (1 - p - a) * (b - (1 - q))
                    assert lhs1 == rhs1
            # Phase equivalence: (1 - q)^2 - (1 - A) == (1 - p)*(1 - q) - q*(2 - p - q)
            assert (1 - q) ** 2 - (1 - A) == (1 - p) * (1 - q) - q * (2 - p - q)
            # Same-half identity: A == (1 + (1 - 2p)(1 - 2q))/2
            assert A == Fraction(1, 2) + Fraction(1, 2) * (1 - 2 * p) * (1 - 2 * q)

    # 2. Exact symmetry and separate convexity of Psi(p, q; a)
    rng = np.random.default_rng(2026)
    for a in np.linspace(0.0, 1.0, 101):
        assert abs(Psi(0.0, 0.0, a) - (1.0 - a)) < 1e-14
        assert abs(Psi(1.0, 1.0, a) - (1.0 - a)) < 1e-14
        assert abs(Psi(0.0, 1.0, a)) < 1e-14
        assert abs(Psi(1.0, 0.0, a)) < 1e-14

    qs = np.linspace(0.0, 1.0, 101)
    for p in np.linspace(0.0, 1.0, 51):
        for a in np.linspace(0.0, 0.99, 51):
            vals = np.array([Psi(p, q, a) for q in qs])
            assert np.min(np.diff(vals, 2)) >= -1e-13

    for _ in range(50000):
        p, q, a, b = rng.uniform(0.0, 1.0, 4)
        d1 = b - Psi(p, q, a)
        d2 = a - Psi(q, p, b)
        if abs(d1) > 1e-11 and abs(d2) > 1e-11:
            assert (d1 <= 0.0) == (d2 <= 0.0)

    # 3. Exact same-half bound Lambda_*(p, q) >= 2 - sqrt(2) and q >= 3 Turan count
    target = 2.0 - math.sqrt(2.0)
    for p in np.linspace(0.0, 0.5, 51):
        for q in np.linspace(0.0, 0.5, 51):
            val, _ = Lambda_star(p, q)
            assert val >= target - 1e-12
            val2, _ = Lambda_star(1.0 - p, 1.0 - q)
            assert val2 >= target - 1e-12

    for q_cnt in range(3, 30):
        # Minimum number of same-half pairs among q_cnt densities in [0, 1]
        m1 = (q_cnt + 1) // 2
        m2 = q_cnt // 2
        turan = m1 * (m1 - 1) // 2 + m2 * (m2 - 1) // 2
        assert turan == ((q_cnt - 1) ** 2) // 4

    print("[PASS] 1. Exact algebraic identities, symmetry, convexity, and same-half bound verified.")


def verify_exact_attainment():
    rng = np.random.default_rng(77)
    n_bgh, n_pure = 0, 0
    max_err_bgh = 0.0
    max_err_pure = 0.0

    for _ in range(3000):
        pX = float(rng.uniform(0.002, 0.998))
        pY = float(rng.uniform(0.002, 0.998))
        lstar, phase = Lambda_star(pX, pY)
        if phase == "BGH":
            lam = 0.5 * lstar
            p_L = (1.0 - pY - lam) / (2.0 * (1.0 - pY) - lam)
            p_R = pY / (2.0 * pY - lam)
            assert 0.0 < p_L <= pX + 1e-12 and pX <= p_R + 1e-12 < 1.0
            u = (p_R - pX) / (p_R - p_L)
            # Construct exact XYYX dual curve with X-blocks (p_L, p_R) of weights (u, 1-u)
            # and Y of global density pY!
            cL0 = mix_X_phi([(p_L, P1), (1.0 - p_L, P0)])
            cL1 = mix_X_phi([(p_L, P0), (1.0 - p_L, P1)])
            phi_L = mix_Y_phi([(pY, cL0), (1.0 - pY, cL1)])
            cR0 = mix_X_phi([(p_R, P1), (1.0 - p_R, P0)])
            cR1 = mix_X_phi([(p_R, P0), (1.0 - p_R, P1)])
            phi_R = mix_Y_phi([(pY, cR0), (1.0 - pY, cR1)])
            phi_fin = mix_X_phi([(u, phi_L), (1.0 - u, phi_R)])
            err = abs(2.0 * diag_lam(phi_fin) - lstar)
            max_err_bgh = max(max_err_bgh, err)
            # Check exact area conservation
            A = pX * pY + (1.0 - pX) * (1.0 - pY)
            assert abs(area_phi(phi_fin) - 0.5 * A) < 1e-12
            n_bgh += 1
        else:
            # Pure runs: either Y faster than X, or X faster than Y
            # Y faster: X in {0, 1} with (pX, 1-pX), Y mixes (pY, 1-pY) first
            phi_yfast = mix_X_phi([
                (pX, mix_Y_phi([(pY, P1), (1.0 - pY, P0)])),
                (1.0 - pX, mix_Y_phi([(pY, P0), (1.0 - pY, P1)])),
            ])
            phi_xfast = mix_Y_phi([
                (pY, mix_X_phi([(pX, P1), (1.0 - pX, P0)])),
                (1.0 - pY, mix_X_phi([(pX, P0), (1.0 - pX, P1)])),
            ])
            val = min(2.0 * diag_lam(phi_yfast), 2.0 * diag_lam(phi_xfast))
            err = abs(val - lstar)
            max_err_pure = max(max_err_pure, err)
            n_pure += 1

    assert max_err_bgh < 1e-12 and max_err_pure < 1e-12
    print(
        f"[PASS] 2. Exact attainment on [0,1]^2 verified "
        f"(BGH: {n_bgh} pairs, max err={max_err_bgh:.2e}; "
        f"PURE: {n_pure} pairs, max err={max_err_pure:.2e})."
    )


def eval_hierarchy(mats_X, mats_Y, seq):
    F = {(0, 0): P1, (0, 1): P0, (1, 0): P0, (1, 1): P1}
    tx, ty = 0, 0
    for ch in seq:
        if ch == 'X':
            M = mats_X[tx]
            Kn, Ko = M.shape
            Ky = mats_Y[ty].shape[1] if ty < len(mats_Y) else 1
            F = {
                (a, b): mix_X_phi([(M[a, k], F[(k, b)]) for k in range(Ko)])
                for a in range(Kn) for b in range(Ky)
            }
            tx += 1
        else:
            M = mats_Y[ty]
            Kn, Ko = M.shape
            Kx = mats_X[tx].shape[1] if tx < len(mats_X) else 1
            F = {
                (a, b): mix_Y_phi([(M[b, l], F[(a, l)]) for l in range(Ko)])
                for a in range(Kx) for b in range(Kn)
            }
            ty += 1
    # Compute exact global 0-densities
    vx = np.array([1.0, 0.0])
    for M in mats_X:
        vx = M @ vx
    vy = np.array([1.0, 0.0])
    for M in mats_Y:
        vy = M @ vy
    return F[(0, 0)], float(vx[0]), float(vy[0])


def all_shuffles(L):
    res = []
    for pos in combinations(range(2 * L), L):
        if 0 not in pos:
            continue
        s = ['Y'] * (2 * L)
        for p in pos:
            s[p] = 'X'
        res.append(''.join(s))
    return res


def verify_general_hierarchies():
    rng = np.random.default_rng(202607)
    a_probe = np.linspace(0.0, 1.0, 41)
    total_tests = 0
    worst_pt_margin = 1e9
    worst_lam_margin = 1e9
    max_area_err = 0.0

    # Test all L=2 shuffles (3) and all L=3 shuffles (10) with different asymmetric matrices
    for L, dims, trials in [(2, [2, 3, 1], 60), (3, [2, 3, 3, 1], 30)]:
        for seq in all_shuffles(L):
            for _ in range(trials):
                mx = [rng.dirichlet(np.ones(dims[t]), size=dims[t + 1]) for t in range(L)]
                my = [rng.dirichlet(np.ones(dims[t]), size=dims[t + 1]) for t in range(L)]
                phi, pX, pY = eval_hierarchy(mx, my, seq)
                A = pX * pY + (1.0 - pX) * (1.0 - pY)
                max_area_err = max(max_area_err, abs(area_phi(phi) - 0.5 * A))
                for a in a_probe:
                    margin = eval_pl(phi, a) - Psi(pX, pY, a)
                    worst_pt_margin = min(worst_pt_margin, margin)
                lstar, _ = Lambda_star(pX, pY)
                lam_margin = 2.0 * diag_lam(phi) - lstar
                worst_lam_margin = min(worst_lam_margin, lam_margin)
                total_tests += 1

    # Also test adaptive branching scale trees (where different sub-blocks choose opposite mix orders!)
    def build_random_tree(depth, p_hint=None):
        if depth == 0:
            # leaf: return (curve, p, q) for random bit pair? No, build joint (p, q) tree!
            pass
    # Build random valid (p, q)-consistent branching trees of mix_X (fixed q) and mix_Y (fixed p)
    def random_branching_node(p_set, q_set, depth):
        # Start from pure leaves and apply random mix_X / mix_Y operations
        if depth == 0:
            # Elementary 1-step X or Y mix on corners
            p = float(rng.uniform(0.0, 1.0))
            q = float(rng.uniform(0.0, 1.0))
            if rng.random() < 0.5:
                c0 = mix_X_phi([(p, P1), (1.0 - p, P0)])
                c1 = mix_X_phi([(p, P0), (1.0 - p, P1)])
                return mix_Y_phi([(q, c0), (1.0 - q, c1)]), p, q
            else:
                c0 = mix_Y_phi([(q, P1), (1.0 - q, P0)])
                c1 = mix_Y_phi([(q, P0), (1.0 - q, P1)])
                return mix_X_phi([(p, c0), (1.0 - p, c1)]), p, q
        # Choose randomly whether this node splits along X (fixed q) or along Y (fixed p)
        w = float(rng.uniform(0.1, 0.9))
        if rng.random() < 0.5:
            # Fixed q, two children with different p's (each independently picks X-first or Y-first!)
            q = float(rng.uniform(0.05, 0.95))
            p1, p2 = float(rng.uniform(0.0, 1.0)), float(rng.uniform(0.0, 1.0))
            ch1 = mix_Y_phi([(q, mix_X_phi([(p1, P1), (1 - p1, P0)])),
                             (1 - q, mix_X_phi([(p1, P0), (1 - p1, P1)]))])
            ch2 = mix_X_phi([(p2, mix_Y_phi([(q, P1), (1 - q, P0)])),
                             (1 - p2, mix_Y_phi([(q, P0), (1 - q, P1)]))])
            phi = mix_X_phi([(w, ch1), (1.0 - w, ch2)])
            return phi, w * p1 + (1.0 - w) * p2, q
        else:
            p = float(rng.uniform(0.05, 0.95))
            q1, q2 = float(rng.uniform(0.0, 1.0)), float(rng.uniform(0.0, 1.0))
            ch1 = mix_Y_phi([(q1, mix_X_phi([(p, P1), (1 - p, P0)])),
                             (1 - q1, mix_X_phi([(p, P0), (1 - p, P1)]))])
            ch2 = mix_X_phi([(p, mix_Y_phi([(q2, P1), (1 - q2, P0)])),
                             (1 - p, mix_Y_phi([(q2, P0), (1 - q2, P1)]))])
            phi = mix_Y_phi([(w, ch1), (1.0 - w, ch2)])
            return phi, p, w * q1 + (1.0 - w) * q2

    for _ in range(300):
        phi, pX, pY = random_branching_node(None, None, 1)
        A = pX * pY + (1.0 - pX) * (1.0 - pY)
        max_area_err = max(max_area_err, abs(area_phi(phi) - 0.5 * A))
        for a in a_probe:
            worst_pt_margin = min(worst_pt_margin, eval_pl(phi, a) - Psi(pX, pY, a))
        lstar, _ = Lambda_star(pX, pY)
        worst_lam_margin = min(worst_lam_margin, 2.0 * diag_lam(phi) - lstar)
        total_tests += 1

    assert max_area_err < 1e-12
    assert worst_pt_margin >= -1e-11
    assert worst_lam_margin >= -1e-11
    print(
        f"[PASS] 3. General hierarchy & branching-tree checks ({total_tests} instances): "
        f"max area err={max_area_err:.2e}, min(phi - Psi)={worst_pt_margin:+.2e}, "
        f"min(Lambda - Lambda_*)={worst_lam_margin:+.2e}."
    )


# ------------------------------------------------------------------------------
# Concrete finite binary string LCS DP + toroidal necklace checks
# ------------------------------------------------------------------------------

def lcs_len(a, b):
    m = len(b)
    dp = [0] * (m + 1)
    for ch in a:
        prev = 0
        for j, ch2 in enumerate(b):
            tmp = dp[j + 1]
            if ch == ch2:
                dp[j + 1] = prev + 1
            elif dp[j] > dp[j + 1]:
                dp[j + 1] = dp[j]
            prev = tmp
    return dp[m]


def make_dirt_block(zeros, ones, reps):
    return ("0" * zeros + "1" * ones) * reps


def verify_finite_strings():
    # 1. Balanced BGH: p_X = p_Y = 0.5, rational dirt 5/7 ("0010001") vs 2/7 ("1101110")
    # Dirt period 7 << Y period 100 << X block 1400 (total length 2800).
    # Exact asymptotic limit at p=5/7 is 10/17 ~= 0.58824 (vs global optimum 2-sqrt(2) ~= 0.58579).
    X_bgh = ("0010001") * 200 + ("1101110") * 200
    Y_bgh = ("0" * 50 + "1" * 50) * 28
    assert len(X_bgh) == len(Y_bgh) == 2800
    assert X_bgh.count("0") == Y_bgh.count("0") == 1400
    ratio_bgh = lcs_len(X_bgh, Y_bgh) / len(X_bgh)
    target_bgh = 2.0 - math.sqrt(2.0)
    assert target_bgh <= ratio_bgh <= target_bgh + 0.025

    # 2. Asymmetric BGH at p_X = p_Y = 0.4:
    # Exact optimal (p_L, p_R, u) = (0.32797, 0.81165, 0.85108).
    # Rational approximation: p_L = 1/3 ("011"), p_R = 4/5 ("00001"), u = 6/7.
    # Total len 1400: 1200 of p_L (400 copies of "011"), 200 of p_R (40 copies of "00001") -> 560 zeros (exact 0.4).
    X_asym = ("011") * 400 + ("00001") * 40
    Y_asym = ("0" * 20 + "1" * 30) * 28
    assert len(X_asym) == len(Y_asym) == 1400
    assert X_asym.count("0") == Y_asym.count("0") == 560
    ratio_asym = lcs_len(X_asym, Y_asym) / len(X_asym)
    target_asym = 2.0 - 2.0 * math.sqrt(2.0 * 0.4 * 0.6)
    assert target_asym <= ratio_asym <= target_asym + 0.025

    # 3. Pure-run phase at p_X = p_Y = 0.3:
    X_pure = "0" * 420 + "1" * 980
    Y_pure = ("0" * 12 + "1" * 28) * 35
    assert len(X_pure) == len(Y_pure) == 1400
    assert X_pure.count("0") == Y_pure.count("0") == 420
    ratio_pure = lcs_len(X_pure, Y_pure) / len(X_pure)
    assert 0.70 <= ratio_pure <= 0.715

    print(
        f"[PASS] 4. Concrete finite binary string LCS verified: "
        f"p=0.5 (n=2800): {ratio_bgh:.5f} (lim {target_bgh:.5f}); "
        f"p=0.4 (n=1400): {ratio_asym:.5f} (lim {target_asym:.5f}); "
        f"p=0.3 (n=1400): {ratio_pure:.5f} (lim 0.70000)."
    )


def has_pos_cycle(u, v, lam):
    Lu, Lv = len(u), len(v)
    match = (u[:, None] == v[None, :])
    d = np.zeros((Lu, Lv), dtype=np.float64)
    w_skip = -lam
    w_match = 2.0 - 2.0 * lam
    for _ in range(Lu * Lv):
        cand = np.maximum(np.roll(d, 1, axis=0) + w_skip, np.roll(d, 1, axis=1) + w_skip)
        m_prev = np.roll(np.roll(d, 1, axis=0), 1, axis=1) + w_match
        m_mask = np.roll(np.roll(match, 1, axis=0), 1, axis=1)
        cand = np.where(m_mask, np.maximum(cand, m_prev), cand)
        d_new = np.maximum(d, cand)
        if np.max(d_new - d) <= 1e-13:
            return False
        d = d_new
    cand = np.maximum(np.roll(d, 1, axis=0) + w_skip, np.roll(d, 1, axis=1) + w_skip)
    m_prev = np.roll(np.roll(d, 1, axis=0), 1, axis=1) + w_match
    m_mask = np.roll(np.roll(match, 1, axis=0), 1, axis=1)
    cand = np.where(m_mask, np.maximum(cand, m_prev), cand)
    return bool(np.max(cand - d) > 1e-11)


def exact_lambda_periodic(u_str, v_str):
    u = np.array([int(c) for c in u_str])
    v = np.array([int(c) for c in v_str])
    lo, hi = 0.0, 1.0
    for _ in range(28):
        mid = 0.5 * (lo + hi)
        if has_pos_cycle(u, v, mid):
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def verify_short_necklaces():
    def canonical(s):
        return min(s[i:] + s[:i] for i in range(len(s)))

    def is_primitive(s):
        n = len(s)
        return all(n % d != 0 or s[:d] * (n // d) != s for d in range(1, n))

    words = []
    for L in range(1, 7):
        seen = set()
        for mask in range(1 << L):
            s = format(mask, f"0{L}b")
            c = canonical(s)
            if c not in seen and is_primitive(c):
                seen.add(c)
                words.append(c)
    assert len(words) == 23

    # Verify that every triple of distinct primitive necklaces of length <= 6 has max pairwise Lambda >= 2/3
    M = len(words)
    lam_mat = np.ones((M, M))
    for i in range(M):
        for j in range(i + 1, M):
            lam_mat[i, j] = lam_mat[j, i] = exact_lambda_periodic(words[i], words[j])

    min_triple = 1.0
    best_triple = None
    for i in range(M):
        for j in range(i + 1, M):
            if lam_mat[i, j] >= min_triple:
                continue
            for k in range(j + 1, M):
                mx = max(lam_mat[i, j], lam_mat[i, k], lam_mat[j, k])
                if mx < min_triple:
                    min_triple = mx
                    best_triple = (words[i], words[j], words[k])

    assert abs(min_triple - 2.0 / 3.0) < 1e-6
    print(
        f"[PASS] 5. Exhaustive length<=6 primitive necklace check (23 words): "
        f"min triple max-Lambda = {min_triple:.6f} (= 2/3) at {best_triple}."
    )


if __name__ == "__main__":
    verify_exact_identities()
    verify_exact_attainment()
    verify_general_hierarchies()
    verify_finite_strings()
    verify_short_necklaces()
    print("\nALL VERIFICATION CHECKS PASSED.")
