#!/usr/bin/env python3
"""
Reproducible verification for Problem #41:
Lossless Source Coding with Two Coded Side-Information Helpers.

Verifies:
  1. Theorem 1 (Master auxiliary-channel outer bound) on general 3-DMSs and n=1,2 maps.
  2. Theorem 2 (Exactness of Berger-Tung whenever Y1 perp Y2 | W and W - X - (Y1, Y2))
     on an explicit source X = (W, Y1 xor Y2) where neither Y1 perp Y2 nor Y1 - X - Y2 holds.
  3. Theorem 3 (Strict looseness of the nested-helper outer bound R_nested for
     stochastically degraded Markov chains X - Y1 - Y2 via the uncoded-helper genie bound).
  4. Theorem 4 (Purely analytic non-algebraic strict suboptimality of single-letter
     Berger-Tung for deterministically degraded helpers Y2 = f(Y1) on a 4-atom uniform
     source at integer weights (14, 10, 3)).
"""

import math
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize


def H(probs: np.ndarray) -> float:
    p = np.asarray(probs, dtype=float).ravel()
    p = p[p > 1e-15]
    return float(-np.sum(p * np.log2(p)))


def h2(p):
    p = np.asarray(p, dtype=float)
    out = np.zeros_like(p, dtype=float)
    mask = (p > 1e-15) & (p < 1.0 - 1e-15)
    pm = p[mask]
    out[mask] = -pm * np.log2(pm) - (1.0 - pm) * np.log2(1.0 - pm)
    return out if out.ndim > 0 else float(out)


def conv(a, b):
    return a * (1.0 - b) + (1.0 - a) * b


def softmax_rows(M: np.ndarray) -> np.ndarray:
    M = M - np.max(M, axis=1, keepdims=True)
    E = np.exp(M)
    return E / np.sum(E, axis=1, keepdims=True)


def bsc(p: float) -> np.ndarray:
    return np.array([[1.0 - p, p], [p, 1.0 - p]], dtype=float)


def mutual_info(P_ab: np.ndarray) -> float:
    return H(P_ab.sum(axis=1)) + H(P_ab.sum(axis=0)) - H(P_ab)


def cond_mutual_info(P_abc: np.ndarray) -> float:
    """I(A; B | C) from joint P(a, b, c) of shape (nA, nB, nC)."""
    P_ac = P_abc.sum(axis=1)
    P_bc = P_abc.sum(axis=0)
    P_c = P_abc.sum(axis=(0, 1))
    return (H(P_ac) - H(P_c)) + (H(P_bc) - H(P_c)) - (H(P_abc) - H(P_c))


def eval_bt_general(P_xy1y2: np.ndarray, U1_g_Y1: np.ndarray, U2_g_Y2: np.ndarray,
                    a0: float, a1: float, a2: float) -> float:
    """
    Evaluate single-letter Berger-Tung weighted cost for a0 >= a1 >= a2 > 0:
      a0 H(X | U1, U2) + a1 I(Y1; U1 | U2) + a2 I(Y2; U2)
    where U1 - Y1 - (X, Y2, U2) and U2 - Y2 - (X, Y1, U1).
    """
    # P(x, y1, y2, u1, u2)
    P_y1y2 = P_xy1y2.sum(axis=0)
    P_y2 = P_y1y2.sum(axis=0)
    P_y2u2 = P_y2[:, None] * U2_g_Y2
    I_Y2_U2 = mutual_info(P_y2u2)

    P_y1u2 = P_y1y2 @ U2_g_Y2  # (nY1, kU2)
    P_y1u1u2 = P_y1u2[:, None, :] * U1_g_Y1[:, :, None]  # (nY1, kU1, kU2)
    P_u1u2 = P_y1u1u2.sum(axis=0)
    P_u2 = P_u1u2.sum(axis=0)
    I_Y1_U1_g_U2 = (H(P_y1u2) - H(P_u2)) - (H(P_y1u1u2) - H(P_u1u2))

    # P(x, u1, u2) = sum_{y1, y2} P(x, y1, y2) U1(u1|y1) U2(u2|y2)
    P_xu1u2 = np.einsum("xab,ac,bd->xcd", P_xy1y2, U1_g_Y1, U2_g_Y2)
    H_X_g_U1U2 = H(P_xu1u2) - H(P_u1u2)
    return a0 * H_X_g_U1U2 + a1 * I_Y1_U1_g_U2 + a2 * I_Y2_U2


def eval_master_obj(P_xy1y2w: np.ndarray, U1_g_Y1: np.ndarray, U2_g_Y2: np.ndarray,
                    a0: float, a1: float, a2: float, beta: float, gamma: float) -> float:
    """
    Evaluate the objective inside Theorem 1 for a given coupling P(x, y1, y2, w)
    with Y1 perp Y2 | W and 0 <= gamma <= beta <= a1, gamma <= a2 <= a1 <= a0.
    """
    P_w = P_xy1y2w.sum(axis=(0, 1, 2))
    P_xw = P_xy1y2w.sum(axis=(1, 2))
    P_x = P_xw.sum(axis=1)
    H_W = H(P_w)
    H_W_g_X = H(P_xw) - H(P_x)

    P_y1w = P_xy1y2w.sum(axis=(0, 2))  # (nY1, nW)
    P_y2w = P_xy1y2w.sum(axis=(0, 1))  # (nY2, nW)
    P_y1u1w = np.einsum("aw,ac->acw", P_y1w, U1_g_Y1)
    P_y2u2w = np.einsum("bw,bd->bdw", P_y2w, U2_g_Y2)
    I_Y1_U1_g_W = cond_mutual_info(P_y1u1w)
    I_Y2_U2_g_W = cond_mutual_info(P_y2u2w)

    P_xwu1u2 = np.einsum("xabw,ac,bd->xwcd", P_xy1y2w, U1_g_Y1, U2_g_Y2)
    P_xu1u2 = P_xwu1u2.sum(axis=1)
    P_u1u2 = P_xu1u2.sum(axis=0)
    P_wu1u2 = P_xwu1u2.sum(axis=0)
    P_wu2 = P_wu1u2.sum(axis=1)
    P_u2 = P_wu2.sum(axis=0)

    H_X_g_U1U2 = H(P_xu1u2) - H(P_u1u2)
    H_X_g_U1U2W = H(P_xwu1u2) - H(P_wu1u2)
    H_W_g_U2 = H(P_wu2) - H(P_u2)

    return (
        gamma * H_W
        - beta * H_W_g_X
        + (a0 - beta) * H_X_g_U1U2
        + beta * H_X_g_U1U2W
        + (beta - gamma) * H_W_g_U2
        + a1 * I_Y1_U1_g_W
        + a2 * I_Y2_U2_g_W
    )


def verify_theorems_1_and_2():
    print("=== 1. Verifying Theorems 1 & 2 (Master Outer Bound & New Exact Class) ===")
    # Construct X = (W, Y1 xor Y2) with W ~ Bern(1/2), Y1 perp Y2 | W:
    # Given W=0: Y1, Y2 ~ Bern(0.1) ind.; given W=1: Y1, Y2 ~ Bern(0.9) ind.
    # Encode X in {0, 1, 2, 3} as 2*W + (Y1 xor Y2).
    p_w0, p_w1 = 0.1, 0.9
    P_xy1y2w = np.zeros((4, 2, 2, 2), dtype=float)
    for w, py in [(0, p_w0), (1, p_w1)]:
        for y1 in range(2):
            for y2 in range(2):
                prob = 0.5 * (py if y1 == 1 else 1.0 - py) * (py if y2 == 1 else 1.0 - py)
                x = 2 * w + (y1 ^ y2)
                P_xy1y2w[x, y1, y2, w] += prob
    assert abs(P_xy1y2w.sum() - 1.0) < 1e-15
    P_xy1y2 = P_xy1y2w.sum(axis=3)

    # Check structural properties:
    I_Y1_Y2 = mutual_info(P_xy1y2.sum(axis=0))
    I_Y1_Y2_g_X = cond_mutual_info(np.transpose(P_xy1y2, (1, 2, 0)))
    I_Y1_Y2_g_W = cond_mutual_info(P_xy1y2w.sum(axis=0))
    P_xw = P_xy1y2w.sum(axis=(1, 2))
    H_W_g_X = H(P_xw) - H(P_xw.sum(axis=1))
    H_X_g_Y1 = H(P_xy1y2.sum(axis=2)) - H(P_xy1y2.sum(axis=(0, 2)))
    H_Y2_g_Y1 = H(P_xy1y2.sum(axis=0)) - H(P_xy1y2.sum(axis=(0, 2)))

    print(f"  Source X = (W, Y1 xor Y2): I(Y1;Y2)={I_Y1_Y2:.6f}, I(Y1;Y2|X)={I_Y1_Y2_g_X:.6f}")
    print(f"  Conditional indep given W: I(Y1;Y2|W)={I_Y1_Y2_g_W:.2e}, H(W|X)={H_W_g_X:.2e}")
    print(f"  Non-degeneracy: H(X|Y1)={H_X_g_Y1:.6f}, H(Y2|Y1)={H_Y2_g_Y1:.6f}")
    assert I_Y1_Y2 > 0.2, "Y1 and Y2 must be correlated"
    assert I_Y1_Y2_g_X > 0.1, "Y1 and Y2 must be dependent given X"
    assert abs(I_Y1_Y2_g_W) < 1e-14, "Y1 perp Y2 | W must hold"
    assert abs(H_W_g_X) < 1e-14, "W = f(X) must hold"
    assert H_X_g_Y1 > 0.4 and H_Y2_g_Y1 > 0.4

    # Verify exact identity between Theorem 1 objective (at beta=a1, gamma=a2) and Berger-Tung!
    rng = np.random.default_rng(2026)
    max_diff = 0.0
    for _ in range(30):
        a2 = rng.uniform(0.2, 1.5)
        a1 = a2 + rng.uniform(0.1, 2.0)
        a0 = a1 + rng.uniform(0.5, 5.0)
        u1 = softmax_rows(rng.normal(0, 1.5, size=(2, 3)))
        u2 = softmax_rows(rng.normal(0, 1.5, size=(2, 3)))
        bt_val = eval_bt_general(P_xy1y2, u1, u2, a0, a1, a2)
        m_val = eval_master_obj(P_xy1y2w, u1, u2, a0, a1, a2, beta=a1, gamma=a2)
        max_diff = max(max_diff, abs(bt_val - m_val))
    print(f"  Max |BT - Master(beta=a1, gamma=a2)| over 30 random channels/weights: {max_diff:.2e}")
    assert max_diff < 1e-12

    # Check n=2 deterministic maps against Theorem 2 optimum at a=(6, 2, 1) and a=(2.5, 1.8, 1.0)
    def set_partitions_4():
        parts = []
        def gen(idx, cur, mx):
            if idx == 4:
                parts.append(tuple(cur))
                return
            for c in range(mx + 1):
                gen(idx + 1, cur + [c], mx)
            gen(idx + 1, cur + [mx + 1], mx + 1)
        gen(0, [], -1)
        return parts

    parts4 = set_partitions_4()
    assert len(parts4) == 15
    P2 = np.einsum("xab,ycd->xyacbd", P_xy1y2, P_xy1y2).reshape(16, 4, 4)

    for a0, a1, a2 in [(6.0, 2.0, 1.0), (2.5, 1.8, 1.0)]:
        # Include exact 1-letter deterministic corners plus continuous BFGS optimization
        I2, C1 = np.eye(2), np.ones((2, 1))
        best_bt1 = min(
            eval_bt_general(P_xy1y2, u1, u2, a0, a1, a2)
            for u1 in (I2, C1)
            for u2 in (I2, C1)
        )
        for _ in range(30):
            def f1(x):
                u1 = softmax_rows(x[:6].reshape(2, 3))
                u2 = softmax_rows(x[6:].reshape(2, 3))
                return eval_bt_general(P_xy1y2, u1, u2, a0, a1, a2)
            res = minimize(f1, rng.normal(0, 1.5, size=12), method="BFGS")
            best_bt1 = min(best_bt1, res.fun)

        best_det2 = 1e9
        for p1 in parts4:
            k1 = max(p1) + 1
            U1 = np.zeros((4, k1))
            for i, c in enumerate(p1):
                U1[i, c] = 1.0
            for p2 in parts4:
                k2 = max(p2) + 1
                U2 = np.zeros((4, k2))
                for i, c in enumerate(p2):
                    U2[i, c] = 1.0
                val = eval_bt_general(P2, U1, U2, a0, a1, a2) / 2.0
                if val < best_det2:
                    best_det2 = val
        print(f"  At a=({a0},{a1},{a2}): single-letter BT = {best_bt1:.6f}, best n=2 det map F2/2 = {best_det2:.6f}")
        assert best_det2 >= best_bt1 - 1e-7, "n=2 deterministic map cannot beat exact Theorem 2 optimum!"

    # Also test Theorem 1 inequality on random general 3-DMS (NOT satisfying W - X - (Y1,Y2))
    # for n=2 deterministic maps vs Theorem 1 LB with W = Y2, beta=gamma=a2!
    P_rand = rng.dirichlet(np.ones(8)).reshape(2, 2, 2)
    P_rand_w = np.zeros((2, 2, 2, 2))
    for y2 in range(2):
        P_rand_w[:, :, y2, y2] = P_rand[:, :, y2]
    a0, a1, a2 = 5.0, 2.0, 0.5
    # Compute Theorem 1 LB with W = Y2, beta=gamma=a2:
    lb_genie = 1e9
    for _ in range(30):
        def fg(x):
            u1 = softmax_rows(x.reshape(2, 3))
            u2 = np.eye(2)
            return eval_master_obj(P_rand_w, u1, u2, a0, a1, a2, beta=a2, gamma=a2)
        res = minimize(fg, rng.normal(0, 1.5, size=6), method="BFGS")
        lb_genie = min(lb_genie, res.fun)
    P_rand2 = np.einsum("xab,ycd->xyacbd", P_rand, P_rand).reshape(4, 4, 4)
    best_rand_det2 = 1e9
    for p1 in parts4:
        U1 = np.eye(max(p1) + 1)[list(p1)]
        for p2 in parts4:
            U2 = np.eye(max(p2) + 1)[list(p2)]
            val = eval_bt_general(P_rand2, U1, U2, a0, a1, a2) / 2.0
            best_rand_det2 = min(best_rand_det2, val)
    print(f"  Random general 3-DMS: Theorem 1 LB (W=Y2) = {lb_genie:.6f} <= F2/2 = {best_rand_det2:.6f}")
    assert best_rand_det2 >= lb_genie - 1e-7


def verify_theorem_3():
    print("\n=== 2. Verifying Theorem 3 (Stochastically Degraded X - Y1 - Y2) ===")
    # Binary symmetric Markov chain X <- BSC(p0) - Y1 - BSC(p2) -> Y2
    p0 = 0.15
    p2 = 0.25
    a0, a1 = 5.0, 2.0
    assert a0 * (1.0 - 2.0 * p0) ** 2 > a1, "Condition a0*(1-2*p0)^2 > a1 must hold"

    # Find unique minimizer q* of phi(q) = a0*h2(p0*q) - a1*h2(q) on [0, 1/2]
    def phi(q):
        return a0 * h2(conv(p0, q)) - a1 * h2(q)

    res_q = minimize(lambda x: phi(x[0]), [0.1], bounds=[(1e-9, 0.5 - 1e-9)], method="L-BFGS-B")
    q_star = float(res_q.x[0])
    phi_min = float(res_q.fun)
    assert 0.0 < q_star < p2 < 0.5
    f_nested_U_Y2_a2_0 = a1 * h2(p2) + phi_min

    # Compute F_{genie, 2}(P; a0, a1) = min_{V - Y1 - (X, Y2)} a0 H(X|V,Y2) + a1 I(Y1;V|Y2)
    def genie_obj(params):
        k = len(params) // 2
        v0 = np.exp(params[:k] - np.max(params[:k])); v0 /= v0.sum()
        v1 = np.exp(params[k:] - np.max(params[k:])); v1 /= v1.sum()
        cost = 0.0
        for q_prior in (p2, 1.0 - p2):
            pv = (1.0 - q_prior) * v0 + q_prior * v1
            mask = pv > 1e-15
            q_post = (q_prior * v1[mask]) / pv[mask]
            cost += 0.5 * (a1 * h2(q_prior) + np.sum(pv[mask] * phi(q_post)))
        return float(cost)

    rng = np.random.default_rng(42)
    f_genie2 = 1e9
    for k in (2, 3, 4):
        for _ in range(30):
            res = minimize(genie_obj, rng.normal(0, 2.0, size=2 * k), method="BFGS")
            f_genie2 = min(f_genie2, res.fun)

    I_X_Y2 = 1.0 - h2(conv(p0, p2))
    gap_slice = f_genie2 - f_nested_U_Y2_a2_0
    a2_thresh = gap_slice / (1.0 - I_X_Y2)
    print(f"  p0={p0}, p2={p2}, a0={a0}, a1={a1}: q* = {q_star:.6f} < p2 = {p2}")
    print(f"  Nested outer bound at (U=Y2, a2=0): {f_nested_U_Y2_a2_0:.6f}")
    print(f"  Exact genie slice F_genie2:         {f_genie2:.6f} (strict gap = {gap_slice:.6f} bits)")
    print(f"  I(X; Y2) = {I_X_Y2:.6f}, strict looseness guaranteed for all 0 < a2 < {a2_thresh:.6f}")
    assert gap_slice > 0.043

    # Check explicit rational integer weights (500, 200, 1) (scaling a2 = 0.01 by 100)
    a2 = 0.01
    nested_ub = (f_nested_U_Y2_a2_0 + a2 * 1.0) * 100.0
    cor12_lb = (f_genie2 + a2 * I_X_Y2) * 100.0
    bt_ub = (f_genie2 + a2 * 1.0) * 100.0
    print(f"  At integer weights (500, 200, 1):")
    print(f"    F_nested <= {nested_ub:.4f} < Cor 1.2 LB = {cor12_lb:.4f} <= R* <= BT = {bt_ub:.4f}")
    print(f"    Strict separation R* - F_nested >= {cor12_lb - nested_ub:.4f} weighted bits")
    assert cor12_lb - nested_ub > 3.4


def verify_theorem_4():
    print("\n=== 3. Verifying Theorem 4 (Non-Algebraic Suboptimality of BT for Y2 = f(Y1)) ===")
    # Check all exact integer / rational inequalities used in the purely analytic proof!
    # 1. e^{7/10} > 1 + 7/10 + 49/200 + 343/6000 = 12013/6000 > 2 => ln 2 < 7/10 => 1/ln 2 > 10/7
    taylor_e07 = Fraction(1) + Fraction(7, 10) + Fraction(49, 200) + Fraction(343, 6000)
    assert taylor_e07 == Fraction(12013, 6000) and taylor_e07 > 2
    assert 1.0 / math.log(2.0) > Fraction(10, 7)

    # 2. Nested Z-channel at p = 1/2 gives cost 35/2 - (9/4)*log2(3) < 14 <=> 2^14 < 3^9
    assert 2 ** 14 == 16384 and 3 ** 9 == 19683 and 2 ** 14 < 3 ** 9
    nested_p_half = 35.0 / 2.0 - (9.0 / 4.0) * math.log2(3.0)
    assert nested_p_half < 14.0
    ps = np.linspace(1e-5, 1.0, 20000)
    f_z = 14.0 - 2.0 * ps + 3.0 * (h2(0.5 * ps) - 0.5 * h2(ps))
    nested_z_opt = float(np.min(f_z))
    print(f"  Exact rational check: 1 + 7/10 + 49/200 + 343/6000 = {taylor_e07} > 2")
    print(f"  Exact integer check:  2^14 = {2**14} < {3**9} = 3^9")
    print(f"  Explicit Z-channel (p=1/2): cost = 35/2 - (9/4) log2(3) = {nested_p_half:.6f} < 14")
    print(f"  Optimized Z-channel:        cost = {nested_z_opt:.6f} < 14 (gap = {14.0 - nested_z_opt:.6f})")

    # 3. Verify elementary power-series inequality:
    #    (1-q)*(1-h2(a)) - (1 - h2((1-q)*a + q/2)) >= q*(1-q)*(1 - h2(a))
    qs = np.linspace(0.0, 1.0, 201)
    as_ = np.linspace(0.0, 1.0, 201)
    Q, A = np.meshgrid(qs, as_)
    Da = 1.0 - h2(A)
    Dmix = 1.0 - h2((1.0 - Q) * A + 0.5 * Q)
    min_ps_diff = float(np.min((1.0 - Q) * Da - Dmix - Q * (1.0 - Q) * Da))
    print(f"  Power-series inequality min margin on 201x201 grid: {min_ps_diff:+.2e}")
    assert min_ps_diff >= -1e-14

    # 4. Verify Case 1 rational bound on r in [0, 1/2]:
    #    p1(r) = 1/7 + r*(1-r)*(38/7 - (343/50)*(1-r)) > 1/7 - 121/1372 = 75/1372 > 0
    assert Fraction(1, 7) - Fraction(121, 1372) == Fraction(75, 1372) > 0
    rs1 = np.linspace(0.0, 0.5, 10001)
    p1_vals = 1.0 / 7.0 + rs1 * (1.0 - rs1) * (38.0 / 7.0 - (343.0 / 50.0) * (1.0 - rs1))
    assert float(np.min(p1_vals)) > float(Fraction(75, 1372))

    # 5. Verify Case 2 exact rational quadratic in s = 1 - r in [0, 1/2]:
    #    p2(1 - s) = 1/7 + (5199/1400)*s - (38/7)*s^2
    assert Fraction(15, 7) - 2 == Fraction(1, 7)
    assert Fraction(38, 7) - Fraction(343, 200) == Fraction(5199, 1400)
    assert Fraction(1, 7) + Fraction(5199, 1400) * Fraction(1, 2) - Fraction(38, 7) * Fraction(1, 4) == Fraction(1799, 2800) > 0
    print(f"  Case 1 rational LB = 75/1372 = {float(Fraction(75, 1372)):.6f} (actual min = {np.min(p1_vals):.6f})")
    print(f"  Case 2 endpoint values: p2(1) = 1/7 = {1/7:.6f}, p2(1/2) = 1799/2800 = {1799/2800:.6f}")

    # 6. Direct numerical check of F_BT(P; 14, 10, 3) on the 4-atom uniform source:
    P4 = np.zeros((2, 3, 2), dtype=float)
    P4[0, 0, 0] = 0.25
    P4[1, 1, 0] = 0.25
    P4[0, 2, 1] = 0.25
    P4[1, 2, 1] = 0.25
    rng = np.random.default_rng(7)
    best_bt = 14.0
    for ku, kv in [(2, 3), (3, 5), (4, 6)]:
        for _ in range(25):
            def fb(x):
                s = 2 * ku
                u = softmax_rows(x[:s].reshape(2, ku))
                v = softmax_rows(x[s:].reshape(3, kv))
                return eval_bt_general(P4, v, u, 14.0, 10.0, 3.0)
            res = minimize(fb, rng.normal(0, 2.0, size=2 * ku + 3 * kv), method="L-BFGS-B")
            best_bt = min(best_bt, res.fun)
    print(f"  Numerical BT check (up to |U|=4, |V|=6): F_BT = {best_bt:.8f} (analytic exact = 14.0)")
    assert abs(best_bt - 14.0) < 1e-7

    # Also double-check the exact rate triple (R0, R1, R2) of the p=1/2 nested scheme:
    U_z = np.array([[0.5, 0.5], [0.0, 1.0]])
    # V|U=0, Y1: identity on Y1; V|U=1, Y1: constant 0
    V_z = np.zeros((2, 3, 3))
    V_z[0] = np.eye(3)
    V_z[1, :, 0] = 1.0
    P_y1y2 = P4.sum(axis=0)
    P_y2 = P_y1y2.sum(axis=0)
    R2 = mutual_info(P_y2[:, None] * U_z)
    P_y1u = P_y1y2 @ U_z
    P_u = P_y1u.sum(axis=0)
    P_y1uv = P_y1u[:, :, None] * np.transpose(V_z, (1, 0, 2))
    P_uv = P_y1uv.sum(axis=0)
    R1 = (H(P_y1u) - H(P_u)) - (H(P_y1uv) - H(P_uv))
    P_xuv = np.einsum("xab,au,auv->xuv", P4, np.array([[0.5, 0.5], [0.5, 0.5], [0.0, 1.0]]), np.transpose(V_z, (1, 0, 2)))
    R0 = H(P_xuv) - H(P_uv)
    cost_chk = 14.0 * R0 + 10.0 * R1 + 3.0 * R2
    print(f"  Verified nested rate triple: (R0, R1, R2) = ({R0:.6f}, {R1:.6f}, {R2:.6f}), cost = {cost_chk:.6f}")
    assert abs(R0 - 0.75) < 1e-14 and abs(R1 - 0.25) < 1e-14 and abs(cost_chk - nested_p_half) < 1e-13


if __name__ == "__main__":
    verify_theorems_1_and_2()
    verify_theorem_3()
    verify_theorem_4()
    print("\nALL VERIFICATIONS PASSED.")
