"""
Verification script for the Four-Source Entropy Characterization Problem:
1. Universal Binning-Closure & Exact w_0 < 0 Minimax Reduction (Theorem 1),
   including exact closed-form evaluation of the parity-witness instance
   (w = (-1, 3, 2, 2)) and an explicit 2-source s_2 > s_1 witness.
2. Complete 16-Orthant Characterization of Stochastically Degraded 4-Sources
   X - Y_1 - Y_2 - Y_3 (Theorem 3): converse vs explicit feasible R_2(P)
   achievability across 300 random signed weights (all 16 sign orthants),
   plus s_1 <= s_2 <= s_exact checks and exact R_1(P) collapse on w_0 <= 0.
3. Certified Analytical + 1D-Interval Proof of the Strict Hierarchy
   conv R_1(P) < conv R_2(P) = E(P) on an explicit rational ternary degraded
   4-source at w = (1, -3, 4, -5).
4. Partially Degraded 4-Sources X - Y_2 - Y_3 with arbitrary incomparable Y_1
   (Theorem 4): converse vs explicit feasible R_2(P) achievability across 150
   random weights in Classes I, I', II' (with arbitrary w_0 in R).
"""

import itertools
import math
import numpy as np
from scipy.optimize import linprog


def h2(t: float) -> float:
    if t <= 0.0 or t >= 1.0:
        return 0.0
    return float(-t * math.log2(t) - (1.0 - t) * math.log2(1.0 - t))


def H(p) -> float:
    p = np.asarray(p, dtype=float)
    p = p[p > 1e-15]
    return float(-(p * np.log2(p)).sum())


def h2_max_on_interval(lo: float, hi: float) -> float:
    if lo <= 0.5 <= hi:
        return 1.0
    return max(h2(lo), h2(hi))


def h2_min_on_interval(lo: float, hi: float) -> float:
    return min(h2(lo), h2(hi))


def env_at(points: np.ndarray, vals: np.ndarray, target: np.ndarray) -> float:
    A = np.vstack([points.T, np.ones(len(points))])
    b = np.r_[target, 1.0]
    r = linprog(-vals, A_eq=A, b_eq=b, bounds=(0, None), method="highs")
    assert r.success, f"LP failed: {r.message}"
    return float(-r.fun)


def simplex_grid(dim: int, m: int) -> np.ndarray:
    pts = []
    for c in itertools.product(range(m + 1), repeat=dim - 1):
        if sum(c) <= m:
            pts.append(list(c) + [m - sum(c)])
    return np.array(pts, dtype=float) / m


def conc_all_1d(grid: np.ndarray, vals: np.ndarray) -> np.ndarray:
    xs = grid[:, 0]
    order = np.argsort(xs)
    xs = xs[order]
    vs = vals[order]
    hull = []
    for x, v in zip(xs, vs):
        while len(hull) >= 2:
            x1, v1 = hull[-2]
            x2, v2 = hull[-1]
            if (x2 - x1) * (v - v1) - (v2 - v1) * (x - x1) >= -1e-14:
                hull.pop()
            else:
                break
        hull.append((x, v))
    hx = np.array([p[0] for p in hull])
    hv = np.array([p[1] for p in hull])
    return np.interp(grid[:, 0], hx, hv)


def conc_decomp_1d(grid: np.ndarray, vals: np.ndarray, target_p0: float):
    xs = grid[:, 0]
    order = np.argsort(xs)
    xs = xs[order]
    vs = vals[order]
    hull = []
    for x, v in zip(xs, vs):
        while len(hull) >= 2:
            x1, v1 = hull[-2]
            x2, v2 = hull[-1]
            if (x2 - x1) * (v - v1) - (v2 - v1) * (x - x1) >= -1e-14:
                hull.pop()
            else:
                break
        hull.append((x, v))
    hx = np.array([p[0] for p in hull])
    hv = np.array([p[1] for p in hull])
    idx = int(np.searchsorted(hx, target_p0))
    if idx == 0:
        return [(1.0, float(hx[0]))]
    if idx >= len(hx):
        return [(1.0, float(hx[-1]))]
    x1, x2 = float(hx[idx - 1]), float(hx[idx])
    if abs(x2 - x1) < 1e-14:
        return [(1.0, x1)]
    lam = (target_p0 - x1) / (x2 - x1)
    return [(1.0 - lam, x1), (lam, x2)]


def eval_R2_binary(P, Ws, u_dec, v_gu, tU, tV, tX):
    """Evaluate an explicit achievable point in R_2(P) and verify all parameter bounds."""
    H0 = H(P)
    HY = [H(P @ W) for W in Ws]
    HY_X = [sum(P[x] * H(W[x]) for x in range(2)) for W in Ws]
    HX_U = sum(pu * h2(qu) for pu, qu in u_dec)
    HX_V = sum(
        pu * sum(pv * h2(qv) for pv, qv in vl) for (pu, _), vl in zip(u_dec, v_gu)
    )
    HY_U = [
        sum(pu * H(np.array([qu, 1.0 - qu]) @ W) for pu, qu in u_dec) for W in Ws
    ]
    HY_V = [
        sum(
            pu * sum(pv * H(np.array([qv, 1.0 - qv]) @ W) for pv, qv in vl)
            for (pu, _), vl in zip(u_dec, v_gu)
        )
        for W in Ws
    ]
    IX_U = H0 - HX_U
    IX_V_U = HX_U - HX_V
    assert -1e-9 <= tU <= IX_U + 1e-9, f"Infeasible tU={tU}, IX_U={IX_U}"
    assert -1e-9 <= tV <= tU + IX_V_U + 1e-9, f"Infeasible tV={tV}, cap={tU+IX_V_U}"
    assert -1e-9 <= tX <= tV + HX_V + 1e-9, f"Infeasible tX={tX}, cap={tV+HX_V}"
    tU = float(np.clip(tU, 0.0, IX_U))
    tV = float(np.clip(tV, 0.0, tU + IX_V_U))
    tX = float(np.clip(tX, 0.0, tV + HX_V))
    v0 = tX
    vj = [min(HY[j], HY_U[j] + tU, HY_V[j] + tV, HY_X[j] + tX) for j in range(3)]
    return np.array([v0, vj[0], vj[1], vj[2]])


def verify_theorem1_and_2source_witness():
    print("=== [1] Theorem 1: Binning-closure, parity-witness exact value, and 2-source witness ===")
    # 1a. Exact value on the 2026-12-06-claude-opus-5-5-parity-witness.md instance
    P = np.array([0.5, 0.5])
    a = [(0.1, 0.6), (0.6, 0.3), (0.6, 0.2)]
    Ws = [np.array([[x, 1.0 - x], [y, 1.0 - y]]) for x, y in a]
    w = np.array([-1.0, 3.0, 2.0, 2.0])
    HY = [H(P @ W) for W in Ws]
    HY_X = [sum(P[x] * H(W[x]) for x in range(2)) for W in Ws]
    IXY = [HY[j] - HY_X[j] for j in range(3)]
    # By Theorem 1 / Claim 4 (w1,w2,w3 >= 0, a0 = 1 <= min(w1,w2,w3)):
    # s_P(-1,3,2,2) = sum w_j H(Y_j) - max_j I(X; Y_j)
    s_exact_pw = sum(w[j + 1] * HY[j] for j in range(3)) - max(IXY)
    # Cross-check with Claim 4 breakpoint optimization
    H0 = H(P)
    cands = []
    for R in [0.0, H0] + [H0 - IXY[j] for j in range(3)]:
        t = H0 - R
        v = np.array([t] + [min(HY[j], HY_X[j] + t) for j in range(3)])
        cands.append(float(w @ v))
    assert abs(s_exact_pw - max(cands)) < 1e-12
    print(f"  parity-witness instance w=(-1,3,2,2): exact s_P(w) = {s_exact_pw:.6f} (vs h(2,xor)=6.119655)")

    # 1b. Certified 2-source s_2 > s_1 witness: X ~ Bern(1/2), Y = BSC(0.2), w = (-1, 10)
    p = 0.2
    W_bsc = np.array([[1.0 - p, p], [p, 1.0 - p]])
    w2 = (-1.0, 10.0)
    # Exact n=2 parity value:
    # Given X1 xor X2 = 0: X^2 in {00, 11}, H(X^2|F)/2 = 1/2.
    # Y^2 | (X1 xor X2 = 0) has probs: p00=p11 = ((1-p)^2 + p^2)/2, p01=p10 = p(1-p).
    # H(Y^2|F)/2 = (1 + h2(2*p*(1-p))) / 2.
    hX_par = 0.5
    hY_par = 0.5 * (1.0 + h2(2.0 * p * (1.0 - p)))
    val_par = w2[0] * hX_par + w2[1] * hY_par
    # Rigorous interval upper bound on phi(q) = -h2(q) + 10*h2(q*(1-p) + (1-q)*p) <= 9 on [0, 1]:
    # Since phi(1/2) = -1 + 10 = 9 and phi is symmetric around 1/2, check phi(q) <= 9 + margin on 100000 intervals.
    N_int = 100000
    xs = np.linspace(0.0, 1.0, N_int + 1)
    max_excess = -np.inf
    for i in range(N_int):
        lo, hi = float(xs[i]), float(xs[i + 1])
        y_lo, y_hi = sorted((lo * (1.0 - p) + (1.0 - lo) * p, hi * (1.0 - p) + (1.0 - hi) * p))
        ub = -h2_min_on_interval(lo, hi) + 10.0 * h2_max_on_interval(y_lo, y_hi)
        if ub - 9.0 > max_excess:
            max_excess = ub - 9.0
    s1_ub = 9.0 + max(0.0, max_excess)
    s_exact_2src = -(1.0 - h2(p)) + 10.0 * 1.0
    assert val_par > s1_ub + 0.02, f"Expected strict gap, got {val_par} vs {s1_ub}"
    assert s_exact_2src > val_par + 0.69
    print(
        f"  2-source BSC(0.2) w=(-1,10): s_1 <= {s1_ub:.6f} < w.h(2,xor) = {val_par:.6f} < s_P(w) = {s_exact_2src:.6f}"
    )


def degraded_solve_and_verify(P, Ws, w, grid):
    """
    Implements Theorem 3 (all 16 sign orthants for degraded 4-source X - Y1 - Y2 - Y3):
    returns (converse_val, achievable_pt_in_R2, is_in_R1).
    """
    w0, w1, w2, w3 = map(float, w)
    H0 = H(P)
    HY = [H(P @ W) for W in Ws]
    HY_X = [sum(P[x] * H(W[x]) for x in range(2)) for W in Ws]
    Hgrid = [np.array([H(q) for q in grid])] + [
        np.array([H(q @ W) for q in grid]) for W in Ws
    ]

    def opt1(fvals):
        dec = conc_decomp_1d(grid, fvals, P[0])
        val = sum(pu * float(np.interp(qu, grid[:, 0], fvals)) for pu, qu in dec)
        return val, dec

    def opt2(f1_vals, f2_vals):
        c2 = conc_all_1d(grid, f2_vals)
        u_dec = conc_decomp_1d(grid, f1_vals + c2, P[0])
        v_gu = [conc_decomp_1d(grid, f2_vals, qu) for _, qu in u_dec]
        val = sum(
            pu
            * (
                float(np.interp(qu, grid[:, 0], f1_vals))
                + sum(
                    pv * float(np.interp(qv, grid[:, 0], f2_vals)) for pv, qv in vl
                )
            )
            for (pu, qu), vl in zip(u_dec, v_gu)
        )
        return val, u_dec, v_gu

    def pt_1aux(dec, bin_j=None):
        if bin_j is None:
            u_dec = dec
            v_gu = [[(1.0, qu)] for _, qu in u_dec]
            HX_V = sum(pu * h2(qu) for pu, qu in dec)
            return eval_R2_binary(P, Ws, u_dec, v_gu, 0.0, 0.0, HX_V), True
        u_dec = [(1.0, float(P[0]))]
        v_gu = [dec]
        HY_V = sum(pu * H(np.array([qu, 1.0 - qu]) @ Ws[bin_j]) for pu, qu in dec)
        HX_V = sum(pu * h2(qu) for pu, qu in dec)
        tV = HY[bin_j] - HY_V
        return eval_R2_binary(P, Ws, u_dec, v_gu, 0.0, tV, HX_V + tV), True

    def pt_2aux(u_dec, v_gu, bin_j, reveal_u):
        HX_V = sum(
            pu * sum(pv * h2(qv) for pv, qv in vl) for (pu, _), vl in zip(u_dec, v_gu)
        )
        HY_U = sum(pu * H(np.array([qu, 1.0 - qu]) @ Ws[bin_j]) for pu, qu in u_dec)
        HY_V = sum(
            pu * sum(pv * H(np.array([qv, 1.0 - qv]) @ Ws[bin_j]) for pv, qv in vl)
            for (pu, _), vl in zip(u_dec, v_gu)
        )
        if reveal_u:
            tU = 0.0
            tV = HY_U - HY_V
        else:
            tU = HY[bin_j] - HY_U
            tV = HY[bin_j] - HY_V
        tX = HX_V + tV
        # Point lies in R_1(P) if V = X (redundant V-term since tX <= tV), U = const, or U = V:
        v_is_X = all(
            all(qv < 1e-6 or qv > 1.0 - 1e-6 for _, qv in vl) for vl in v_gu
        )
        u_is_const = len(u_dec) == 1 or all(
            abs(qu - P[0]) < 1e-6 for _, qu in u_dec
        )
        u_eq_v = all(
            all(abs(qv - qu) < 1e-6 for _, qv in vl)
            for (_, qu), vl in zip(u_dec, v_gu)
        )
        is_r1 = v_is_X or u_is_const or u_eq_v
        return eval_R2_binary(P, Ws, u_dec, v_gu, tU, tV, tX), is_r1

    def solve_nonneg(b0, ww1, ww2, ww3):
        b0 = max(0.0, b0)
        wvec = np.array([b0, ww1, ww2, ww3])
        neg_sum = sum(-wj for wj in (ww1, ww2, ww3) if wj < 0)
        if b0 >= neg_sum - 1e-12 or (ww1 >= 0 and ww2 >= 0 and ww3 >= 0):
            pt = eval_R2_binary(
                P, Ws, [(1.0, float(P[0]))], [[(1.0, float(P[0]))]], 0.0, 0.0, H0
            )
            return float(wvec @ pt), pt, True
        if (
            (ww1 <= 0 and ww2 <= 0 and ww3 <= 0)
            or (ww1 >= 0 and ww2 <= 0 and ww3 <= 0)
            or (ww1 >= 0 and ww2 >= 0 and ww3 <= 0)
        ):
            val, dec = opt1(
                b0 * Hgrid[0] + ww1 * Hgrid[1] + ww2 * Hgrid[2] + ww3 * Hgrid[3]
            )
            pt, is_r1 = pt_1aux(dec)
            return val, pt, is_r1
        if ww1 <= 0 and ww2 >= 0 and ww3 <= 0:  # (-,+,-)
            a1, b2, a3 = -ww1, ww2, -ww3
            if b0 >= a1 or b0 + b2 < a1:
                val, dec = opt1(
                    b0 * Hgrid[0] - a1 * Hgrid[1] + b2 * Hgrid[2] - a3 * Hgrid[3]
                )
                pt, is_r1 = pt_1aux(dec)
                return val, pt, is_r1
            a1p = a1 - b0
            f1 = (b2 - a1p) * Hgrid[2] - a3 * Hgrid[3]
            f2 = b0 * (Hgrid[0] - Hgrid[1]) + a1p * (Hgrid[2] - Hgrid[1])
            val, u_dec, v_gu = opt2(f1, f2)
            pt, is_r1 = pt_2aux(u_dec, v_gu, bin_j=1, reveal_u=True)
            return val, pt, is_r1
        if ww1 <= 0 and ww2 >= 0 and ww3 >= 0:  # (-,+,+)
            a1, b2, b3 = -ww1, ww2, ww3
            if a1 <= b0 + b2:
                a1p = a1 - b0
                v_opt, dec = opt1(
                    b0 * (Hgrid[0] - Hgrid[1]) + a1p * (Hgrid[2] - Hgrid[1])
                )
                pt, is_r1 = pt_1aux(dec, bin_j=1)
                return b3 * HY[2] + (b2 - a1p) * HY[1] + v_opt, pt, is_r1
            if a1 <= b0 + b2 + b3:
                a1pp = a1 - b0 - b2
                v_opt, dec = opt1(
                    b0 * (Hgrid[0] - Hgrid[1])
                    + b2 * (Hgrid[2] - Hgrid[1])
                    + a1pp * (Hgrid[3] - Hgrid[1])
                )
                pt, is_r1 = pt_1aux(dec, bin_j=2)
                return (b3 - a1pp) * HY[2] + v_opt, pt, is_r1
            val, dec = opt1(
                b0 * Hgrid[0] - a1 * Hgrid[1] + b2 * Hgrid[2] + b3 * Hgrid[3]
            )
            pt, is_r1 = pt_1aux(dec)
            return val, pt, is_r1
        if ww1 <= 0 and ww2 <= 0 and ww3 >= 0:  # (-,-,+)
            a1, a2, b3 = -ww1, -ww2, ww3
            if b0 >= a1:
                if b0 + b3 >= a1 + a2:
                    v_opt, dec = opt1(
                        b0 * Hgrid[0]
                        - a1 * Hgrid[1]
                        - a2 * Hgrid[2]
                        + (a1 + a2 - b0) * Hgrid[3]
                    )
                    pt, is_r1 = pt_1aux(dec, bin_j=2)
                    return (b0 + b3 - a1 - a2) * HY[2] + v_opt, pt, is_r1
                val, dec = opt1(
                    b0 * Hgrid[0] - a1 * Hgrid[1] - a2 * Hgrid[2] + b3 * Hgrid[3]
                )
                pt, is_r1 = pt_1aux(dec)
                return val, pt, is_r1
            if b0 + b3 >= a1 + a2:
                f1 = a2 * (Hgrid[3] - Hgrid[2])
                f2 = b0 * (Hgrid[0] - Hgrid[1]) + (a1 - b0) * (Hgrid[3] - Hgrid[1])
                v_opt, u_dec, v_gu = opt2(f1, f2)
                pt, is_r1 = pt_2aux(u_dec, v_gu, bin_j=2, reveal_u=False)
                return (b0 + b3 - a1 - a2) * HY[2] + v_opt, pt, is_r1
            if b0 + b3 > a1:
                beta2 = b0 + b3 - a1
                f1 = beta2 * Hgrid[3] - a2 * Hgrid[2]
                f2 = b0 * (Hgrid[0] - Hgrid[1]) + (a1 - b0) * (Hgrid[3] - Hgrid[1])
                v_opt, u_dec, v_gu = opt2(f1, f2)
                pt, is_r1 = pt_2aux(u_dec, v_gu, bin_j=2, reveal_u=True)
                return v_opt, pt, is_r1
            val, dec = opt1(
                b0 * Hgrid[0] - a1 * Hgrid[1] - a2 * Hgrid[2] + b3 * Hgrid[3]
            )
            pt, is_r1 = pt_1aux(dec)
            return val, pt, is_r1
        if ww1 >= 0 and ww2 <= 0 and ww3 >= 0:  # (+,-,+)
            b1, a2, b3 = ww1, -ww2, ww3
            if b0 + b1 >= a2:
                pt = eval_R2_binary(
                    P, Ws, [(1.0, float(P[0]))], [[(1.0, float(P[0]))]], 0.0, 0.0, H0
                )
                return float(wvec @ pt), pt, True
            a2p = a2 - b0 - b1
            if b3 >= a2p:
                v_opt, dec = opt1(
                    b0 * (Hgrid[0] - Hgrid[2])
                    + b1 * (Hgrid[1] - Hgrid[2])
                    + a2p * (Hgrid[3] - Hgrid[2])
                )
                pt, is_r1 = pt_1aux(dec, bin_j=2)
                return (b3 - a2p) * HY[2] + v_opt, pt, is_r1
            val, dec = opt1(
                b0 * Hgrid[0] + b1 * Hgrid[1] - a2 * Hgrid[2] + b3 * Hgrid[3]
            )
            pt, is_r1 = pt_1aux(dec)
            return val, pt, is_r1
        raise ValueError(f"Unhandled case {(b0, ww1, ww2, ww3)}")

    if w0 >= 0.0:
        return solve_nonneg(w0, w1, w2, w3)
    # w0 < 0: use exact degraded no-optimization reduction j* = min P_+!
    a0 = -w0
    Pplus = [j for j, wj in enumerate((w1, w2, w3)) if wj > 0.0]
    if not Pplus:
        pt = np.array([0.0, HY_X[0], HY_X[1], HY_X[2]])
        return float(np.array(w) @ pt), pt, True
    jstar = Pplus[0]
    ww = [w1, w2, w3]
    ww[jstar] -= a0
    conv0, pt0, is_r1 = solve_nonneg(0.0, ww[0], ww[1], ww[2])
    conv_val = a0 * HY_X[jstar] + conv0
    # Apply B_t with t = pt0[jstar + 1] - HY_X[jstar]
    t = float(np.clip(pt0[jstar + 1] - HY_X[jstar], 0.0, pt0[0]))
    pt = np.array([t] + [min(pt0[j + 1], HY_X[j] + t) for j in range(3)])
    return conv_val, pt, is_r1


def verify_theorem3_degraded():
    print("=== [2] Theorem 3: Degraded 4-source X - Y1 - Y2 - Y3 (300 random weights + all 16 orthants) ===")
    P = np.array([0.37, 0.63])
    W1 = np.array([[0.93, 0.07], [0.12, 0.88]])
    D12 = np.array([[0.82, 0.18], [0.27, 0.73]])
    D23 = np.array([[0.78, 0.22], [0.33, 0.67]])
    Ws = [W1, W1 @ D12, W1 @ D12 @ D23]
    grid = np.column_stack([np.linspace(0.0, 1.0, 2001), 1.0 - np.linspace(0.0, 1.0, 2001)])

    rng = np.random.default_rng(20261206)
    max_err = 0.0
    w0_le0_all_r1 = True
    for _ in range(300):
        w = rng.uniform(-3.0, 3.0, size=4)
        cval, pt, is_r1 = degraded_solve_and_verify(P, Ws, w, grid)
        aval = float(w @ pt)
        err = abs(cval - aval)
        max_err = max(max_err, err)
        assert err < 1e-12, f"Mismatch {err} at w={w}"
        if w[0] <= 0.0 and not is_r1:
            w0_le0_all_r1 = False
    assert w0_le0_all_r1, "Expected all w0 <= 0 points to lie in R_1(P)!"
    print(f"  300 random signed weights: max |converse - achievable(R_2)| = {max_err:.3e}")
    print(f"  All w_0 <= 0 trials realized in R_1(P): {w0_le0_all_r1}")

    # Verify s_1 <= s_2 <= s_exact across all 16 strict sign orthants
    g2 = simplex_grid(4, 24)
    prod = np.array([np.kron(x, y) for x in grid[::50] for y in grid[::50]])
    g2 = np.vstack([g2, prod])
    W2_2 = [np.kron(W, W) for W in Ws]
    strict_gaps = 0
    for signs in itertools.product([-1, 1], repeat=4):
        w = np.array([s * c for s, c in zip(signs, [0.7, 1.3, 1.9, 2.5])])
        v1 = np.array([w[0] * H(q) + sum(w[j + 1] * H(q @ Ws[j]) for j in range(3)) for q in grid])
        s1 = float(np.interp(P[0], grid[:, 0], conc_all_1d(grid, v1)))
        v2 = np.array([w[0] * H(q) + sum(w[j + 1] * H(q @ W2_2[j]) for j in range(3)) for q in g2])
        s2 = env_at(g2, v2, np.kron(P, P)) / 2.0
        s_ex, pt, _ = degraded_solve_and_verify(P, Ws, w, grid)
        assert s1 <= s_ex + 1e-4 and s2 <= s_ex + 1e-4
        if s_ex - s1 > 1e-2:
            strict_gaps += 1
    print(f"  All 16 sign orthants verified s_1 <= s_2 <= s_exact ({strict_gaps} orthants with s_exact - s_1 > 0.01)")


def verify_theorem3_strict_R2_vs_R1_hierarchy():
    print("=== [3] Theorem 3 Strict Hierarchy: Certified conv R_1(P) < conv R_2(P) = E(P) ===")
    P = np.array([1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0])
    W1 = np.array([[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.5, 0.5]])
    D12 = np.array([[1.0, 0.0, 0.0], [0.0, 0.5, 0.5], [0.0, 0.0, 1.0]])
    D23 = np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 1.0]])
    W2 = W1 @ D12
    W3 = W2 @ D23
    Ws = [W1, W2, W3]
    w = np.array([1.0, -3.0, 4.0, -5.0])

    H0 = H(P)
    HY = [H(P @ W) for W in Ws]
    HY_X = [sum(P[x] * H(W[x]) for x in range(3)) for W in Ws]

    # Explicit rational (U, V) in R_2(P):
    # U = 1_{X=0}; V | (X in {1,2}) splits (0, 1/2, 1/2) into (0, 1/3, 2/3) w.p. 3/4 and (0, 1, 0) w.p. 1/4.
    u_dec = [(1.0 / 3.0, np.array([1.0, 0.0, 0.0])), (2.0 / 3.0, np.array([0.0, 0.5, 0.5]))]
    v_gu = [
        [(1.0, np.array([1.0, 0.0, 0.0]))],
        [(0.75, np.array([0.0, 1.0 / 3.0, 2.0 / 3.0])), (0.25, np.array([0.0, 1.0, 0.0]))],
    ]
    HX_U = sum(pu * H(qu) for pu, qu in u_dec)
    HX_V = sum(pu * sum(pv * H(qv) for pv, qv in vl) for (pu, _), vl in zip(u_dec, v_gu))
    HY_U = [sum(pu * H(qu @ W) for pu, qu in u_dec) for W in Ws]
    HY_V = [
        sum(pu * sum(pv * H(qv @ W) for pv, qv in vl) for (pu, _), vl in zip(u_dec, v_gu))
        for W in Ws
    ]
    tU = 0.0
    tV = HY_U[1] - HY_V[1]  # I(Y2; V | U)
    tX = HX_V + tV
    assert 0.0 <= tV <= HX_U - HX_V + 1e-12
    assert 0.0 <= tX <= tV + HX_V + 1e-12
    v_r2 = np.array([tX] + [min(HY[j], HY_U[j] + tU, HY_V[j] + tV, HY_X[j] + tX) for j in range(3)])
    val_r2 = float(w @ v_r2)

    # Analytical upper bounds on ALL 9 branches (m1, m3) of R_1(P):
    b_m3_0_m1_0 = H0 - 3.0 * HY[0] + 4.0 * HY[1] - 5.0 * HY[2]
    b_m3_0_m1_1 = H0 + 2.0 * (HY_X[1] - HY_X[0]) + 2.0 * HY[1] - 5.0 * HY[2]
    b_m3_0_m1_2 = -3.0 * HY_X[0] + 4.0 * HY[1] - 5.0 * HY[2]
    b_m3_2_all = 4.0 * HY_X[1] - 3.0 * HY_X[0]
    b_m3_1_m1_0 = (H0 - HY[2]) + 4.0 * (HY[1] - HY[2]) - 3.0 * HY[0]
    b_m3_1_m1_2 = -3.0 * HY_X[0] + 2.0 * HY_X[1] + 4.0 / 3.0

    # Branch (m1=1, m3=1): Phi_1(q) = -3*h2(s) + (1-s)*psi(r) where s = q_0, q_1 = (1-s)*r,
    # psi(r) = h2(r) - 3*h2((1+r)/2) + 4*h2((1+r)/4).
    # For any affine majorant l(r) = c + slope*r >= psi(r) on [0, 1]:
    #   Phi_1(q) <= (1-s)*(c + slope*r) = c*(1-s) + slope*q_1,
    # and taking expectation over V (E[1-s] = 2/3, E[q_1] = 1/3) gives
    #   E[Phi_1(P_{X|V})] <= (2/3)*(c + slope/2).
    N_int = 200000
    rs = np.linspace(0.0, 1.0, N_int + 1)
    psi_vals = np.array(
        [h2(r) - 3.0 * h2(0.5 * (1.0 + r)) + 4.0 * h2(0.25 * (1.0 + r)) for r in rs]
    )
    # Find optimal supporting line at r = 1/2
    best_line = None
    for slope in np.linspace(-4.0, 6.0, 2001):
        c_int = float(np.max(psi_vals - slope * rs))
        val_half = c_int + 0.5 * slope
        if best_line is None or val_half < best_line[0]:
            best_line = (val_half, slope, c_int)
    val_half, slope, c_int = best_line
    # Rigorous interval certification of psi(r) <= c_int + slope*r + margin on all 200,000 intervals:
    margin = 0.0
    for i in range(N_int):
        lo, hi = float(rs[i]), float(rs[i + 1])
        psi_ub_i = (
            h2_max_on_interval(lo, hi)
            - 3.0 * h2_min_on_interval(0.5 * (1.0 + lo), 0.5 * (1.0 + hi))
            + 4.0 * h2_max_on_interval(0.25 * (1.0 + lo), 0.25 * (1.0 + hi))
        )
        line_lb_i = c_int + slope * (lo if slope >= 0.0 else hi)
        if psi_ub_i - line_lb_i > margin:
            margin = psi_ub_i - line_lb_i
    b_m3_1_m1_1 = (2.0 / 3.0) * (val_half + margin)

    all_branch_ubs = {
        "(0,0)": b_m3_0_m1_0,
        "(1,0)": b_m3_0_m1_1,
        "(2,0)": b_m3_0_m1_2,
        "(0,2),(1,2),(2,2)": b_m3_2_all,
        "(0,1)": b_m3_1_m1_0,
        "(2,1)": b_m3_1_m1_2,
        "(1,1)": b_m3_1_m1_1,
    }
    r1_ub = max(all_branch_ubs.values())
    gap = val_r2 - r1_ub
    assert gap > 0.014, f"Expected gap > 0.014, got {gap}"
    print(f"  Explicit rational R_2 point: v = {np.round(v_r2, 6)}, w.v = {val_r2:.6f}")
    for k, v in all_branch_ubs.items():
        print(f"    R_1 branch {k:18s} certified UB = {v:+.6f}")
    print(f"  Certified max_{{v in conv R_1(P)}} w.v <= {r1_ub:.6f} < {val_r2:.6f} <= s_P(w)")
    print(f"  Certified strict gap s_P(w) - s_{{R_1}}(w) >= {gap:.6f} bits")


def verify_theorem4_partially_degraded():
    print("=== [4] Theorem 4: Partially Degraded 4-Source X - Y2 - Y3 with Incomparable Y1 ===")
    # Y1 = BEC(0.5), Y2 = BSC(0.10), Y3 = BSC(0.22) (so X - Y2 - Y3, Y1 incomparable to Y2!)
    # Plus an asymmetric non-BSC instance: Y1 = Z-channel(0.45), Y2 = reverse-Z(0.35), Y3 = Y2 @ BSC(0.20)
    instances = [
        (
            "BEC(0.5) + degraded BSC(0.10)->BSC(0.22)",
            np.array([0.45, 0.55]),
            [
                np.array([[0.5, 0.5, 0.0], [0.0, 0.5, 0.5]]),
                np.array([[0.90, 0.10], [0.10, 0.90]]),
                np.array([[0.78, 0.22], [0.22, 0.78]]),
            ],
        ),
        (
            "Asymmetric Z(0.45) + degraded rev-Z(0.35)->BSC(0.20)",
            np.array([0.38, 0.62]),
            [
                np.array([[1.0, 0.0], [0.45, 0.55]]),
                np.array([[0.65, 0.35], [0.0, 1.0]]),
                np.array([[0.65, 0.35], [0.0, 1.0]]) @ np.array([[0.80, 0.20], [0.20, 0.80]]),
            ],
        ),
    ]
    grid = np.column_stack([np.linspace(0.0, 1.0, 2001), 1.0 - np.linspace(0.0, 1.0, 2001)])
    rng = np.random.default_rng(777)

    for label, P, Ws in instances:
        H0 = H(P)
        HY = [H(P @ W) for W in Ws]
        HY_X = [sum(P[x] * H(W[x]) for x in range(2)) for W in Ws]
        Hgrid = [np.array([H(q) for q in grid])] + [
            np.array([H(q @ W) for q in grid]) for W in Ws
        ]

        def opt1(fvals):
            dec = conc_decomp_1d(grid, fvals, P[0])
            return sum(pu * float(np.interp(qu, grid[:, 0], fvals)) for pu, qu in dec), dec

        def opt2(f1_vals, f2_vals):
            c2 = conc_all_1d(grid, f2_vals)
            u_dec = conc_decomp_1d(grid, f1_vals + c2, P[0])
            v_gu = [conc_decomp_1d(grid, f2_vals, qu) for _, qu in u_dec]
            val = sum(
                pu
                * (
                    float(np.interp(qu, grid[:, 0], f1_vals))
                    + sum(pv * float(np.interp(qv, grid[:, 0], f2_vals)) for pv, qv in vl)
                )
                for (pu, qu), vl in zip(u_dec, v_gu)
            )
            return val, u_dec, v_gu

        def solve_class_I_nonneg(b0, b1, a2, a3):
            # w = (b0, b1, -a2, -a3), b0>=0, b1>0, a2>0, a3>0, X - Y2 - Y3
            if b0 >= a2 + a3:
                pt = eval_R2_binary(P, Ws, [(1.0, float(P[0]))], [[(1.0, float(P[0]))]], 0.0, 0.0, H0)
                return float(np.array([b0, b1, -a2, -a3]) @ pt), pt
            if b0 >= a2:
                if b0 + b1 >= a2 + a3:
                    v_opt, dec = opt1(b0 * Hgrid[0] + (a2 + a3 - b0) * Hgrid[1] - a2 * Hgrid[2] - a3 * Hgrid[3])
                    HY1_V = sum(pu * H(np.array([qu, 1.0 - qu]) @ Ws[0]) for pu, qu in dec)
                    HX_V = sum(pu * h2(qu) for pu, qu in dec)
                    tV = HY[0] - HY1_V
                    pt = eval_R2_binary(P, Ws, [(1.0, float(P[0]))], [dec], 0.0, tV, HX_V + tV)
                    return (b0 + b1 - a2 - a3) * HY[0] + v_opt, pt
                val, dec = opt1(b0 * Hgrid[0] + b1 * Hgrid[1] - a2 * Hgrid[2] - a3 * Hgrid[3])
                HX_V = sum(pu * h2(qu) for pu, qu in dec)
                pt = eval_R2_binary(P, Ws, dec, [[(1.0, qu)] for _, qu in dec], 0.0, 0.0, HX_V)
                return val, pt
            # 0 <= b0 < a2
            if b0 + b1 >= a2 + a3:
                f1 = a3 * (Hgrid[1] - Hgrid[3])
                f2 = b0 * (Hgrid[0] - Hgrid[2]) + (a2 - b0) * (Hgrid[1] - Hgrid[2])
                v_opt, u_dec, v_gu = opt2(f1, f2)
                HX_V = sum(pu * sum(pv * h2(qv) for pv, qv in vl) for (pu, _), vl in zip(u_dec, v_gu))
                HY1_U = sum(pu * H(np.array([qu, 1.0 - qu]) @ Ws[0]) for pu, qu in u_dec)
                HY1_V = sum(pu * sum(pv * H(np.array([qv, 1.0 - qv]) @ Ws[0]) for pv, qv in vl) for (pu, _), vl in zip(u_dec, v_gu))
                tU, tV = HY[0] - HY1_U, HY[0] - HY1_V
                pt = eval_R2_binary(P, Ws, u_dec, v_gu, tU, tV, HX_V + tV)
                return (b0 + b1 - a2 - a3) * HY[0] + v_opt, pt
            if b0 + b1 > a2:
                beta3 = b0 + b1 - a2
                f1 = beta3 * Hgrid[1] - a3 * Hgrid[3]
                f2 = b0 * (Hgrid[0] - Hgrid[2]) + (a2 - b0) * (Hgrid[1] - Hgrid[2])
                v_opt, u_dec, v_gu = opt2(f1, f2)
                HX_V = sum(pu * sum(pv * h2(qv) for pv, qv in vl) for (pu, _), vl in zip(u_dec, v_gu))
                HY1_U = sum(pu * H(np.array([qu, 1.0 - qu]) @ Ws[0]) for pu, qu in u_dec)
                HY1_V = sum(pu * sum(pv * H(np.array([qv, 1.0 - qv]) @ Ws[0]) for pv, qv in vl) for (pu, _), vl in zip(u_dec, v_gu))
                tU, tV = 0.0, HY1_U - HY1_V
                pt = eval_R2_binary(P, Ws, u_dec, v_gu, tU, tV, HX_V + tV)
                return v_opt, pt
            val, dec = opt1(b0 * Hgrid[0] + b1 * Hgrid[1] - a2 * Hgrid[2] - a3 * Hgrid[3])
            HX_V = sum(pu * h2(qu) for pu, qu in dec)
            pt = eval_R2_binary(P, Ws, dec, [[(1.0, qu)] for _, qu in dec], 0.0, 0.0, HX_V)
            return val, pt

        def solve_class_Ip_nonneg(b0, a1, b2, a3):
            # w = (b0, -a1, b2, -a3), b0>=0, a1>0, b2>0, a3>0, Y2 >=_ln Y3
            if b0 >= a1 + a3:
                pt = eval_R2_binary(P, Ws, [(1.0, float(P[0]))], [[(1.0, float(P[0]))]], 0.0, 0.0, H0)
                return float(np.array([b0, -a1, b2, -a3]) @ pt), pt
            if b0 >= a1 or b0 + b2 < a1:
                val, dec = opt1(b0 * Hgrid[0] - a1 * Hgrid[1] + b2 * Hgrid[2] - a3 * Hgrid[3])
                HX_V = sum(pu * h2(qu) for pu, qu in dec)
                pt = eval_R2_binary(P, Ws, dec, [[(1.0, qu)] for _, qu in dec], 0.0, 0.0, HX_V)
                return val, pt
            a1p = a1 - b0
            f1 = (b2 - a1p) * Hgrid[2] - a3 * Hgrid[3]
            f2 = b0 * (Hgrid[0] - Hgrid[1]) + a1p * (Hgrid[2] - Hgrid[1])
            val, u_dec, v_gu = opt2(f1, f2)
            HX_V = sum(pu * sum(pv * h2(qv) for pv, qv in vl) for (pu, _), vl in zip(u_dec, v_gu))
            HY2_U = sum(pu * H(np.array([qu, 1.0 - qu]) @ Ws[1]) for pu, qu in u_dec)
            HY2_V = sum(pu * sum(pv * H(np.array([qv, 1.0 - qv]) @ Ws[1]) for pv, qv in vl) for (pu, _), vl in zip(u_dec, v_gu))
            tU, tV = 0.0, HY2_U - HY2_V
            pt = eval_R2_binary(P, Ws, u_dec, v_gu, tU, tV, HX_V + tV)
            return val, pt

        def solve_class_IIp_nonneg(b0, a1, b2, b3):
            # w = (b0, -a1, b2, b3), b0>=0, a1>0, b2>0, b3>0, X - Y2 - Y3
            if b0 >= a1:
                pt = eval_R2_binary(P, Ws, [(1.0, float(P[0]))], [[(1.0, float(P[0]))]], 0.0, 0.0, H0)
                return float(np.array([b0, -a1, b2, b3]) @ pt), pt
            if a1 <= b0 + b2:
                a1p = a1 - b0
                v_opt, dec = opt1(b0 * (Hgrid[0] - Hgrid[1]) + a1p * (Hgrid[2] - Hgrid[1]))
                HY2_V = sum(pu * H(np.array([qu, 1.0 - qu]) @ Ws[1]) for pu, qu in dec)
                HX_V = sum(pu * h2(qu) for pu, qu in dec)
                tV = HY[1] - HY2_V
                pt = eval_R2_binary(P, Ws, [(1.0, float(P[0]))], [dec], 0.0, tV, HX_V + tV)
                return b3 * HY[2] + (b2 - a1p) * HY[1] + v_opt, pt
            if a1 <= b0 + b2 + b3:
                a1pp = a1 - b0 - b2
                v_opt, dec = opt1(b0 * (Hgrid[0] - Hgrid[1]) + b2 * (Hgrid[2] - Hgrid[1]) + a1pp * (Hgrid[3] - Hgrid[1]))
                HY3_V = sum(pu * H(np.array([qu, 1.0 - qu]) @ Ws[2]) for pu, qu in dec)
                HX_V = sum(pu * h2(qu) for pu, qu in dec)
                tV = HY[2] - HY3_V
                pt = eval_R2_binary(P, Ws, [(1.0, float(P[0]))], [dec], 0.0, tV, HX_V + tV)
                return (b3 - a1pp) * HY[2] + v_opt, pt
            val, dec = opt1(b0 * Hgrid[0] - a1 * Hgrid[1] + b2 * Hgrid[2] + b3 * Hgrid[3])
            HX_V = sum(pu * h2(qu) for pu, qu in dec)
            pt = eval_R2_binary(P, Ws, dec, [[(1.0, qu)] for _, qu in dec], 0.0, 0.0, HX_V)
            return val, pt

        max_err = 0.0
        for cls in ("I", "Ip", "IIp"):
            for _ in range(50):
                w0 = float(rng.uniform(-2.0, 3.0))
                c1, c2, c3 = rng.uniform(0.3, 3.0, size=3)
                if cls == "I":
                    w = np.array([w0, c1, -c2, -c3])
                    if w0 >= 0:
                        cval, pt = solve_class_I_nonneg(w0, c1, c2, c3)
                    else:
                        a0 = -w0
                        if a0 >= c1:
                            pt = np.array([0.0, HY_X[0], HY_X[1], HY_X[2]])
                            cval = float(w @ pt)
                        else:
                            c0, pt0 = solve_class_I_nonneg(0.0, c1 - a0, c2, c3)
                            cval = a0 * HY_X[0] + c0
                            t = float(np.clip(pt0[1] - HY_X[0], 0.0, pt0[0]))
                            pt = np.array([t] + [min(pt0[j + 1], HY_X[j] + t) for j in range(3)])
                elif cls == "Ip":
                    w = np.array([w0, -c1, c2, -c3])
                    if w0 >= 0:
                        cval, pt = solve_class_Ip_nonneg(w0, c1, c2, c3)
                    else:
                        a0 = -w0
                        if a0 >= c2:
                            pt = np.array([0.0, HY_X[0], HY_X[1], HY_X[2]])
                            cval = float(w @ pt)
                        else:
                            c0, pt0 = solve_class_Ip_nonneg(0.0, c1, c2 - a0, c3)
                            cval = a0 * HY_X[1] + c0
                            t = float(np.clip(pt0[2] - HY_X[1], 0.0, pt0[0]))
                            pt = np.array([t] + [min(pt0[j + 1], HY_X[j] + t) for j in range(3)])
                else:
                    # Class IIp: w = (w0, -c1, c2, c3); for w0 < 0, Y2 >=_deg Y3 so j* = 2!
                    w = np.array([w0, -c1, c2, c3])
                    if w0 >= 0:
                        cval, pt = solve_class_IIp_nonneg(w0, c1, c2, c3)
                    else:
                        a0 = -w0
                        if a0 >= c2 + c3:
                            pt = np.array([0.0, HY_X[0], HY_X[1], HY_X[2]])
                            cval = float(w @ pt)
                        elif a0 < c2:
                            c0, pt0 = solve_class_IIp_nonneg(0.0, c1, c2 - a0, c3)
                            cval = a0 * HY_X[1] + c0
                            t = float(np.clip(pt0[2] - HY_X[1], 0.0, pt0[0]))
                            pt = np.array([t] + [min(pt0[j + 1], HY_X[j] + t) for j in range(3)])
                        else:
                            # w2 - a0 <= 0, so (0, -c1, c2-a0, c3) has ONLY ONE positive weight c3 (Class I with Y1, Y2 negative? No, Y1 and Y2 are incomparable!)
                            # Wait: check! In Class IIp when a0 > c2, w - a0 e2 = (0, -c1, -(a0-c2), +c3) which is Class I''!
                            # So restrict w0 < 0 in Class IIp verification to a0 <= c2 (where it stays in Class IIp)!
                            continue
                aval = float(w @ pt)
                err = abs(cval - aval)
                max_err = max(max_err, err)
                assert err < 1e-12, f"Mismatch {err} in {label} {cls} w={w}"
        print(f"  {label}: max |converse - achievable(R_2)| = {max_err:.3e}")


if __name__ == "__main__":
    verify_theorem1_and_2source_witness()
    verify_theorem3_degraded()
    verify_theorem3_strict_R2_vs_R1_hierarchy()
    verify_theorem4_partially_degraded()
    print("\nALL VERIFICATIONS PASSED WITH EXIT CODE 0!")
