#!/usr/bin/env python3
"""Reproducible numerical verification for:
  'Two-Regime Chernoff-KL Duality and the Exact Double-Logarithmic Switching Law
   for Active Sequential Hypothesis Testing'

Verifies:
  1. Part 1 (Theorem 1): Exact switching-tree LP vs full-info TSP-Chernoff bound vs
     deterministic/randomized minimax separation, plus finite-alpha Monte Carlo of
     the probing + dwell + SPRT-verification policy across L = ln(1/alpha) in [10, 3000].
  2. Part 2 (Theorems 2-3):
     (a) Exact 2D Bellman DP on D = [[2,1],[1,2]] across four noise/structure regimes:
         independent noise (w=1,2), perfectly correlated equal noise (rank-1 yet
         non-collinear -> Theta(log log L)), drift-collinear noise (O(1)), and
         triangular acyclic D = [[2,1],[0,2]] (O(1)).
     (b) Exact Rao-Blackwellized Monte Carlo simulation of the explicit
         iterated-safety-margin policy on a 3-hypothesis 2-action Gaussian model
         across L = ln(1/alpha) from 1e2 up to 1e64, confirming convergence to the
         exact asymptotic constant W_cycle / (2 ln 2) for both symmetric and
         asymmetric switching costs.
  3. Generates publication-ready PDF figures for main.tex.
"""

import os
import math
import numpy as np
from scipy.optimize import brentq

OUT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def verify_part1_test2():
    print("=" * 72)
    print("PART 1 VERIFICATION: Macroscopic Switching-Tree Duality")
    print("=" * 72)

    # Concrete 3-hypothesis, 3-action statistical model:
    # Action a0: Y ~ N(0,1) under H0; Y ~ N(2,1) under H1 and H2 (P1^a0 = P2^a0).
    #   KL: D(0||1) = D(0||2) = D(1||0) = D(2||0) = 2.0, D(1||2) = D(2||1) = 0.0.
    # Action a1: Y = (U, V) independent:
    #   U ~ Exp(r*) under H0, Exp(1) under H1, H2 -> D_U({1,2}||0) = 10.0, D_U(0||{1,2}) = 1.6843 < 2.0.
    #   V ~ Exp(1) under H0, H1, Exp(r*) under H2 -> D_V(1||2) = 10.0, D_V(2||1) = 1.6843.
    #   Hence H0 strictly prefers staying at a0 (C0* = 0.50 < 0.25 + 1/1.6843 = 0.8437).
    # Action a2: symmetric with H1 <-> H2 on V.
    r_star = brentq(lambda r: r - 1.0 - math.log(r) - 10.0, 2.0, 30.0)
    d12_a1 = r_star - 1.0 - math.log(r_star)  # = 10.0
    d21_a1 = 1.0 / r_star - 1.0 + math.log(r_star)  # = 1.684339...

    kappa = 0.25
    J0_opt = 0.50
    J0_switch = kappa + 1.0 / d21_a1  # 0.8437 > 0.50
    assert J0_opt < J0_switch
    J1_opt = kappa + 1.0 / d12_a1  # 0.35
    J2_stay = kappa + 1.0 / d21_a1  # 0.8437...
    J2_switch = 2.0 * kappa + 1.0 / d12_a1  # 0.60
    assert J2_switch < J2_stay

    V_full_info = (J0_opt + J1_opt + J1_opt) / 3.0  # 0.40
    V_tree_bayes = (J0_opt + J1_opt + J2_switch) / 3.0  # 0.483333...
    V_det_minimax = max(J0_opt, J1_opt, J2_switch)  # 0.60
    V_rand_minimax = max(J0_opt, 0.5 * (J1_opt + J2_switch))  # 0.50

    print(f"Exponential scale r* = {r_star:.6f}: D(1||2)={d12_a1:.6f}, D(2||1)={d21_a1:.6f}")
    print(f"  J0* = {J0_opt:.4f} (vs switch {J0_switch:.4f}), J1* = {J1_opt:.4f}, J2(stay) = {J2_stay:.4f}, J2(switch) = {J2_switch:.4f}")
    print(f"  Full-info TSP-Chernoff bound:  {V_full_info:.6f}")
    print(f"  Optimal Bayesian tree value:   {V_tree_bayes:.6f} (exploration gap = {V_tree_bayes - V_full_info:.6f})")
    print(f"  Deterministic minimax value:   {V_det_minimax:.6f}")
    print(f"  Randomized minimax value:      {V_rand_minimax:.6f} (strictly smaller!)")

    rng = np.random.default_rng(20261201)
    L_list = [15.0, 30.0, 100.0, 300.0, 1000.0, 3000.0]
    n_trials = 2000
    mc_results = []

    for L in L_list:
        thresh = L + math.log(3.0)
        w_sw = kappa * L
        # Chernoff information at a0 is C(N(0,1), N(2,1)) = 0.5; at a1 is >= 0.45.
        # Probing budget ceil(2.5 * ln(L + e)) gives branch error <= L^{-1.1} = o(1/L).
        n_probe = max(3, int(math.ceil(2.5 * math.log(L + math.e))))

        costs_by_h = []
        errs_by_h = []
        for h in [0, 1, 2]:
            total_cost = 0.0
            total_err = 0
            for _ in range(n_trials):
                cost = 0.0
                S = np.zeros((3, 3))
                cur_a = 0

                def sample_action(a, n_steps):
                    nonlocal cost, cur_a
                    if a != cur_a:
                        cost += w_sw
                        cur_a = a
                    cost += n_steps
                    if a == 0:
                        mu = 0.0 if h == 0 else 2.0
                        y = rng.normal(mu * n_steps, math.sqrt(n_steps))
                        llr_0_12 = -2.0 * y + 2.0 * n_steps
                        S[0, 1] += llr_0_12
                        S[0, 2] += llr_0_12
                        S[1, 0] -= llr_0_12
                        S[2, 0] -= llr_0_12
                    elif a == 1:
                        rate_u = r_star if h == 0 else 1.0
                        u = rng.gamma(n_steps, 1.0 / rate_u)
                        rate_v = r_star if h == 2 else 1.0
                        v = rng.gamma(n_steps, 1.0 / rate_v)
                        llr_u_12_0 = -n_steps * math.log(r_star) + (r_star - 1.0) * u
                        llr_v_01_2 = -n_steps * math.log(r_star) + (r_star - 1.0) * v
                        S[1, 0] += llr_u_12_0
                        S[0, 1] -= llr_u_12_0
                        S[2, 0] += llr_u_12_0 - llr_v_01_2
                        S[0, 2] -= llr_u_12_0 - llr_v_01_2
                        S[1, 2] += llr_v_01_2
                        S[2, 1] -= llr_v_01_2
                    else:
                        rate_u = r_star if h == 0 else 1.0
                        u = rng.gamma(n_steps, 1.0 / rate_u)
                        rate_v = r_star if h == 1 else 1.0
                        v = rng.gamma(n_steps, 1.0 / rate_v)
                        llr_u_12_0 = -n_steps * math.log(r_star) + (r_star - 1.0) * u
                        llr_v_02_1 = -n_steps * math.log(r_star) + (r_star - 1.0) * v
                        S[2, 0] += llr_u_12_0
                        S[0, 2] -= llr_u_12_0
                        S[1, 0] += llr_u_12_0 - llr_v_02_1
                        S[0, 1] -= llr_u_12_0 - llr_v_02_1
                        S[2, 1] += llr_v_02_1
                        S[1, 2] -= llr_v_02_1

                # Step 1: Probe at a0
                sample_action(0, n_probe)
                if S[0, 1] >= 0.0:
                    while min(S[0, 1], S[0, 2]) < thresh:
                        rem = thresh - min(S[0, 1], S[0, 2])
                        step = max(1, int(math.ceil(rem / 2.0)))
                        sample_action(0, step)
                        if S[0, 1] < -thresh:
                            break
                else:
                    sample_action(1, n_probe)
                    if S[1, 2] >= 0.0:
                        while min(S[1, 0], S[1, 2]) < thresh:
                            rem = thresh - min(S[1, 0], S[1, 2])
                            step = max(1, int(math.ceil(rem / 10.0)))
                            sample_action(1, step)
                            if S[1, 2] < -thresh or S[1, 0] < -thresh:
                                break
                    else:
                        while min(S[2, 0], S[2, 1]) < thresh:
                            rem = thresh - min(S[2, 0], S[2, 1])
                            step = max(1, int(math.ceil(rem / 10.0)))
                            sample_action(2, step)
                            if S[2, 1] < -thresh or S[2, 0] < -thresh:
                                break

                decided = -1
                while decided == -1:
                    for cand in range(3):
                        others = [j for j in range(3) if j != cand]
                        if min(S[cand, j] for j in others) >= thresh:
                            decided = cand
                            break
                    if decided == -1:
                        scores = [min(S[c, j] for j in range(3) if j != c) for c in range(3)]
                        ml = int(np.argmax(scores))
                        sample_action(ml, max(1, int(math.ceil(0.05 * L))))

                total_cost += cost
                if decided != h:
                    total_err += 1
            costs_by_h.append(total_cost / (n_trials * L))
            errs_by_h.append(total_err / n_trials)
        bayes_norm = sum(costs_by_h) / 3.0
        mc_results.append((L, costs_by_h, bayes_norm, max(errs_by_h)))
        print(
            f"  L={L:6.1f}: J0={costs_by_h[0]:.4f}, J1={costs_by_h[1]:.4f}, "
            f"J2={costs_by_h[2]:.4f} | Bayes={bayes_norm:.4f} (theory {V_tree_bayes:.4f}) | max_err={max(errs_by_h):.1e}"
        )

    return {
        "r_star": r_star,
        "d21_a1": d21_a1,
        "V_full_info": V_full_info,
        "V_tree_bayes": V_tree_bayes,
        "V_det_minimax": V_det_minimax,
        "V_rand_minimax": V_rand_minimax,
        "mc_results": mc_results,
    }


def solve_2d_dp_regimes(L_list=(25, 50, 100, 200, 400, 800, 1600)):
    print("\n" + "=" * 72)
    print("PART 2A VERIFICATION: Exact 2D Bellman DP Across Four Regimes")
    print("=" * 72)
    L_max = max(L_list)
    out = {}

    for w in [1.0, 2.0]:
        f = np.zeros(L_max + 20)
        g = np.zeros(L_max + 20)
        for r in range(1, L_max + 20):
            f[r] = 1.0 + 0.5 * f[max(0, r - 3)] + 0.5 * f[max(0, r - 1)]
            g[r] = 2.0 + g[max(0, r - 2)]
        V1 = np.zeros((L_max + 1, L_max + 1), dtype=np.float64)
        for r in range(1, L_max + 1):
            V1[0, r] = min(g[r], f[r] + w)
            V1[r, 0] = f[r]
        for s in range(2, 2 * L_max + 1):
            r1_min = max(1, s - L_max)
            r1_max = min(L_max, s - 1)
            r1 = np.arange(r1_min, r1_max + 1)
            r2 = s - r1
            c1 = 1.0 + 0.25 * (
                V1[np.maximum(0, r1 - 3), np.maximum(0, r2 - 2)]
                + V1[np.maximum(0, r1 - 3), r2]
                + V1[np.maximum(0, r1 - 1), np.maximum(0, r2 - 2)]
                + V1[np.maximum(0, r1 - 1), r2]
            )
            c2 = 1.0 + 0.25 * (
                V1[np.maximum(0, r2 - 3), np.maximum(0, r1 - 2)]
                + V1[np.maximum(0, r2 - 3), r1]
                + V1[np.maximum(0, r2 - 1), np.maximum(0, r1 - 2)]
                + V1[np.maximum(0, r2 - 1), r1]
            )
            V1[r1, r2] = np.minimum(c1, c2 + w)
        deltas = [V1[L, L] - (2.0 / 3.0) * L for L in L_list]
        out[f"indep_w{int(w)}"] = deltas
        print(f"Independent noise (w={w}):")
        for L, d in zip(L_list, deltas):
            print(f"  L={L:4d}: Delta={d:.5f}, Delta/lnlnL={d/math.log(math.log(L)):.4f}")

    # Rank-1 equal correlated noise e1 = e2 in {-1, +1}
    w = 1.0
    f = np.zeros(L_max + 20)
    g = np.zeros(L_max + 20)
    for r in range(1, L_max + 20):
        f[r] = 1.0 + 0.5 * f[max(0, r - 3)] + 0.5 * f[max(0, r - 1)]
        g[r] = 2.0 + g[max(0, r - 2)]
    V1 = np.zeros((L_max + 1, L_max + 1), dtype=np.float64)
    for r in range(1, L_max + 1):
        V1[0, r] = min(g[r], f[r] + w)
        V1[r, 0] = f[r]
    for s in range(2, 2 * L_max + 1):
        r1_min = max(1, s - L_max)
        r1_max = min(L_max, s - 1)
        r1 = np.arange(r1_min, r1_max + 1)
        r2 = s - r1
        c1 = 1.0 + 0.5 * V1[np.maximum(0, r1 - 3), np.maximum(0, r2 - 2)] + 0.5 * V1[np.maximum(0, r1 - 1), r2]
        c2 = 1.0 + 0.5 * V1[np.maximum(0, r2 - 3), np.maximum(0, r1 - 2)] + 0.5 * V1[np.maximum(0, r2 - 1), r1]
        V1[r1, r2] = np.minimum(c1, c2 + w)
    deltas = [V1[L, L] - (2.0 / 3.0) * L for L in L_list]
    out["equal_corr_w1"] = deltas
    print("Rank-1 equal correlated noise e1=e2 (w=1, sigma_{2|1}=sigma_{1|2}=1/3 > 0):")
    for L, d in zip(L_list, deltas):
        print(f"  L={L:4d}: Delta={d:.5f}, Delta/lnlnL={d/math.log(math.log(L)):.4f}")

    # Drift-collinear noise on D = [[4,2],[2,4]]
    f = np.zeros(L_max + 20)
    g = np.zeros(L_max + 20)
    for r in range(1, L_max + 20):
        f[r] = 1.0 + 0.5 * f[max(0, r - 6)] + 0.5 * f[max(0, r - 2)]
        g[r] = 1.0 + 0.5 * g[max(0, r - 3)] + 0.5 * g[max(0, r - 1)]
    V1 = np.zeros((L_max + 1, L_max + 1), dtype=np.float64)
    for r in range(1, L_max + 1):
        V1[0, r] = min(g[r], f[r] + w)
        V1[r, 0] = f[r]
    for s in range(2, 2 * L_max + 1):
        r1_min = max(1, s - L_max)
        r1_max = min(L_max, s - 1)
        r1 = np.arange(r1_min, r1_max + 1)
        r2 = s - r1
        c1 = 1.0 + 0.5 * V1[np.maximum(0, r1 - 6), np.maximum(0, r2 - 3)] + 0.5 * V1[np.maximum(0, r1 - 2), np.maximum(0, r2 - 1)]
        c2 = 1.0 + 0.5 * V1[np.maximum(0, r2 - 6), np.maximum(0, r1 - 3)] + 0.5 * V1[np.maximum(0, r2 - 2), np.maximum(0, r1 - 1)]
        V1[r1, r2] = np.minimum(c1, c2 + w)
    deltas = [V1[L, L] - (1.0 / 3.0) * L for L in L_list]
    out["collinear_w1"] = deltas
    print("Drift-collinear noise (w=1, sigma_{2|1}=sigma_{1|2}=0):")
    for L, d in zip(L_list, deltas):
        print(f"  L={L:4d}: Delta={d:.5f}")

    # Triangular acyclic D = [[2,1],[0,2]]
    f2 = np.zeros(L_max + 20)
    g1 = np.zeros(L_max + 20)
    for r in range(1, L_max + 20):
        f2[r] = 1.0 + 0.5 * f2[max(0, r - 3)] + 0.5 * f2[max(0, r - 1)]
        g1[r] = 2.0 + g1[max(0, r - 2)]
    V1 = np.zeros((L_max + 1, L_max + 1), dtype=np.float64)
    V2 = np.zeros((L_max + 1, L_max + 1), dtype=np.float64)
    for r in range(1, L_max + 1):
        V2[0, r] = f2[r]
        V1[0, r] = min(g1[r], f2[r] + w)
        V1[r, 0] = f2[r]
        V2[r, 0] = f2[r] + w
    for s in range(2, 2 * L_max + 1):
        r1_min = max(1, s - L_max)
        r1_max = min(L_max, s - 1)
        r1 = np.arange(r1_min, r1_max + 1)
        r2 = s - r1
        c1 = 1.0 + 0.25 * (
            V1[np.maximum(0, r1 - 3), np.maximum(0, r2 - 2)]
            + V1[np.maximum(0, r1 - 3), r2]
            + V1[np.maximum(0, r1 - 1), np.maximum(0, r2 - 2)]
            + V1[np.maximum(0, r1 - 1), r2]
        )
        c2 = 1.0 + 0.5 * V2[r1, np.maximum(0, r2 - 3)] + 0.5 * V2[r1, np.maximum(0, r2 - 1)]
        V1[r1, r2] = np.minimum(c1, c2 + w)
        V2[r1, r2] = np.minimum(c2, c1 + w)
    deltas = [V1[L, L] - 0.75 * L for L in L_list]
    out["triangular_w1"] = deltas
    print("Triangular acyclic D=[[2,1],[0,2]] (w=1, sigma_{1|2}=0):")
    for L, d in zip(L_list, deltas):
        print(f"  L={L:4d}: Delta={d:.5f}")

    return out


def verify_part2_gaussian_policy():
    print("\n" + "=" * 72)
    print("PART 2B VERIFICATION: Rao-Blackwellized Iterated-Safety-Margin Gaussian MC")
    print("=" * 72)
    # 3-hypothesis, 2-action 1D Gaussian model:
    #   Under a1: Y ~ N(mu_i^(1), 1), mu_0=0, mu_1=2, mu_2=sqrt(2) => d_11=2, d_12=1.
    #   Under a2: Y ~ N(mu_i^(2), 1), mu_0=0, mu_1=sqrt(2), mu_2=2 => d_21=1, d_22=2.
    #   Transverse std: sigma_{2|1} = sigma_{1|2} = (2*sqrt(2) - 2)/3 = 0.276142... > 0.
    # Exact Rao-Blackwellized excess estimator via Optional Stopping on theta1 + theta2 + t:
    #   E_0[steps + sw_cost - (2/3)*L] = E_0[sw_cost + (2/3)*ln(2) - theta1(tau) - theta2(tau)]!
    rng = np.random.default_rng(20261202)
    s2 = math.sqrt(2.0)
    a11 = (4.0 - s2) / 3.0
    a21 = (2.0 * s2 - 2.0) / 3.0
    u_star = 12.0
    C_margin = 2.6 * a21

    def gamma(u):
        uu = max(u, u_star)
        return C_margin * math.sqrt(uu * math.log(uu))

    def sim_policy(L, w12=1.0, w21=1.0, n_trials=4000):
        L_thr = L + math.log(2.0)
        rb_excess = np.empty(n_trials)
        sw_counts = np.empty(n_trials)
        for tr in range(n_trials):
            th1 = L_thr / 3.0
            th2 = L_thr / 3.0
            cur = 1
            sw_cost = 0.0
            n_sw = 0
            while max(th1, th2) > u_star and n_sw < 200:
                if cur == 1:
                    while th1 > gamma(th2) and th2 > 0.0:
                        gap = th1 - gamma(th2)
                        blk = 1 if gap < 10.0 else max(1, int(gap * 0.5))
                        z = rng.normal(0.0, math.sqrt(blk))
                        th1 += -blk + a11 * z
                        th2 += a21 * z
                    if th2 <= 0.0:
                        break
                    cur = 2
                    sw_cost += w12
                    n_sw += 1
                else:
                    while th2 > gamma(th1) and th1 > 0.0:
                        gap = th2 - gamma(th1)
                        blk = 1 if gap < 10.0 else max(1, int(gap * 0.5))
                        z = rng.normal(0.0, math.sqrt(blk))
                        th2 += -blk + a11 * z
                        th1 += a21 * z
                    if th1 <= 0.0:
                        break
                    cur = 1
                    sw_cost += w21
                    n_sw += 1

            # Clean 1-switch final cleanup: finish current action's primary LLR, then other!
            if cur == 1:
                while 2.0 * th1 + th2 > 0.0:
                    z = rng.normal(0.0, 1.0)
                    th1 += -1.0 + a11 * z
                    th2 += a21 * z
                if th1 + 2.0 * th2 > 0.0:
                    cur = 2
                    sw_cost += w12
                    n_sw += 1
                    while (2.0 * th1 + th2 > 0.0) or (th1 + 2.0 * th2 > 0.0):
                        z = rng.normal(0.0, 1.0)
                        th2 += -1.0 + a11 * z
                        th1 += a21 * z
            else:
                while th1 + 2.0 * th2 > 0.0:
                    z = rng.normal(0.0, 1.0)
                    th2 += -1.0 + a11 * z
                    th1 += a21 * z
                if 2.0 * th1 + th2 > 0.0:
                    cur = 1
                    sw_cost += w21
                    n_sw += 1
                    while (2.0 * th1 + th2 > 0.0) or (th1 + 2.0 * th2 > 0.0):
                        z = rng.normal(0.0, 1.0)
                        th1 += -1.0 + a11 * z
                        th2 += a21 * z

            rb_excess[tr] = sw_cost + (2.0 / 3.0) * math.log(2.0) - th1 - th2
            sw_counts[tr] = n_sw
        return float(rb_excess.mean()), float(rb_excess.std() / math.sqrt(n_trials)), float(sw_counts.mean())

    L_vals = [1e2, 1e4, 1e8, 1e16, 1e32, 1e64]
    res_sym = []
    res_asym = []
    exact_sym = 1.0 / math.log(2.0)
    exact_asym = 1.5 / math.log(2.0)

    print(f"Symmetric w12=w21=1.0 (W_cycle=2.0, exact slope = {exact_sym:.4f}):")
    for L in L_vals:
        ex, se, sw = sim_policy(L, 1.0, 1.0, n_trials=4000)
        lll = math.log(math.log(L))
        res_sym.append((L, lll, ex, se, sw))
        print(f"  L={L:7.0e} (lnlnL={lll:5.3f}): Delta={ex:7.4f} +/- {se:.4f}, avg_sw={sw:5.2f}, Delta/lnlnL={ex/lll:.4f}")

    print(f"Asymmetric w12=0.5, w21=2.5 (W_cycle=3.0, exact slope = {exact_asym:.4f}):")
    for L in L_vals:
        ex, se, sw = sim_policy(L, 0.5, 2.5, n_trials=4000)
        lll = math.log(math.log(L))
        res_asym.append((L, lll, ex, se, sw))
        print(f"  L={L:7.0e} (lnlnL={lll:5.3f}): Delta={ex:7.4f} +/- {se:.4f}, avg_sw={sw:5.2f}, Delta/lnlnL={ex/lll:.4f}")

    slope_sym = (res_sym[-1][2] - res_sym[2][2]) / (res_sym[-1][1] - res_sym[2][1])
    slope_asym = (res_asym[-1][2] - res_asym[2][2]) / (res_asym[-1][1] - res_asym[2][1])
    print(f"Observed slope [1e8 -> 1e64] sym:  {slope_sym:.4f} (exact theory {exact_sym:.4f})")
    print(f"Observed slope [1e8 -> 1e64] asym: {slope_asym:.4f} (exact theory {exact_asym:.4f})")
    return res_sym, res_asym


def make_figures(p1, dp_out, mc_sym, mc_asym):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.labelsize": 10.5,
        "axes.titlesize": 11,
        "legend.fontsize": 8.6,
        "xtick.labelsize": 9.5,
        "ytick.labelsize": 9.5,
    })

    # Figure 1: Part 1 Monte Carlo convergence to switching-tree duality
    fig, ax = plt.subplots(figsize=(6.4, 3.7))
    Ls = [r[0] for r in p1["mc_results"]]
    J1s = [r[1][1] for r in p1["mc_results"]]
    J2s = [r[1][2] for r in p1["mc_results"]]
    Bs = [r[2] for r in p1["mc_results"]]

    ax.semilogx(Ls, Bs, "o-", color="#1b4f72", lw=2.0, ms=6, label=r"MC Bayesian cost $\mathbb{E}_\pi[C_\tau]/\ln(1/\alpha)$")
    ax.semilogx(Ls, J2s, "s--", color="#922b21", lw=1.4, ms=5, label=r"MC $H_2$ cost $\mathbb{E}_2[C_\tau]/\ln(1/\alpha)$")
    ax.semilogx(Ls, J1s, "^--", color="#1e8449", lw=1.4, ms=5, label=r"MC $H_1$ cost $\mathbb{E}_1[C_\tau]/\ln(1/\alpha)$")
    ax.axhline(p1["V_tree_bayes"], color="#1b4f72", ls=":", lw=1.6, label=rf"Tree duality optimum $V_{{\mathrm{{tree}}}}^*(\kappa) = {p1['V_tree_bayes']:.4f}$")
    ax.axhline(p1["V_full_info"], color="#555555", ls="-.", lw=1.4, label=rf"Full-info TSP-Chernoff bound $= {p1['V_full_info']:.4f}$")
    ax.set_xlabel(r"Error-exponent scale $L = \ln(1/\alpha)$")
    ax.set_ylabel(r"Normalized expected cost $C_\tau / \ln(1/\alpha)$")
    ax.set_ylim(0.30, 1.45)
    ax.grid(True, which="both", alpha=0.28)
    ax.legend(loc="upper right", frameon=True, framealpha=0.93)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT_DIR, "fig_part1_tree_duality.pdf"))
    plt.close(fig)

    # Figure 2: Two-panel Part 2 verification
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.0))

    L_list = np.array([25, 50, 100, 200, 400, 800, 1600], dtype=float)
    lll_dp = np.log(np.log(L_list))
    ax1.plot(lll_dp, dp_out["indep_w2"], "D-", color="#7d3c98", lw=1.8, ms=5, label=r"Coupled indep. noise ($w=2$)")
    ax1.plot(lll_dp, dp_out["indep_w1"], "o-", color="#1b4f72", lw=1.8, ms=5, label=r"Coupled indep. noise ($w=1$)")
    ax1.plot(lll_dp, dp_out["equal_corr_w1"], "s-", color="#117a65", lw=1.8, ms=5, label=r"Rank-1 equal noise $e_1=e_2$ ($w=1$)")
    ax1.plot(lll_dp, dp_out["collinear_w1"], "^--", color="#b9770e", lw=1.5, ms=5, label=r"Drift-collinear noise ($\sigma_\perp=0$)")
    ax1.plot(lll_dp, dp_out["triangular_w1"], "v--", color="#922b21", lw=1.5, ms=5, label=r"Triangular DAG ($d_{21}=0$)")
    ax1.set_xlabel(r"$\ln\ln L$")
    ax1.set_ylabel(r"Exact 2D DP excess cost $\Delta(L)$")
    ax1.set_title("(a) Exact 2D Bellman DP: Digraph Dichotomy")
    ax1.grid(True, alpha=0.3)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.93, fontsize=8.2)

    lll_mc = np.array([r[1] for r in mc_sym])
    ex_sym = np.array([r[2] for r in mc_sym])
    ex_asym = np.array([r[2] for r in mc_asym])
    ax2.plot(lll_mc, ex_asym, "s-", color="#922b21", lw=1.9, ms=5.5, label=r"Asym. $w=(0.5, 2.5)$, $W_{\mathrm{cycle}}=3$")
    ax2.plot(lll_mc, ex_sym, "o-", color="#1b4f72", lw=1.9, ms=5.5, label=r"Sym. $w=(1, 1)$, $W_{\mathrm{cycle}}=2$")
    ref_asym = ex_asym[3] + (1.5 / math.log(2.0)) * (lll_mc - lll_mc[3])
    ref_sym = ex_sym[3] + (1.0 / math.log(2.0)) * (lll_mc - lll_mc[3])
    ax2.plot(lll_mc, ref_asym, ":", color="#922b21", lw=1.7, label=r"Exact slope $W_{\mathrm{cycle}}/(2\ln 2) = 2.164$")
    ax2.plot(lll_mc, ref_sym, ":", color="#1b4f72", lw=1.7, label=r"Exact slope $W_{\mathrm{cycle}}/(2\ln 2) = 1.443$")
    ax2.set_xlabel(r"$\ln\ln\ln(1/\alpha) = \ln\ln L$")
    ax2.set_ylabel(r"Excess cost $\Delta_0(\alpha)$")
    ax2.set_title(r"(b) Iterated-Margin Policy ($L \in [10^2, 10^{64}]$)")
    ax2.grid(True, alpha=0.3)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.93, fontsize=8.2)

    fig.tight_layout()
    fig.savefig(os.path.join(OUT_DIR, "fig_part2_double_log.pdf"))
    plt.close(fig)
    print("\nSaved figures to:", OUT_DIR)


if __name__ == "__main__":
    p1 = verify_part1_test2()
    dp_out = solve_2d_dp_regimes()
    mc_sym, mc_asym = verify_part2_gaussian_policy()
    make_figures(p1, dp_out, mc_sym, mc_asym)
