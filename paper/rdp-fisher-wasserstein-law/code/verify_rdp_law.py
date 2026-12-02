#!/usr/bin/env python3
"""
Reproducible numerical verification and figure generation for:
"The Universal Fisher-Wasserstein Quadratic Overhead Law and Barycenter Geometry
of High-Rate Rate-Distortion-Perception Tradeoffs"

Dependencies: numpy, scipy, matplotlib.
Outputs:
  - results.json (exact numerical tables)
  - ../fig_universal_law.pdf
  - ../fig_fix_rose_barycenter.pdf
"""
import json
import os
import time
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
PAPER_DIR = os.path.dirname(SCRIPT_DIR)


# ---------------------------------------------------------------------------
# Core numerical routines: Blahut-Arimoto, Sinkhorn, continuous-CDF W_2^2,
# entropic mirror descent for RDP, and smooth forward-MMSE barycenters.
# ---------------------------------------------------------------------------

def w2_cont_and_grad(x, p, q):
    """Continuous piecewise-linear CDF W_2^2(p, q) and exact discrete gradient wrt q."""
    dx = x[1] - x[0]
    edges = np.empty(len(x) + 1)
    edges[0] = x[0] - 0.5 * dx
    edges[1:-1] = 0.5 * (x[:-1] + x[1:])
    edges[-1] = x[-1] + 0.5 * dx

    Fp = np.empty(len(x) + 1); Fp[0] = 0.0; Fp[1:] = np.cumsum(p); Fp[-1] = 1.0
    Fq = np.empty(len(x) + 1); Fq[0] = 0.0; Fq[1:] = np.cumsum(q); Fq[-1] = 1.0

    Fq_mid = 0.5 * (Fq[:-1] + Fq[1:])
    idx = np.clip(np.searchsorted(Fp, Fq_mid, side="right") - 1, 0, len(x) - 1)
    p_safe = np.maximum(p[idx], 1e-300)
    T = edges[idx] + dx * (Fq_mid - Fp[idx]) / p_safe
    T_prime = dx / p_safe

    diff = x - T
    w2 = float(np.sum(q * diff * diff))

    s = -2.0 * q * diff * T_prime
    suffix = np.cumsum(s[::-1])[::-1]
    grad = diff * diff + suffix - 0.5 * s
    grad -= np.dot(q, grad)
    return w2, grad, T


def w2_cont_exact(x, p1, p2):
    """Exact integral int_0^1 (F_1^{-1}(u) - F_2^{-1}(u))^2 du on merged breakpoints."""
    dx = x[1] - x[0]
    edges = np.empty(len(x) + 1)
    edges[0] = x[0] - 0.5 * dx
    edges[1:-1] = 0.5 * (x[:-1] + x[1:])
    edges[-1] = x[-1] + 0.5 * dx
    F1 = np.concatenate([[0.0], np.cumsum(p1)]); F1[-1] = 1.0
    F2 = np.concatenate([[0.0], np.cumsum(p2)]); F2[-1] = 1.0
    u = np.unique(np.concatenate([F1, F2]))
    Q1 = np.interp(u, F1, edges)
    Q2 = np.interp(u, F2, edges)
    d = Q1 - Q2
    du = np.diff(u)
    # Exact integral of piecewise linear d(u)^2 on each interval [u_k, u_{k+1}]
    return float(np.sum(du * (d[:-1] ** 2 + d[:-1] * d[1:] + d[1:] ** 2) / 3.0))


def mccann_barycenter_exact(x, p, q_end, alpha):
    """Exact cell-CDF McCann W_2 barycenter ((1-alpha)*Id + alpha*T)_# p."""
    dx = x[1] - x[0]
    edges = np.empty(len(x) + 1)
    edges[0] = x[0] - 0.5 * dx
    edges[1:-1] = 0.5 * (x[:-1] + x[1:])
    edges[-1] = x[-1] + 0.5 * dx
    Fp = np.concatenate([[0.0], np.cumsum(p)]); Fp[-1] = 1.0
    Fq = np.concatenate([[0.0], np.cumsum(q_end)]); Fq[-1] = 1.0
    u_all = np.unique(np.concatenate([Fp, Fq]))
    Qp = np.interp(u_all, Fp, edges)
    Qq = np.interp(u_all, Fq, edges)
    Q_bary = (1.0 - alpha) * Qp + alpha * Qq
    F_bary_edges = np.interp(edges, Q_bary, u_all)
    q_bary = np.maximum(np.diff(F_bary_edges), 0.0)
    q_bary /= np.sum(q_bary)
    return q_bary


def forward_mmse_marginal(x, p, tau):
    """Smooth marginal of M_tau(Y_tau) = E[X | X + sqrt(tau)*G = Y_tau] on grid x."""
    dx = x[1] - x[0]
    pad = int(np.ceil(5.0 * np.sqrt(tau) / dx))
    y = np.concatenate([x[0] - dx * np.arange(pad, 0, -1), x, x[-1] + dx * np.arange(1, pad + 1)])
    K = np.exp(-0.5 * ((y[:, None] - x[None, :]) ** 2) / tau)
    W = K * p[None, :]
    pY = np.sum(W, axis=1)
    pY /= np.sum(pY)
    M_y = (W @ x) / np.maximum(np.sum(W, axis=1), 1e-300)
    edges = np.empty(len(x) + 1)
    edges[0] = x[0] - 0.5 * dx
    edges[1:-1] = 0.5 * (x[:-1] + x[1:])
    edges[-1] = x[-1] + 0.5 * dx
    FY = np.concatenate([[0.0], np.cumsum(pY)]); FY[-1] = 1.0
    M_edges = np.empty(len(y) + 1)
    M_edges[1:-1] = 0.5 * (M_y[:-1] + M_y[1:])
    M_edges[0] = M_y[0] - 0.5 * (M_y[1] - M_y[0])
    M_edges[-1] = M_y[-1] + 0.5 * (M_y[-1] - M_y[-2])
    q_mmse = np.maximum(np.diff(np.interp(edges, M_edges, FY)), 1e-16)
    q_mmse /= np.sum(q_mmse)
    return q_mmse


def sinkhorn_fast(K, KC, p, q, lam, max_iter=3000, tol=1e-12, u_init=None, v_init=None):
    u = np.ones_like(p) if u_init is None else u_init.copy()
    v = np.ones_like(q) if v_init is None else v_init.copy()
    for it in range(max_iter):
        u = p / np.maximum(K @ v, 1e-300)
        v_new = q / np.maximum(K.T @ u, 1e-300)
        if it % 5 == 4 and np.max(np.abs(u * (K @ v_new) - p)) < tol:
            v = v_new
            break
        v = v_new
    s = np.sqrt(np.max(u) / max(np.max(v), 1e-300))
    if 1e-50 < s < 1e50:
        u /= s
        v *= s
    D_val = float(u @ (KC @ v))
    mp = p > 0; mq = q > 0
    F_val = float(
        np.dot(p[mp], np.log(np.maximum(u[mp], 1e-300) / p[mp]))
        + np.dot(q[mq], np.log(np.maximum(v[mq], 1e-300) / q[mq]))
    )
    I_val = F_val - lam * D_val
    grad_F = np.log(np.maximum(v, 1e-300)) - np.log(np.maximum(q, 1e-300))
    grad_F -= np.dot(q, grad_F)
    return I_val, D_val, F_val, grad_F, u, v


def blahut_arimoto_fast(C, p, lam, max_iter=20000, tol=1e-13, q_init=None):
    K = np.exp(-lam * C)
    KC = K * C
    q = p.copy() if q_init is None else q_init.copy()
    for it in range(max_iter):
        Kq = K @ q
        u = p / np.maximum(Kq, 1e-300)
        c = K.T @ u
        q_new = q * c
        q_new /= np.sum(q_new)
        if it % 20 == 19 and np.max(np.abs(q_new * np.log(np.maximum(c, 1e-300)))) < tol:
            q = q_new
            break
        q = q_new
    Kq = K @ q
    u = p / np.maximum(Kq, 1e-300)
    D_val = float(u @ (KC @ q))
    mp = p > 0
    I_val = float(-np.dot(p[mp], np.log(np.maximum(Kq[mp], 1e-300))) - lam * D_val)
    return I_val, D_val, q


def solve_rd_at_D(C, p, D_target, q_init=None):
    lo, hi = 0.2 / D_target, 1.4 / D_target
    q0 = p.copy() if q_init is None else q_init.copy()
    for _ in range(30):
        lm = 0.5 * (lo + hi)
        _, Dv, _ = blahut_arimoto_fast(C, p, lm, max_iter=2500, tol=1e-10, q_init=q0)
        if Dv > D_target:
            lo = lm
        else:
            hi = lm
    lam_opt = 0.5 * (lo + hi)
    R_rd, D_rd, q_rd = blahut_arimoto_fast(C, p, lam_opt, max_iter=35000, tol=1e-13, q_init=q0)
    # Polish lam by 2 secant steps if D_rd drifted slightly under full convergence
    for _ in range(3):
        if abs(D_rd - D_target) / D_target < 1e-7:
            break
        lam_opt *= (D_rd / D_target)
        R_rd, D_rd, q_rd = blahut_arimoto_fast(C, p, lam_opt, max_iter=35000, tol=1e-13, q_init=q0)
    # Exact first-order tangent correction for any 1e-8 residual in D_rd
    R_rd_exact = R_rd - lam_opt * (D_target - D_rd)
    return R_rd_exact, D_target, lam_opt, q_rd


def solve_p0_at_D(C, p, D_target):
    lo, hi = 0.2 / D_target, 1.4 / D_target
    u = v = None
    for _ in range(36):
        lm = 0.5 * (lo + hi)
        K = np.exp(-lm * C)
        _, Dv, _, _, u, v = sinkhorn_fast(K, K * C, p, p, lm, tol=1e-12, u_init=u, v_init=v)
        if Dv > D_target:
            lo = lm
        else:
            hi = lm
    lam_opt = 0.5 * (lo + hi)
    K = np.exp(-lam_opt * C)
    R_0, D_0, _, _, _, _ = sinkhorn_fast(K, K * C, p, p, lam_opt, tol=1e-13, u_init=u, v_init=v)
    return R_0, D_0, lam_opt


def solve_rdp_mirror(x, p, C, lam, nu, q_init=None, u_init=None, v_init=None,
                     max_iter=180, tol=1e-7, sink_tol=1e-11):
    K = np.exp(-lam * C)
    KC = K * C
    q = p.copy() if q_init is None else q_init.copy()
    q = np.maximum(q, 1e-16); q /= np.sum(q)
    u, v = u_init, v_init

    def eval_q(q_val, u_i, v_i):
        I_v, D_v, F_v, gF, u_n, v_n = sinkhorn_fast(
            K, KC, p, q_val, lam, max_iter=1800, tol=sink_tol, u_init=u_i, v_init=v_i
        )
        w2_v, gW, _ = w2_cont_and_grad(x, p, q_val)
        g = gF + nu * gW
        g -= np.dot(q_val, g)
        return F_v + nu * w2_v, g, I_v, D_v, w2_v, u_n, v_n

    obj, g, I_v, D_v, w2_v, u, v = eval_q(q, u, v)
    eta = 0.5
    for _ in range(max_iter):
        if float(np.sum(q * np.abs(g))) < tol:
            break
        step = min(eta, 2.0 / max(np.max(np.abs(g)), 1e-15))
        accepted = False
        for _ in range(15):
            lq = np.log(np.maximum(q, 1e-300)) - step * g
            lq -= np.max(lq)
            q_new = np.maximum(np.exp(lq), 1e-16); q_new /= np.sum(q_new)
            obj_new, g_new, I_n, D_n, w2_n, u_n, v_n = eval_q(q_new, u, v)
            if obj_new <= obj + 1e-4 * float(np.dot(g, q_new - q)) + 1e-13:
                accepted = True
                break
            step *= 0.4
        if not accepted:
            break
        sv = q_new - q; yv = g_new - g
        sy = float(np.dot(sv, yv))
        sl = float(np.dot(sv, np.log(np.maximum(q_new, 1e-300) / np.maximum(q, 1e-300))))
        eta = np.clip(sl / sy, 1e-3, 10.0) if (sy > 1e-16 and sl > 1e-16) else min(step * 1.5, 2.0)
        q, obj, g, I_v, D_v, w2_v, u, v = q_new, obj_new, g_new, I_n, D_n, w2_n, u_n, v_n
    return I_v, D_v, w2_v, q, u, v, float(np.sum(q * np.abs(g)))


# ---------------------------------------------------------------------------
# Experiment 1: Five diverse 1-D unit-variance sources at P = 0
# ---------------------------------------------------------------------------

def make_sources_p0():
    # Fine grids (N=601) for clean convergence down to D=0.0125
    sources = []

    x_g = np.linspace(-7.5, 7.5, 601)
    p_g = np.exp(-0.5 * x_g ** 2); p_g /= p_g.sum()
    sources.append(("Gaussian", x_g, p_g, 1.0))

    x_l = np.linspace(-8.5, 8.5, 601)
    s_l = np.sqrt(3.0) / np.pi
    p_l = 1.0 / (4.0 * s_l * np.cosh(x_l / (2.0 * s_l)) ** 2); p_l /= p_l.sum()
    sources.append(("Logistic", x_l, p_l, float(np.pi ** 2 / 9.0)))

    # Bimodal Gaussian Mixture: 0.5*N(-0.8, 0.36) + 0.5*N(+0.8, 0.36) (unit var, non-log-concave!)
    mu_bm = 0.8; v_bm = 1.0 - mu_bm ** 2
    x_bm = np.linspace(-6.0, 6.0, 601)
    g1 = np.exp(-0.5 * (x_bm + mu_bm) ** 2 / v_bm) / np.sqrt(2 * np.pi * v_bm)
    g2 = np.exp(-0.5 * (x_bm - mu_bm) ** 2 / v_bm) / np.sqrt(2 * np.pi * v_bm)
    p_bm_dens = 0.5 * (g1 + g2)
    dp_bm_dens = 0.5 * (-(x_bm + mu_bm) / v_bm * g1 - (x_bm - mu_bm) / v_bm * g2)
    dx_bm = x_bm[1] - x_bm[0]
    J_bm = float(np.sum((dp_bm_dens ** 2 / np.maximum(p_bm_dens, 1e-300)) * dx_bm))
    p_bm = p_bm_dens / p_bm_dens.sum()
    sources.append(("Bimodal GM", x_bm, p_bm, J_bm))

    x_gam = np.linspace(0.01, 10.01, 601)
    p_gam = (8.0 / 3.0) * (x_gam ** 3) * np.exp(-2.0 * x_gam); p_gam /= p_gam.sum()
    sources.append(("Gamma(k=4)", x_gam, p_gam, 2.0))

    x_lap = np.linspace(-9.0, 9.0, 601)
    p_lap = np.exp(-np.sqrt(2.0) * np.abs(x_lap)); p_lap /= p_lap.sum()
    sources.append(("Laplace", x_lap, p_lap, 2.0))

    return sources


def main():
    t_start = time.time()
    all_results = {}

    # === Part A: P = 0 across 5 unit-variance 1-D sources ===
    print("=== PART A: Perfect Perception (P = 0) across 5 Unit-Variance 1-D Sources ===", flush=True)
    D_list_p0 = [0.2, 0.1, 0.05, 0.025, 0.0125]
    p0_results = {}
    for name, x, p, J_true in make_sources_p0():
        C = (x[:, None] - x[None, :]) ** 2
        rows = []
        for D_t in D_list_p0:
            R_rd, D_rd, lam_rd, _ = solve_rd_at_D(C, p, D_t)
            R_0, D_0, _ = solve_p0_at_D(C, p, D_t)
            dR = R_0 - R_rd
            slope = (8.0 / D_t) * dR
            rows.append({
                "D": D_t, "R_rd": R_rd, "R_0": R_0, "dR": dR,
                "slope": slope, "rel_err": (slope - J_true) / J_true,
            })
        p0_results[name] = {"J": J_true, "rows": rows}
        slopes_str = ", ".join(f"{r['slope']:.4f}" for r in rows)
        print(f"  {name:12s} (J={J_true:.5f}): (8/D)dR = [{slopes_str}]  (D=0.0125 err={rows[-1]['rel_err']:+.2%})", flush=True)
    all_results["p0_five_sources"] = p0_results

    # === Part B: Intermediate perception alpha_crit in [0, 1] on Logistic & Skewed Gamma(k=4) ===
    print("\n=== PART B: Intermediate Perception & Barycenter Localization (N=361) ===", flush=True)
    inter_results = {}
    snapshot_gamma = None

    configs = [
        ("Logistic", np.linspace(-8.0, 8.0, 361),
         lambda x: 1.0 / np.cosh(x * np.pi / (2 * np.sqrt(3.0))) ** 2, float(np.pi ** 2 / 9.0)),
        ("Gamma(k=4)", np.linspace(0.014, 10.014, 361),
         lambda x: (x ** 3) * np.exp(-2.0 * x), 2.0),
    ]
    for name, x, fn, J_true in configs:
        p = fn(x); p /= np.sum(p)
        C = (x[:, None] - x[None, :]) ** 2
        inter_results[name] = {"J": J_true, "by_D": {}}
        for D_t in [0.1, 0.05, 0.025]:
            P_crit = (D_t ** 2 / 4.0) * J_true
            R_rd, D_rd, lam_rd, q_rd = solve_rd_at_D(C, p, D_t)
            R_0, D_0, _ = solve_p0_at_D(C, p, D_t)
            P_max_rd = w2_cont_exact(x, p, q_rd)
            tau_eff = D_t + (D_t ** 2) * J_true
            q_mmse = forward_mmse_marginal(x, p, tau_eff)
            w2_mmse = w2_cont_exact(x, p, q_mmse)

            rows = [{
                "a_crit": 0.0, "slope": (8.0 / D_t) * (R_0 - R_rd),
                "pred": J_true, "rel_err": ((8.0 / D_t) * (R_0 - R_rd) - J_true) / J_true,
                "w2_mmse_rel": 0.0, "w2_rd_rel": 0.0, "kkt": 0.0,
            }]
            for a_t in [0.25, 0.5, 0.75, 1.0]:
                P_target = (a_t ** 2) * P_crit
                q_cur = mccann_barycenter_exact(x, p, q_mmse, min(a_t, 1.0))
                q_cur = np.maximum(q_cur, 1e-14); q_cur /= np.sum(q_cur)
                lam_c = lam_rd
                nu_c = (1.0 - a_t) / (2.0 * a_t * D_t) if a_t < 0.99 else 0.05 / D_t
                uc = vc = None
                for _ in range(12):
                    I_v, D_v, P_v, q_cur, uc, vc, kkt_v = solve_rdp_mirror(
                        x, p, C, lam_c, nu_c, q_init=q_cur, u_init=uc, v_init=vc,
                        max_iter=70, tol=3e-6, sink_tol=1e-10
                    )
                    if abs(D_v - D_t) / D_t < 3e-5 and abs(P_v - P_target) / P_target < 5e-4:
                        break
                    lam_c *= (D_v / D_t)
                    a_v = np.sqrt(max(P_v, 1e-20) / P_crit)
                    nu_c *= np.clip((a_v / a_t) ** 2.2, 0.3, 3.3)
                I_v, D_v, P_v, q_cur, uc, vc, kkt_v = solve_rdp_mirror(
                    x, p, C, lam_c, nu_c, q_init=q_cur, u_init=uc, v_init=vc,
                    max_iter=200, tol=1e-7, sink_tol=1e-12
                )
                a_act = float(np.sqrt(max(P_v, 0.0) / P_crit))
                R_rd_v, D_rd_v, _ = blahut_arimoto_fast(C, p, lam_rd * (D_rd / D_v), tol=1e-13, q_init=q_rd)
                R_rd_exact = R_rd_v - lam_rd * (D_v - D_rd_v)
                dR = max(I_v - R_rd_exact, 0.0)
                slope = (8.0 / D_v) * dR
                pred = J_true * max(1.0 - a_act, 0.0) ** 2

                q_bary_mmse = mccann_barycenter_exact(x, p, q_mmse, min(a_act, 1.0))
                w2_to_mmse = w2_cont_exact(x, q_bary_mmse, q_cur)
                a_rd = min(np.sqrt(max(P_v, 0.0) / P_max_rd), 1.0)
                q_bary_rd = mccann_barycenter_exact(x, p, q_rd, a_rd)
                w2_to_rd = w2_cont_exact(x, q_bary_rd, q_cur)

                rows.append({
                    "a_crit": a_act, "slope": float(slope), "pred": float(pred),
                    "rel_err": float((slope - pred) / pred) if pred > 1e-6 else None,
                    "w2_mmse_rel": float(np.sqrt(w2_to_mmse / P_crit)),
                    "w2_rd_rel": float(np.sqrt(w2_to_rd / P_crit)),
                    "kkt": float(kkt_v),
                })
                if name == "Gamma(k=4)" and abs(D_t - 0.05) < 1e-9 and abs(a_t - 0.5) < 1e-9:
                    snapshot_gamma = {
                        "x": x.copy(), "p": p.copy(), "q_rd": q_rd.copy(),
                        "q_mmse": q_mmse.copy(), "q_opt": q_cur.copy(),
                        "q_bary_mmse": q_bary_mmse.copy(), "q_bary_rd": q_bary_rd.copy(),
                    }
            inter_results[name]["by_D"][str(D_t)] = {
                "P_crit": P_crit, "P_max_rd": P_max_rd, "w2_mmse": w2_mmse,
                "ratio_rd": P_max_rd / P_crit, "ratio_mmse": w2_mmse / P_crit,
                "rows": rows,
            }
            print(f"  {name:10s} D={D_t:.3f}: W2_rd/P_crit={P_max_rd/P_crit:.3f}, W2_mmse/P_crit={w2_mmse/P_crit:.3f} | "
                  f"a=0.5: slope={rows[2]['slope']:.4f} (pred={rows[2]['pred']:.4f}), "
                  f"err_MMSE={rows[2]['w2_mmse_rel']:.4f}, err_RD={rows[2]['w2_rd_rel']:.4f}", flush=True)
    all_results["intermediate_1d"] = inter_results

    # === Part C: 2-D Anisotropic Product Source: Logistic x Gamma(k=4) ===
    print("\n=== PART C: 2-D Anisotropic Product Source (Logistic x Gamma(k=4)) ===", flush=True)
    x_l = np.linspace(-8.0, 8.0, 361)
    p_l = 1.0 / np.cosh(x_l * np.pi / (2 * np.sqrt(3.0))) ** 2; p_l /= p_l.sum()
    x_g = np.linspace(0.014, 10.014, 361)
    p_g = (x_g ** 3) * np.exp(-2.0 * x_g); p_g /= p_g.sum()
    C_l = (x_l[:, None] - x_l[None, :]) ** 2
    C_g = (x_g[:, None] - x_g[None, :]) ** 2
    J_1 = float(np.pi ** 2 / 9.0); J_2 = 2.0; J_2d = J_1 + J_2
    res_2d = {}
    for D_tot in [0.2, 0.1, 0.05]:
        P_crit_2d = (D_tot ** 2 / 16.0) * J_2d
        # Common lambda for 2-D RD
        lo, hi = 0.5 / D_tot, 2.5 / D_tot
        ql, qg = p_l.copy(), p_g.copy()
        for _ in range(32):
            lm = 0.5 * (lo + hi)
            _, D1, ql = blahut_arimoto_fast(C_l, p_l, lm, tol=1e-12, q_init=ql)
            _, D2, qg = blahut_arimoto_fast(C_g, p_g, lm, tol=1e-12, q_init=qg)
            if D1 + D2 > D_tot: lo = lm
            else: hi = lm
        lam_rd = 0.5 * (lo + hi)
        R1_rd, D1_rd, ql = blahut_arimoto_fast(C_l, p_l, lam_rd, tol=1e-13, q_init=ql)
        R2_rd, D2_rd, qg = blahut_arimoto_fast(C_g, p_g, lam_rd, tol=1e-13, q_init=qg)
        R_rd_2d = R1_rd + R2_rd

        # Common lambda for 2-D P = 0
        lo, hi = 0.5 / D_tot, 2.5 / D_tot
        u1 = v1 = u2 = v2 = None
        for _ in range(32):
            lm = 0.5 * (lo + hi)
            K1 = np.exp(-lm * C_l); K2 = np.exp(-lm * C_g)
            _, D1, _, _, u1, v1 = sinkhorn_fast(K1, K1 * C_l, p_l, p_l, lm, tol=1e-12, u_init=u1, v_init=v1)
            _, D2, _, _, u2, v2 = sinkhorn_fast(K2, K2 * C_g, p_g, p_g, lm, tol=1e-12, u_init=u2, v_init=v2)
            if D1 + D2 > D_tot: lo = lm
            else: hi = lm
        lm = 0.5 * (lo + hi)
        K1 = np.exp(-lm * C_l); K2 = np.exp(-lm * C_g)
        R1_0, _, _, _, _, _ = sinkhorn_fast(K1, K1 * C_l, p_l, p_l, lm, tol=1e-13, u_init=u1, v_init=v1)
        R2_0, _, _, _, _, _ = sinkhorn_fast(K2, K2 * C_g, p_g, p_g, lm, tol=1e-13, u_init=u2, v_init=v2)
        slope_0 = (16.0 / D_tot) * ((R1_0 + R2_0) - R_rd_2d)

        # Intermediate alpha_crit in {0.25, 0.5, 0.75}
        rows_2d = [{"a_crit": 0.0, "slope": float(slope_0), "pred": J_2d, "a1_crit": 0.0, "a2_crit": 0.0}]
        q1_mmse = forward_mmse_marginal(x_l, p_l, D_tot / 2.0 + (D_tot / 2.0) ** 2 * J_1)
        q2_mmse = forward_mmse_marginal(x_g, p_g, D_tot / 2.0 + (D_tot / 2.0) ** 2 * J_2)
        for a_t in [0.25, 0.5, 0.75]:
            P_target = (a_t ** 2) * P_crit_2d
            lam_c = lam_rd
            nu_c = (1.0 - a_t) / (2.0 * a_t * (D_tot / 2.0))
            ql_c = mccann_barycenter_exact(x_l, p_l, q1_mmse, a_t)
            qg_c = mccann_barycenter_exact(x_g, p_g, q2_mmse, a_t)
            u1 = v1 = u2 = v2 = None
            for _ in range(10):
                I1, D1, P1, ql_c, u1, v1, _ = solve_rdp_mirror(x_l, p_l, C_l, lam_c, nu_c, q_init=ql_c, u_init=u1, v_init=v1, max_iter=60, tol=5e-6)
                I2, D2, P2, qg_c, u2, v2, _ = solve_rdp_mirror(x_g, p_g, C_g, lam_c, nu_c, q_init=qg_c, u_init=u2, v_init=v2, max_iter=60, tol=5e-6)
                D_v = D1 + D2; P_v = P1 + P2
                if abs(D_v - D_tot) / D_tot < 5e-5 and abs(P_v - P_target) / P_target < 5e-4:
                    break
                lam_c *= (D_v / D_tot)
                a_v = np.sqrt(max(P_v, 1e-20) / P_crit_2d)
                nu_c *= np.clip((a_v / a_t) ** 2.2, 0.3, 3.3)
            I1, D1, P1, ql_c, u1, v1, _ = solve_rdp_mirror(x_l, p_l, C_l, lam_c, nu_c, q_init=ql_c, u_init=u1, v_init=v1, max_iter=150, tol=1e-7, sink_tol=1e-12)
            I2, D2, P2, qg_c, u2, v2, _ = solve_rdp_mirror(x_g, p_g, C_g, lam_c, nu_c, q_init=qg_c, u_init=u2, v_init=v2, max_iter=150, tol=1e-7, sink_tol=1e-12)
            D_v = D1 + D2; P_v = P1 + P2
            a_act = float(np.sqrt(P_v / P_crit_2d))
            a1_c = float(2.0 * np.sqrt(P1) / (D1 * np.sqrt(J_1)))
            a2_c = float(2.0 * np.sqrt(P2) / (D2 * np.sqrt(J_2)))
            R_rd_corr = R_rd_2d - lam_rd * (D_v - (D1_rd + D2_rd))
            slope_a = (16.0 / D_v) * ((I1 + I2) - R_rd_corr)
            pred_a = J_2d * max(1.0 - a_act, 0.0) ** 2
            rows_2d.append({
                "a_crit": a_act, "slope": float(slope_a), "pred": float(pred_a),
                "rel_err": float((slope_a - pred_a) / pred_a),
                "a1_crit": a1_c, "a2_crit": a2_c,
            })
        res_2d[str(D_tot)] = rows_2d
        print(f"  2D D={D_tot:.3f}: P=0 slope={slope_0:.4f} (pred={J_2d:.4f}, err={(slope_0-J_2d)/J_2d:+.2%}) | "
              f"a=0.5: slope={rows_2d[2]['slope']:.4f} (pred={rows_2d[2]['pred']:.4f}), a1_c={rows_2d[2]['a1_crit']:.3f}, a2_c={rows_2d[2]['a2_crit']:.3f}", flush=True)
    all_results["aniso_2d"] = res_2d

    # === Part D: Test global curvature cap conjecture on Logistic (L = pi^2 / 6) ===
    print("\n=== PART D: Global Curvature Cap Check on Logistic (L = pi^2/6) ===", flush=True)
    L_log = float(np.pi ** 2 / 6.0)
    cap_rows = []
    for D_t in [0.025, 0.05, 0.1, 0.2, 0.4, 0.6, 0.8]:
        R_rd, _, _, _ = solve_rd_at_D(C_l, p_l, D_t)
        R_0, _, _ = solve_p0_at_D(C_l, p_l, D_t)
        dR = R_0 - R_rd
        cap = -0.5 * np.log(1.0 - L_log * D_t / 4.0)
        cap_rows.append({"D": D_t, "dR": float(dR), "cap": float(cap), "ratio": float(dR / cap)})
        print(f"  Logistic D={D_t:.3f}: dR(D,0)={dR:.6f} <= cap={cap:.6f} (ratio={dR/cap:.4f})", flush=True)
    all_results["curvature_cap_logistic"] = cap_rows

    # Save JSON
    json_path = os.path.join(SCRIPT_DIR, "results.json")
    with open(json_path, "w") as f:
        json.dump(all_results, f, indent=2)
    print(f"\nSaved numerical results to {json_path} (total elapsed: {time.time()-t_start:.1f}s)", flush=True)

    # -----------------------------------------------------------------------
    # Generate publication-grade IEEE T-IT figures
    # -----------------------------------------------------------------------
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.5,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "lines.linewidth": 1.6,
        "lines.markersize": 5.2,
    })

    # Figure 1: Universal Law (Left: P=0 across 5 sources; Right: Universal collapse vs alpha_crit)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.85), dpi=300)

    styles = {
        "Gaussian": ("#1f77b4", "o", "-"),
        "Logistic": ("#2ca02c", "s", "-"),
        "Bimodal GM": ("#9467bd", "^", "-"),
        "Gamma(k=4)": ("#d62728", "D", "-"),
        "Laplace": ("#ff7f0e", "v", "--"),
    }
    for name, (col, mk, ls) in styles.items():
        data = p0_results[name]
        Ds = [r["D"] for r in data["rows"]]
        slopes = [r["slope"] for r in data["rows"]]
        J_val = data["J"]
        ax1.plot(Ds, slopes, marker=mk, linestyle=ls, color=col, label=f"{name} ($J={J_val:.2f}$)")
        ax1.axhline(J_val, color=col, linestyle=":", linewidth=0.9, alpha=0.65)

    ax1.set_xscale("log")
    ax1.set_xticks(D_list_p0)
    ax1.set_xticklabels([str(d) for d in D_list_p0])
    ax1.xaxis.set_minor_formatter(matplotlib.ticker.NullFormatter())
    ax1.invert_xaxis()
    ax1.set_xlabel("Squared-error distortion $D$ (decreasing $\\rightarrow$)")
    ax1.set_ylabel(r"Normalized overhead $\frac{8}{D}\,\Delta R_{P_X}(D, 0)$")
    ax1.set_title("(a) Convergence to $J(X)$ & Gaussian minimality")
    ax1.set_ylim(0.90, 2.48)
    ax1.grid(True, which="both", alpha=0.25)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94, ncol=2, fontsize=7.8)

    # Right panel: Normalized collapse onto (1 - alpha_crit)_+^2
    a_curve = np.linspace(0.0, 1.15, 250)
    ax2.plot(a_curve, np.maximum(1.0 - a_curve, 0.0) ** 2, "k-", linewidth=2.1,
             label=r"Universal law $(1 - \alpha_{\mathrm{crit}})_+^2$", zorder=2)

    # Gaussian exact at D=0.025
    a_g = np.array([0.0, 0.25, 0.5, 0.75, 1.0])
    D_g = 0.025
    P_g = (a_g ** 2) * (D_g ** 2 / 4.0)
    # Exact Gaussian R(D, P) formula: sigma_hat = max(1 - sqrt(P), sqrt(1 - D))
    sig_h = np.maximum(1.0 - np.sqrt(P_g), np.sqrt(1.0 - D_g))
    rho = (1.0 + sig_h ** 2 - D_g) / (2.0 * sig_h)
    dR_g = -0.5 * np.log(1.0 - rho ** 2) - 0.5 * np.log(1.0 / D_g)
    ax2.plot(a_g, (8.0 / D_g) * dR_g, "o", color="#1f77b4", markersize=6, label="Gaussian ($D=0.025$)", zorder=4)

    # Logistic at D=0.025
    rows_l = inter_results["Logistic"]["by_D"]["0.025"]["rows"]
    ax2.plot([r["a_crit"] for r in rows_l], [r["slope"] / inter_results["Logistic"]["J"] for r in rows_l],
             "s", color="#2ca02c", markersize=5.8, label="Logistic ($D=0.025$)", zorder=5)

    # Gamma(k=4) at D=0.025
    rows_gm = inter_results["Gamma(k=4)"]["by_D"]["0.025"]["rows"]
    ax2.plot([r["a_crit"] for r in rows_gm], [r["slope"] / 2.0 for r in rows_gm],
             "D", color="#d62728", markersize=5.4, label=r"Gamma($k=4$) ($D=0.025$)", zorder=5)

    # 2D Anisotropic Logistic x Gamma(k=4) at D=0.05
    rows_2 = res_2d["0.05"]
    ax2.plot([r["a_crit"] for r in rows_2], [r["slope"] / J_2d for r in rows_2],
             "^", color="#9467bd", markersize=6.2, label=r"2D Log.$\times$Gam. ($D=0.05$)", zorder=6)

    ax2.set_xlabel(r"Normalized perception budget $\alpha_{\mathrm{crit}} = 2d\sqrt{P}/(D\sqrt{J(X)})$")
    ax2.set_ylabel(r"Normalized overhead $\frac{8d}{D\,J(X)}\,\Delta R_{P_X}(D, P)$")
    ax2.set_title("(b) Universal quadratic collapse across $d$ and $P$")
    ax2.set_xlim(-0.04, 1.12)
    ax2.set_ylim(-0.04, 1.08)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout(pad=1.2)
    fig1_path = os.path.join(PAPER_DIR, "fig_universal_law.pdf")
    fig.savefig(fig1_path, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {fig1_path}", flush=True)

    # Figure 2: Fix-Rose discreteness & Smooth MMSE barycenter vs Naive RD barycenter on Gamma(k=4)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.85), dpi=300)

    x_s = snapshot_gamma["x"]
    dx_s = x_s[1] - x_s[0]
    mask = x_s <= 4.8
    ax1.plot(x_s[mask], snapshot_gamma["p"][mask] / dx_s, "k--", linewidth=1.4, label=r"Source $p_X$ (Gamma, $k=4$)")
    ax1.plot(x_s[mask], snapshot_gamma["q_rd"][mask] / dx_s, color="#ff7f0e", alpha=0.82, linewidth=1.1,
             label="Unconstrained $q_{\\mathrm{RD}}$ (Fix\u2013Rose)")
    ax1.plot(x_s[mask], snapshot_gamma["q_opt"][mask] / dx_s, color="#1f77b4", linewidth=2.0,
             label=r"Optimal RDP $q^*$ ($\alpha_{\mathrm{crit}}=0.5$)")
    ax1.plot(x_s[mask], snapshot_gamma["q_bary_mmse"][mask] / dx_s, ":", color="#d62728", linewidth=2.0,
             label=r"Smooth MMSE barycenter $\tilde{\mu}_{0.5}$")
    ax1.set_xlabel("$x$")
    ax1.set_ylabel("Density")
    ax1.set_title("(a) Fix\u2013Rose spikes vs. smooth RDP marginal ($D=0.05$)")
    ax1.set_xlim(0.0, 4.8)
    ax1.set_ylim(0.0, 1.35)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Right panel: Relative W2 error vs D on Gamma(k=4) for alpha=0.25, 0.5, 0.75
    Ds_g = [0.1, 0.05, 0.025]
    a_styles = [(1, 0.25, "#2ca02c", "o"), (2, 0.50, "#1f77b4", "s"), (3, 0.75, "#d62728", "D")]
    for idx_r, a_val, col, mk in a_styles:
        e_mmse = [inter_results["Gamma(k=4)"]["by_D"][str(d)]["rows"][idx_r]["w2_mmse_rel"] for d in Ds_g]
        e_rd = [inter_results["Gamma(k=4)"]["by_D"][str(d)]["rows"][idx_r]["w2_rd_rel"] for d in Ds_g]
        ax2.plot(Ds_g, e_mmse, marker=mk, linestyle="-", color=col,
                 label=rf"Smooth $\tilde{{\mu}}_{{{a_val:.2f}}}$ ($\alpha={a_val:.2f}$)")
        ax2.plot(Ds_g, e_rd, marker=mk, linestyle="--", color=col, alpha=0.65,
                 label=rf"Naive RD $\mu_{{{a_val:.2f}}}^{{\mathrm{{RD}}}}$ ($\alpha={a_val:.2f}$)")

    ax2.set_xscale("log")
    ax2.set_xticks(Ds_g)
    ax2.set_xticklabels([str(d) for d in Ds_g])
    ax2.xaxis.set_minor_formatter(matplotlib.ticker.NullFormatter())
    ax2.invert_xaxis()
    ax2.set_xlabel("Squared-error distortion $D$ (decreasing $\\rightarrow$)")
    ax2.set_ylabel(r"Relative error $W_2(q^*, \mu) / \sqrt{P_{\mathrm{crit}}(D)}$")
    ax2.set_title(r"(b) Barycenter localization on skewed Gamma($k=4$)")
    ax2.set_ylim(0.0, 0.92)
    ax2.grid(True, which="both", alpha=0.25)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94, ncol=2, fontsize=7.6)

    fig.tight_layout(pad=1.2)
    fig2_path = os.path.join(PAPER_DIR, "fig_fix_rose_barycenter.pdf")
    fig.savefig(fig2_path, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {fig2_path}", flush=True)


if __name__ == "__main__":
    main()
