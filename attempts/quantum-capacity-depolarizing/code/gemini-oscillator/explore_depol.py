#!/usr/bin/env python3
"""Systematic exploration & continuation of mod-m rotation-symmetric bosonic codes
(m = 2, 3, 4, 5, 6; ranks R = 2, 3, 4) on the depolarizing bosonic limit
Psi_p = Amp_{(1+eta)/(2eta)} o Loss_{2eta^2/(1+eta)}, eta = 1 - 4p/3.
"""

import json
import sys
import time
from math import sqrt
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "attempts/quantum-capacity-two-pauli/code/gemini-oscillator"))
import fast_bosonic as fb


def opt_scaled(ev, c_init, maxiter=2000, scale=1e4, gtol=1e-12):
    x0 = ev.pack(c_init)
    best = {"Ic": -1e9, "x": x0.copy(), "pe": 1.0}

    def obj(x):
        c_list = ev.unpack(x)
        Ic, pe, g_list = ev.eval_and_grad(c_list, need_grad=True)
        if Ic > best["Ic"]:
            best["Ic"] = Ic
            best["x"] = x.copy()
            best["pe"] = pe
        g_flat = ev.pack(g_list)
        return -scale * Ic, -2.0 * scale * g_flat

    res = minimize(
        obj, x0, jac=True, method="L-BFGS-B",
        options={"maxiter": maxiter, "gtol": gtol, "ftol": 1e-16},
    )
    c_best = ev.unpack(best["x"])
    nrm = sqrt(sum(float(np.vdot(c, c).real) for c in c_best))
    c_best = [c / nrm for c in c_best]
    return best["Ic"], best["pe"], c_best, res


def code_stats(ev, c_list):
    ws = [float(np.vdot(c, c).real) for c in c_list]
    tot = sum(ws)
    nbar = sum(float(np.sum(ev.in_idx[i] * np.abs(c_list[i]) ** 2)) for i in range(ev.R)) / tot
    tail = sum(float(np.sum(np.abs(c_list[i][-3:]) ** 2)) for i in range(ev.R)) / tot
    return nbar, [round(w / tot, 4) for w in ws], tail


def run_family(name, mod_m, residues, p_schedule, M=160, K=230, mean_n_init=25.0,
               c_init=None, maxiter=1500, out_dir=None):
    print(f"\n=== DEPOL FAMILY: {name} (mod={mod_m}, res={residues}, M={M}, K={K}) ===", flush=True)
    if c_init is None:
        rng = np.random.default_rng(5678 + mod_m * 31 + len(residues))
        R = len(residues)
        ws = np.linspace(1.0, 0.7, R)
        ws /= ws.sum()
        c_curr = fb.make_squeezed_mod_init(M, mod_m, residues, mean_n=mean_n_init, squeeze_r=0.4, weights=ws)
        for i in range(R):
            idx = np.arange(residues[i], M + 1, mod_m)
            c_curr[i] = c_curr[i] + 0.08 * rng.standard_normal(len(c_curr[i])) * np.exp(-0.5 * (idx - mean_n_init) ** 2 / (2 * mean_n_init))
    else:
        c_curr = c_init

    best_p = None
    best_c = None
    for p in p_schedule:
        t0 = time.time()
        ev = fb.ModCodeEvaluator(*fb.depol_params(p), M=M, K=K, mod_m=mod_m, residues=residues, is_real=True, include_erasure=True)
        Ic0, _, _ = ev.eval_and_grad(c_curr, need_grad=False)
        scale = 1.0 / max(abs(Ic0), 1e-6)
        scale = min(max(scale, 1e2), 1e6)
        Ic, pe, c_curr, res = opt_scaled(ev, c_curr, maxiter=maxiter, scale=scale)
        nbar, ws, tail = code_stats(ev, c_curr)
        dt = time.time() - t0
        print(f"  p={p:.5f}: Ic={Ic:+.6e}, pe={pe:.2e}, nit={res.nit:4d}, nbar={nbar:5.2f}, w={ws}, tail={tail:.2e} ({dt:.1f}s)", flush=True)
        if Ic > 1e-11:
            best_p = p
            best_c = [c.copy() for c in c_curr]
            if out_dir is not None:
                np.save(out_dir / f"{name}_M{M}_p{p:.5f}.npy", ev.to_full_psi(c_curr))
        else:
            print(f"  -> stopped (Ic <= 0) at p={p:.5f}", flush=True)
            break
    return best_p, best_c


if __name__ == "__main__":
    out_dir = Path(__file__).resolve().parent / "states_depol"
    out_dir.mkdir(exist_ok=True)

    # 1. Warm-start mod-3 R=2 from the oscillating 2p_p513 profile (which has sign-flip lobes!)
    # AND from Claude's limdep_M90_p0.19950.npy!
    A_dep = np.load(ROOT / "attempts/quantum-capacity-depolarizing/code/claude-curvature/states/limdep_M90_p0.19950.npy")
    A_dep /= np.linalg.norm(A_dep)
    _, s, Vh = np.linalg.svd(A_dep, full_matrices=False)
    v0, v1 = Vh[0], Vh[1]  # v0 is mod 1, v1 is mod 0
    M0, K0 = 180, 250
    c0 = np.zeros(len(np.arange(0, M0 + 1, 3))); c0[:len(v1[0::3])] = s[1] * v1[0::3].real
    c1 = np.zeros(len(np.arange(1, M0 + 1, 3))); c1[:len(v0[1::3])] = s[0] * v0[1::3].real
    # Add small oscillating perturbation to break out of positive-only lobe if better
    run_family(
        "mod3_R2_fromM90", 3, [0, 1],
        [0.1995, 0.2000, 0.2005, 0.2010, 0.2015, 0.2020, 0.2025, 0.2030, 0.2035, 0.2040, 0.2050],
        M=M0, K=K0, c_init=[c0, c1], maxiter=2000, out_dir=out_dir,
    )

    # 2. Sweep diverse mod-m & rank-R families starting from p=0.186!
    p_sched = [0.186, 0.192, 0.196, 0.198, 0.200, 0.201, 0.202, 0.203, 0.204, 0.205, 0.206, 0.208, 0.210, 0.212]
    families = [
        ("mod2_R2_01", 2, [0, 1]),
        ("mod3_R2_osc", 3, [0, 1]),
        ("mod3_R3_012", 3, [0, 1, 2]),
        ("mod4_R2_02", 4, [0, 2]),
        ("mod4_R2_01", 4, [0, 1]),
        ("mod4_R3_012", 4, [0, 1, 2]),
        ("mod4_R4_0123", 4, [0, 1, 2, 3]),
        ("mod5_R2_01", 5, [0, 1]),
        ("mod5_R2_02", 5, [0, 2]),
        ("mod5_R3_012", 5, [0, 1, 2]),
        ("mod6_R2_03", 6, [0, 3]),
        ("mod6_R2_02", 6, [0, 2]),
        ("mod6_R3_024", 6, [0, 2, 4]),
    ]
    for fname, m, res_list in families:
        run_family(fname, m, res_list, p_sched, M=160, K=230, mean_n_init=28.0, maxiter=1200, out_dir=out_dir)
