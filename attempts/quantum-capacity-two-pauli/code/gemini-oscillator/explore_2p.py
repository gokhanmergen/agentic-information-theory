#!/usr/bin/env python3
"""Systematic exploration & continuation of mod-m rotation-symmetric bosonic codes
(m = 2, 3, 4, 5, 6, 7; ranks R = 2, 3, 4, 5, 6; real & complex) on the two-Pauli
bosonic limit Phi_p = Amp_{(1-p)/(1-2p)} o Loss_{1-p}.
"""

import json
import sys
import time
from math import sqrt
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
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


def run_family(name, mod_m, residues, p_schedule, M=100, K=170, mean_n_init=12.0,
               c_init=None, maxiter=1500, out_dir=None):
    print(f"\n=== FAMILY: {name} (mod={mod_m}, res={residues}, M={M}, K={K}) ===", flush=True)
    if c_init is None:
        # Start with slightly asymmetric weights + small random perturbation to break symmetry
        rng = np.random.default_rng(1234 + mod_m * 17 + len(residues))
        R = len(residues)
        ws = np.linspace(1.0, 0.7, R)
        ws /= ws.sum()
        c_curr = fb.make_squeezed_mod_init(M, mod_m, residues, mean_n=mean_n_init, squeeze_r=0.3, weights=ws)
        # Add mild oscillation/perturbation so L-BFGS can discover oscillating lobes!
        for i in range(R):
            c_curr[i] = c_curr[i] + 0.05 * rng.standard_normal(len(c_curr[i])) * np.exp(-0.5 * ((ev_idx := np.arange(residues[i], M + 1, mod_m)) - mean_n_init) ** 2 / (2 * mean_n_init))
    else:
        c_curr = c_init

    best_p = None
    best_c = None
    for p in p_schedule:
        t0 = time.time()
        ev = fb.ModCodeEvaluator(*fb.two_pauli_params(p), M=M, K=K, mod_m=mod_m, residues=residues, is_real=True, include_erasure=True)
        # Adaptive scale based on initial Ic magnitude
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
    out_dir = Path(__file__).resolve().parent / "states_2p"
    out_dir.mkdir(exist_ok=True)

    # 1. First, push the mod-3 R=2 family with scaled L-BFGS & higher M!
    d = json.load(open("attempts/quantum-capacity-two-pauli/code/oscillator-cert/p513_2000.json"))
    A = np.array([[re + 1j * im for re, im in row] for row in d["amplitudes"]], dtype=complex)
    A /= np.linalg.norm(A)
    _, s, Vh = np.linalg.svd(A, full_matrices=False)
    v0, v1 = Vh[0], Vh[1]
    phi_step = np.angle(v0[16] / v0[13]) / 3.0
    n_arr = np.arange(len(v0))
    v0r = v0 * np.exp(-1j * phi_step * n_arr); v0r *= np.exp(-1j * np.angle(v0r[16]))
    v1r = v1 * np.exp(-1j * phi_step * n_arr); v1r *= np.exp(-1j * np.angle(v1r[15]))
    M0, K0 = 120, 200
    c0 = np.zeros(len(np.arange(0, M0 + 1, 3))); c0[:len(v1r[0::3])] = s[1] * v1r[0::3].real
    c1 = np.zeros(len(np.arange(1, M0 + 1, 3))); c1[:len(v0r[1::3])] = s[0] * v0r[1::3].real

    run_family(
        "mod3_R2_from513", 3, [0, 1],
        [0.2565, 0.2570, 0.2575, 0.2580, 0.2585, 0.2590, 0.2595, 0.2600, 0.2610],
        M=M0, K=K0, c_init=[c0, c1], maxiter=2500, out_dir=out_dir,
    )

    # 2. Sweep diverse mod-m & rank-R families starting from p=0.238!
    p_sched = [0.238, 0.244, 0.248, 0.251, 0.253, 0.255, 0.2565, 0.2575, 0.2585, 0.2595, 0.2605, 0.262, 0.264]
    families = [
        ("mod2_R2_01", 2, [0, 1]),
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
        ("mod6_R2_15", 6, [1, 5]),
        ("mod6_R3_024", 6, [0, 2, 4]),
    ]
    for fname, m, res_list in families:
        run_family(fname, m, res_list, p_sched, M=100, K=170, mean_n_init=12.0, maxiter=1200, out_dir=out_dir)
