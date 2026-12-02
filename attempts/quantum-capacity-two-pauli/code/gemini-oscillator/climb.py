#!/usr/bin/env python3
"""Adaptive high-memory L-BFGS-B climber with automatic restarts and zero-crossing
step control for bosonic codes on both two-Pauli (Phi_p) and depolarizing (Psi_p).
"""

import argparse
import sys
import time
from math import sqrt
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fast_bosonic as fb


def param_fn(channel: str):
    return fb.two_pauli_params if channel == "twopauli" else fb.depol_params


def optimize_deep(ev, c_init, maxiter=800, restarts=2, maxcor=100, method="BFGS", verbose=False):
    """Run BFGS (exact dense Hessian) or L-BFGS-B with restarts."""
    c_curr = [c.copy() for c in c_init]
    best_Ic, best_pe, _ = ev.eval_and_grad(c_curr, need_grad=False)
    best_c = [c.copy() for c in c_curr]

    for r in range(restarts):
        x0 = ev.pack(c_curr)
        scale = min(max(1.0 / max(abs(best_Ic), 1e-12), 1e1), 1e10)
        local_best = {"Ic": best_Ic, "x": x0.copy(), "pe": best_pe}

        def obj(x):
            Ic, pe, g = ev.eval_and_grad(ev.unpack(x), need_grad=True)
            if Ic > local_best["Ic"]:
                local_best["Ic"] = Ic
                local_best["x"] = x.copy()
                local_best["pe"] = pe
            return -scale * Ic, -2.0 * scale * ev.pack(g)

        if method == "BFGS":
            res = minimize(
                obj, x0, jac=True, method="BFGS",
                options={"maxiter": maxiter, "gtol": 1e-9},
            )
        else:
            res = minimize(
                obj, x0, jac=True, method="L-BFGS-B",
                options={"maxiter": maxiter, "maxcor": maxcor, "gtol": 1e-10, "ftol": 1e-14},
            )
        c_new = ev.unpack(local_best["x"])
        nrm = sqrt(sum(float(np.vdot(c, c).real) for c in c_new))
        c_new = [c / nrm for c in c_new]
        gain = local_best["Ic"] - best_Ic
        if local_best["Ic"] > best_Ic:
            best_Ic = local_best["Ic"]
            best_pe = local_best["pe"]
            best_c = c_new
        c_curr = [c.copy() for c in best_c]
        if verbose:
            print(f"    restart {r}: Ic={best_Ic:+.8e} (gain={gain:+.2e}), nit={res.nit}, pe={best_pe:.2e}, msg={str(res.message)[:35]}", flush=True)
        if gain < max(1e-14, 1e-4 * abs(best_Ic)):
            break
    return best_Ic, best_pe, best_c


def find_zero_crossing(channel: str, M: int, K: int, mod_m: int, residues, c_list, p_lo: float, p_hi_cap: float, is_real: bool = True):
    """Quick bracket + bisection to find where fixed state c_list crosses Ic = 0."""
    pfn = param_fn(channel)
    # Probe upward geometrically from p_lo
    dp = 0.0002
    p_hi = min(p_lo + dp, p_hi_cap)
    for _ in range(12):
        ev = fb.ModCodeEvaluator(*pfn(p_hi), M=M, K=K, mod_m=mod_m, residues=residues, is_real=is_real, include_erasure=True)
        Ic, _, _ = ev.eval_and_grad(c_list, need_grad=False)
        if Ic <= 0:
            break
        p_lo = p_hi
        dp *= 2.0
        p_hi = min(p_lo + dp, p_hi_cap)
    else:
        return p_hi

    lo, hi = p_lo, p_hi
    for _ in range(8):
        mid = 0.5 * (lo + hi)
        ev = fb.ModCodeEvaluator(*pfn(mid), M=M, K=K, mod_m=mod_m, residues=residues, is_real=is_real, include_erasure=True)
        Ic, _, _ = ev.eval_and_grad(c_list, need_grad=False)
        if Ic > 0:
            lo = mid
        else:
            hi = mid
    return lo


def climb(channel: str, name: str, mod_m: int, residues, M: int, K: int,
          p_start: float, p_target: float, init_npy: Path, out_dir: Path,
          max_steps: int = 40, maxiter: int = 1200, restarts: int = 3,
          min_dp: float = 0.0001, max_dp: float = 0.0020, frac_step: float = 0.65):
    pfn = param_fn(channel)
    out_dir.mkdir(parents=True, exist_ok=True)
    A = np.load(init_npy)
    ev0 = fb.ModCodeEvaluator(*pfn(p_start), M=M, K=K, mod_m=mod_m, residues=residues, is_real=True, include_erasure=True)
    # Pad or slice A into (R, M+1)
    R = len(residues)
    A_pad = np.zeros((R, M + 1), dtype=np.float64)
    m_copy = min(M + 1, A.shape[1])
    for i in range(R):
        A_pad[i, :m_copy] = A[i, :m_copy].real
    c_curr = ev0.from_full_psi(A_pad)
    nrm = sqrt(sum(float(np.vdot(c, c).real) for c in c_curr))
    c_curr = [c / nrm for c in c_curr]

    p = p_start
    print(f"=== CLIMB {channel} {name} (mod={mod_m}, res={residues}, M={M}, K={K}, p_start={p_start}) ===", flush=True)
    for step in range(max_steps):
        t0 = time.time()
        ev = fb.ModCodeEvaluator(*pfn(p), M=M, K=K, mod_m=mod_m, residues=residues, is_real=True, include_erasure=True)
        Ic0, pe0, _ = ev.eval_and_grad(c_curr, need_grad=False)
        Ic, pe, c_curr = optimize_deep(ev, c_curr, maxiter=maxiter, restarts=restarts, maxcor=100, verbose=False)
        ws = [float(np.vdot(c, c).real) for c in c_curr]
        nbar = sum(float(np.sum(ev.in_idx[i] * c_curr[i] ** 2)) for i in range(R))
        tail = sum(float(np.sum(c_curr[i][-4:] ** 2)) for i in range(R))
        dt = time.time() - t0
        print(f"step {step:2d} | p={p:.6f} | Ic0={Ic0:+.3e} -> Ic={Ic:+.6e} | pe={pe:.2e} | nbar={nbar:5.2f} | w={[round(w,4) for w in ws]} | tail={tail:.2e} ({dt:.1f}s)", flush=True)
        if Ic > 1e-13:
            np.save(out_dir / f"{name}_M{M}_K{K}_p{p:.6f}.npy", ev.to_full_psi(c_curr))
        else:
            print("  -> Ic <= 1e-13, stopping.", flush=True)
            break
        if p >= p_target:
            print(f"  -> Reached p_target={p_target}!", flush=True)
            break

        # Find exact zero crossing of current optimum and step frac_step of the way!
        p_cap = 0.49 if channel == "twopauli" else 0.30
        p_zero = find_zero_crossing(channel, M, K, mod_m, residues, c_curr, p, p_cap, is_real=True)
        dp_raw = p_zero - p
        print(f"    fixed-state zero crossing p_zero ≈ {p_zero:.6f} (margin +{dp_raw:.6f})", flush=True)
        if dp_raw < 1e-6:
            # Try one tiny nudge of min_dp anyway
            p_next = p + min_dp
        else:
            dp = min(max(frac_step * dp_raw, min_dp), max_dp)
            # Never overshoot p_zero * 0.99 unless dp_raw < min_dp
            if dp > 0.9 * dp_raw and dp_raw >= 5e-5:
                dp = 0.8 * dp_raw
            p_next = min(p + dp, p_target)
        if p_next <= p + 1e-7:
            break
        p = p_next


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--channel", choices=["twopauli", "depol"], required=True)
    ap.add_argument("--name", required=True)
    ap.add_argument("--mod", type=int, required=True)
    ap.add_argument("--res", type=int, nargs="+", required=True)
    ap.add_argument("--M", type=int, required=True)
    ap.add_argument("--K", type=int, required=True)
    ap.add_argument("--p-start", type=float, required=True)
    ap.add_argument("--p-target", type=float, required=True)
    ap.add_argument("--init", type=Path, required=True)
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--max-steps", type=int, default=35)
    ap.add_argument("--maxiter", type=int, default=1200)
    ap.add_argument("--restarts", type=int, default=3)
    ap.add_argument("--min-dp", type=float, default=0.0001)
    ap.add_argument("--max-dp", type=float, default=0.0020)
    args = ap.parse_args()
    climb(
        args.channel, args.name, args.mod, args.res, args.M, args.K,
        args.p_start, args.p_target, args.init, args.out_dir,
        max_steps=args.max_steps, maxiter=args.maxiter, restarts=args.restarts,
        min_dp=args.min_dp, max_dp=args.max_dp,
    )
