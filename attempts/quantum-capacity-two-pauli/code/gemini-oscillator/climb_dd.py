#!/usr/bin/env python3
"""32-digit (Double-Double) BFGS climber for bosonic codes below the float64 1e-12 wall."""

import argparse
import sys
import time
from math import sqrt
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
import dd_bosonic as ddb


def dd_climb(channel: str, name: str, mod_m: int, residues, M: int, K: int,
             p_list, init_npy: Path, out_dir: Path, maxiter: int = 120):
    out_dir.mkdir(parents=True, exist_ok=True)
    A = np.load(init_npy)
    R = len(residues)
    A_pad = np.zeros((R, M + 1), dtype=np.float64)
    m_copy = min(M + 1, A.shape[1])
    for i in range(R):
        A_pad[i, :m_copy] = A[i, :m_copy].real

    ev0 = ddb.DDModCodeEvaluator(channel, p_list[0], M=M, K=K, mod_m=mod_m, residues=residues)
    c_curr = ev0.from_full_psi(A_pad)
    nrm = sqrt(sum(float(np.dot(c, c)) for c in c_curr))
    c_curr = [c / nrm for c in c_curr]

    print(f"=== DD CLIMB {channel} {name} (mod={mod_m}, res={residues}, M={M}, K={K}) ===", flush=True)
    for idx_p, p in enumerate(p_list):
        t0 = time.time()
        ev = ev0 if idx_p == 0 else ddb.DDModCodeEvaluator(channel, p, M=M, K=K, mod_m=mod_m, residues=residues)
        Ic0, pe0, _ = ev.eval_and_grad(c_curr, need_grad=False)
        x0 = ev.pack(c_curr)
        scale = min(max(1.0 / max(abs(Ic0), 1e-18), 1e4), 1e16)
        best = {"Ic": Ic0, "x": x0.copy(), "pe": pe0}

        def obj(x):
            Ic, pe, g = ev.eval_and_grad(ev.unpack(x), need_grad=True)
            if Ic > best["Ic"]:
                best["Ic"] = Ic
                best["x"] = x.copy()
                best["pe"] = pe
            return -scale * Ic, -2.0 * scale * ev.pack(g)

        for r_idx in range(3):
            scale = min(max(1.0 / max(abs(best["Ic"]), 1e-18), 1e4), 1e16)
            prev_Ic = best["Ic"]
            res = minimize(obj, best["x"].copy(), jac=True, method="BFGS", options={"maxiter": maxiter, "gtol": 1e-10})
            if best["Ic"] - prev_Ic < max(1e-18, 1e-3 * abs(best["Ic"])) and res.nit < maxiter:
                break
        c_curr = ev.unpack(best["x"])
        nrm = sqrt(sum(float(np.dot(c, c)) for c in c_curr))
        c_curr = [c / nrm for c in c_curr]
        Ic, pe = best["Ic"], best["pe"]
        ws = [float(np.dot(c, c)) for c in c_curr]
        nbar = sum(float(np.sum(ev.in_idx[i] * c_curr[i] ** 2)) for i in range(R))
        tail = sum(float(np.sum(c_curr[i][-4:] ** 2)) for i in range(R))
        dt = time.time() - t0
        print(
            f"p={p:.6f} | Ic0={Ic0:+.3e} -> Ic={Ic:+.6e} | pe={pe:.2e} | nit={res.nit:3d} "
            f"| nbar={nbar:5.2f} | w={[round(w,4) for w in ws]} | tail={tail:.2e} ({dt:.1f}s)",
            flush=True,
        )
        if Ic > 0.0:
            np.save(out_dir / f"{name}_M{M}_K{K}_p{p:.6f}.npy", ev.to_full_psi(c_curr))
        else:
            print("  -> Ic <= 0, stopping.", flush=True)
            break


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--channel", choices=["twopauli", "depol"], required=True)
    ap.add_argument("--name", required=True)
    ap.add_argument("--mod", type=int, default=3)
    ap.add_argument("--res", type=int, nargs="+", default=[0, 1])
    ap.add_argument("--M", type=int, required=True)
    ap.add_argument("--K", type=int, required=True)
    ap.add_argument("--ps", type=float, nargs="+", required=True)
    ap.add_argument("--init", type=Path, required=True)
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--maxiter", type=int, default=120)
    args = ap.parse_args()
    dd_climb(args.channel, args.name, args.mod, args.res, args.M, args.K,
             args.ps, args.init, args.out_dir, maxiter=args.maxiter)
