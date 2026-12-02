"""Run fast analytical-gradient optimization for:
1) Kramer channel Y = X1 + X2 + N (N ~ Bern(1/2)): k=2 (n=32) sum-rate & symmetric rate
2) W_{1/2} (Y = X_J): k=2 (n=8) and k=3 (n=128) sum-rate & symmetric rate
"""
import time
import numpy as np
from cl_opt_fast import super_channel, optimize_cl_fast


def build_W_kramer_3d():
    W = np.zeros((2, 2, 4))
    for x1 in range(2):
        for x2 in range(2):
            for n in range(2):
                W[x1, x2, x1 + x2 + n] += 0.5
    return W


def build_W_half_3d():
    W = np.zeros((2, 2, 2))
    for x1 in range(2):
        for x2 in range(2):
            p = 0.5 * (x1 + x2)
            W[x1, x2] = [1 - p, p]
    return W


if __name__ == "__main__":
    t0 = time.time()

    # 1. Kramer k=2
    print("=== 1. KRAMER CHANNEL Y = X1 + X2 + N: k = 2 ===")
    W_kr = build_W_kramer_3d()
    _, _, V_kr2 = super_channel(W_kr, 2)
    print(f"Built V_kr2: shape {V_kr2.shape} [{time.time()-t0:.1f}s]", flush=True)
    for nu in [2, 3, 4]:
        res = optimize_cl_fast(V_kr2, k=2, nu=nu, mode="sum", restarts=20, seed=100 + nu, maxiter=500)
        print(f"  k=2 sum (nu={nu}, 20 starts): sum={res['val']:.8f} (sym={res['val']/2:.8f}), "
              f"A1={res['A1']:.6f}, A2={res['A2']:.6f}, B={res['B']:.6f} [{time.time()-t0:.1f}s]", flush=True)
        if nu == 3:
            np.savez("attempts/mac-with-feedback/code/wave2-nit/kramer_k2_best.npz", **res)

    res_sym = optimize_cl_fast(V_kr2, k=2, nu=3, mode="sym", restarts=20, seed=200, maxiter=500)
    print(f"  k=2 sym (nu=3, 20 starts): sym={res_sym['val']:.8f} (sum={2*res_sym['val']:.8f}), "
          f"A1={res_sym['A1']:.6f}, A2={res_sym['A2']:.6f}, B/2={res_sym['B']/2:.6f} [{time.time()-t0:.1f}s]", flush=True)
    np.savez("attempts/mac-with-feedback/code/wave2-nit/kramer_k2_sym.npz", **res_sym)

    # 2. W_{1/2} k=2
    print("\n=== 2. W_{1/2} (Y = X_J): k = 2 ===")
    W_h = build_W_half_3d()
    _, _, V_h2 = super_channel(W_h, 2)
    for nu in [3, 4, 5]:
        res = optimize_cl_fast(V_h2, k=2, nu=nu, mode="sum", restarts=40, seed=300 + nu, maxiter=600)
        print(f"  k=2 sum (nu={nu}, 40 starts): sum={res['val']:.8f} (sym={res['val']/2:.8f}), "
              f"A1={res['A1']:.6f}, A2={res['A2']:.6f}, B={res['B']:.6f} [{time.time()-t0:.1f}s]", flush=True)
        if nu == 4:
            np.savez("attempts/mac-with-feedback/code/wave2-nit/whalf_k2_best.npz", **res)

    # 3. W_{1/2} k=3 (n=128, |Y^3|=8!)
    print("\n=== 3. W_{1/2} (Y = X_J): k = 3 ===")
    _, _, V_h3 = super_channel(W_h, 3)
    print(f"Built V_h3: shape {V_h3.shape} [{time.time()-t0:.1f}s]", flush=True)
    best_k3 = None
    for nu in [2, 3, 4]:
        res = optimize_cl_fast(V_h3, k=3, nu=nu, mode="sum", restarts=15, seed=400 + nu, maxiter=500)
        print(f"  k=3 sum (nu={nu}, 15 starts): sum={res['val']:.8f} (sym={res['val']/2:.8f}), "
              f"A1={res['A1']:.6f}, A2={res['A2']:.6f}, B={res['B']:.6f} [{time.time()-t0:.1f}s]", flush=True)
        if best_k3 is None or res["val"] > best_k3["val"]:
            best_k3 = res
            np.savez("attempts/mac-with-feedback/code/wave2-nit/whalf_k3_best.npz", **res)
