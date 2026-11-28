"""
Test exact constants in the symmetric single-variable entropic descent:
    sigma(W) = d[W; W] + alpha * d[W; X]
Specifically:
1. Check sup_{Z, X} Delta(Z, X) / d[Z; Z], where
   Delta(Z, X) = (d[Z1+Z2; X] - d[Z; X]) + (d[Z1 | Z1+Z2; X] - d[Z; X])
               = (H(Z1+Z2+X) - H(Z1+X)) - I(Z1+X : Z1+Z2).
2. Check sup_{Z, X} (d[T1 | (T3, S); X] - d[Z; X]) / d[Z; Z] and related ratios!
3. Check the EXACT ratio of ALL quantities in the 4-copy system (Z1, Z2, Z3, Z4, X)!
"""
import numpy as np
from scipy.optimize import minimize

def fwht(a):
    h = np.array(a, dtype=np.float64, copy=True)
    n = len(h)
    step = 1
    while step < n:
        h = h.reshape(-1, 2 * step)
        u = h[:, :step].copy()
        v = h[:, step:].copy()
        h[:, :step] = u + v
        h[:, step:] = u - v
        h = h.reshape(-1)
        step *= 2
    return h

def conv(p, q):
    return np.maximum(fwht(fwht(p) * fwht(q)) / len(p), 0.0)

def H(p):
    p = p[p > 1e-300]
    return float(-np.sum(p * np.log2(p)))

def eval_Delta_ratio(pZ, pX):
    N = len(pZ)
    hZ = H(pZ)
    hX = H(pX)
    pT = conv(pZ, pZ)
    hT = H(pT)
    k = hT - hZ
    if k <= 1e-12:
        return 0.0, 0.0, 0.0
    pZX = conv(pZ, pX)
    hZX = H(pZX)
    pTX = conv(pT, pX)
    hTX = H(pTX)
    # Compute H(Z1 + X, Z1 + Z2) exactly:
    # P(Z1 + X = u, Z1 + Z2 = v) = sum_{z1} pZ[z1] * pX[u ^ z1] * pZ[v ^ z1]
    idx = np.arange(N)
    xor_mat = idx[:, None] ^ idx[None, :]  # xor_mat[u, z1] = u ^ z1
    # A[u, z1] = pZ[z1] * pX[u ^ z1], B[v, z1] = pZ[v ^ z1]
    A = pX[xor_mat] * pZ[None, :]
    B = pZ[xor_mat]
    P_uv = A @ B.T  # shape (N, N)
    h_uv = H(P_uv.ravel())
    # I(Z1+X : Z1+Z2) = hZX + hT - h_uv
    I_term = hZX + hT - h_uv
    dT_diff = (hTX - hZX) - 0.5 * k
    dZcond_diff = (h_uv - hT - hZX) + 0.5 * k
    Delta = dT_diff + dZcond_diff  # = (hTX - hZX) - I_term
    return Delta / k, dT_diff / k, dZcond_diff / k

print("=== TESTING sup_{Z, X} Delta(Z, X) / d[Z; Z] ===")
rng = np.random.default_rng(42)
for n in [1, 2, 3, 4]:
    N = 1 << n
    best = (-1e9, 0.0, 0.0, None, None)
    for trial in range(500):
        alpha_z = rng.choice([0.1, 0.3, 1.0, 3.0])
        alpha_x = rng.choice([0.1, 0.3, 1.0, 3.0])
        pZ = rng.dirichlet(np.full(N, alpha_z))
        pX = rng.dirichlet(np.full(N, alpha_x))
        r, r1, r2 = eval_Delta_ratio(pZ, pX)
        if r > best[0]:
            best = (r, r1, r2, pZ.copy(), pX.copy())
    # Refine with Nelder-Mead / Powell
    def neg_obj(vec):
        z1 = vec[:N]; z1 -= np.max(z1); e1 = np.exp(z1); pZ = e1 / e1.sum()
        z2 = vec[N:]; z2 -= np.max(z2); e2 = np.exp(z2); pX = e2 / e2.sum()
        r, _, _ = eval_Delta_ratio(pZ, pX)
        return -r
    for start_i in range(10):
        if start_i == 0:
            v0 = np.concatenate([np.log(np.maximum(best[3], 1e-8)), np.log(np.maximum(best[4], 1e-8))])
        else:
            v0 = rng.normal(0, 2.0, size=2 * N)
        res = minimize(neg_obj, v0, method="Powell", options={"maxiter": 400})
        if -res.fun > best[0]:
            z1 = res.x[:N]; z1 -= np.max(z1); e1 = np.exp(z1); pZ = e1 / e1.sum()
            z2 = res.x[N:]; z2 -= np.max(z2); e2 = np.exp(z2); pX = e2 / e2.sum()
            r, r1, r2 = eval_Delta_ratio(pZ, pX)
            best = (r, r1, r2, pZ, pX)
    print(f"  n={n}: max Delta/k = {best[0]:.10f} (dT_diff/k={best[1]:.6f}, dZcond_diff/k={best[2]:.6f})")
    if n <= 2:
        print(f"       pZ = {np.round(best[3], 6)}, pX = {np.round(best[4], 6)}")
