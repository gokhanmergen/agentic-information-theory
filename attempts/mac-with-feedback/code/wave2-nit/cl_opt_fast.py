"""Fast exact-gradient optimizer for k-letter Cover-Leung sum-rate & symmetric rate.

For super-channel V[s1, s2, y] of shape (n1, n2, ny):
  pu[u], P1[u, a], P2[u, b]  (u in 0..nu-1)
  A1 = I(S1; Y | S2, U) = H(Y | S2, U) - H(Y | S1, S2, U)
  A2 = I(S2; Y | S1, U) = H(Y | S1, U) - H(Y | S1, S2, U)
  B  = I(S1, S2; Y)     = H(Y) - H(Y | S1, S2, U)

Exact analytical gradients w.r.t. (pu, P1, P2) and softmax logits!
"""
import itertools
import time
import numpy as np
from scipy.optimize import minimize

INV_LN2 = 1.0 / np.log(2.0)


def strategies(k, nx, ny):
    per_step = []
    for i in range(k):
        prefixes = list(itertools.product(range(ny), repeat=i))
        per_step.append([dict(zip(prefixes, vals))
                         for vals in itertools.product(range(nx), repeat=len(prefixes))])
    return list(itertools.product(*per_step))


def super_channel(W, k):
    """W[x1, x2, y] -> V[s1, s2, y^k] of shape (n1, n2, ny^k)."""
    nx1, nx2, ny = W.shape
    S1 = strategies(k, nx1, ny)
    S2 = strategies(k, nx2, ny)
    ys = list(itertools.product(range(ny), repeat=k))
    n1, n2, nyk = len(S1), len(S2), len(ys)
    # Vectorized construction over ys
    # For each strategy and y-sequence, precompute chosen x at each step
    X1 = np.zeros((n1, nyk, k), dtype=np.int32)
    for a, s1 in enumerate(S1):
        for c, y in enumerate(ys):
            for i in range(k):
                X1[a, c, i] = s1[i][y[:i]]
    X2 = np.zeros((n2, nyk, k), dtype=np.int32)
    for b, s2 in enumerate(S2):
        for c, y in enumerate(ys):
            for i in range(k):
                X2[b, c, i] = s2[i][y[:i]]
    Y_arr = np.array(ys, dtype=np.int32)  # (nyk, k)
    V = np.ones((n1, n2, nyk), dtype=np.float64)
    for i in range(k):
        V *= W[X1[:, None, :, i], X2[None, :, :, i], Y_arr[None, None, :, i]]
    return S1, S2, V


def _H_and_grad(P):
    """H(P) along last axis (bits) and dH/dP = -(log2(P) + 1/ln2) where P > 0."""
    mask = P > 1e-300
    safe = np.where(mask, P, 1.0)
    log2P = np.where(mask, np.log2(safe), 0.0)
    H = -np.sum(np.where(mask, P * log2P, 0.0), axis=-1)
    dH = np.where(mask, -(log2P + INV_LN2), 0.0)
    return H, dH


def cl_val_and_grad(pu, P1, P2, V, HV):
    """Compute A1, A2, B and their exact gradients w.r.t. (pu, P1, P2).
    V: (n1, n2, ny), HV: (n1, n2) = H(V[a,b,:]).
    """
    # Hcond = sum_{u,a,b} pu[u] P1[u,a] P2[u,b] HV[a,b]
    # Let M1[u, b] = sum_a P1[u, a] HV[a, b], M2[u, a] = sum_b P2[u, b] HV[a, b]
    M2 = P2 @ HV.T         # (nu, n1)
    M1 = P1 @ HV           # (nu, n2)
    hcond_u = np.sum(P1 * M2, axis=1)  # (nu,)
    Hcond = float(pu @ hcond_u)

    # dHcond
    dHc_dpu = hcond_u
    dHc_dP1 = pu[:, None] * M2
    dHc_dP2 = pu[:, None] * M1

    # Y | (U, S2): Q2[u, b, y] = sum_a P1[u, a] V[a, b, y]
    Q2 = np.tensordot(P1, V, axes=([1], [0]))  # (nu, n2, ny)
    HQ2, dHQ2 = _H_and_grad(Q2)                 # (nu, n2), (nu, n2, ny)
    h2_u = np.sum(P2 * HQ2, axis=1)             # (nu,)
    H_Y_S2U = float(pu @ h2_u)

    dH2_dpu = h2_u
    dH2_dP2 = pu[:, None] * HQ2
    # dH2 / dP1[u, a] = pu[u] * sum_{b, y} P2[u, b] dHQ2[u, b, y] V[a, b, y]
    W2 = (pu[:, None] * P2)[:, :, None] * dHQ2  # (nu, n2, ny)
    dH2_dP1 = np.tensordot(W2, V, axes=([1, 2], [1, 2]))  # (nu, n1)

    # Y | (U, S1): Q1[u, a, y] = sum_b P2[u, b] V[a, b, y]
    Q1 = np.tensordot(P2, V, axes=([1], [1])).transpose(0, 2, 1)  # Wait: check axes!
    # tensordot(P2[u,b], V[a,b,y], axes=([1],[1])) -> shape (nu, n1, ny)! No transpose needed!
    Q1 = np.tensordot(P2, V, axes=([1], [1]))   # (nu, n1, ny)
    HQ1, dHQ1 = _H_and_grad(Q1)                 # (nu, n1), (nu, n1, ny)
    h1_u = np.sum(P1 * HQ1, axis=1)             # (nu,)
    H_Y_S1U = float(pu @ h1_u)

    dH1_dpu = h1_u
    dH1_dP1 = pu[:, None] * HQ1
    W1 = (pu[:, None] * P1)[:, :, None] * dHQ1  # (nu, n1, ny)
    dH1_dP2 = np.tensordot(W1, V, axes=([1, 2], [0, 2]))  # (nu, n2)

    # py[y] = sum_u pu[u] sum_b P2[u,b] Q2[u,b,y]
    py_u = np.einsum("ub,uby->uy", P2, Q2)      # (nu, ny)
    py = pu @ py_u                              # (ny,)
    HY, dHY = _H_and_grad(py)                   # scalar, (ny,)
    HY = float(HY)

    # dHY / dpu[u] = py_u[u] . dHY
    dHY_dpu = py_u @ dHY                        # (nu,)
    # dHY / dP1[u, a] = pu[u] * sum_y Q1[u, a, y] * dHY[y]
    dHY_dP1 = pu[:, None] * (Q1 @ dHY)          # (nu, n1)
    # dHY / dP2[u, b] = pu[u] * sum_y Q2[u, b, y] * dHY[y]
    dHY_dP2 = pu[:, None] * (Q2 @ dHY)          # (nu, n2)

    A1 = H_Y_S2U - Hcond
    A2 = H_Y_S1U - Hcond
    B = HY - Hcond

    gA1 = (dH2_dpu - dHc_dpu, dH2_dP1 - dHc_dP1, dH2_dP2 - dHc_dP2)
    gA2 = (dH1_dpu - dHc_dpu, dH1_dP1 - dHc_dP1, dH1_dP2 - dHc_dP2)
    gB = (dHY_dpu - dHc_dpu, dHY_dP1 - dHc_dP1, dHY_dP2 - dHc_dP2)
    return (A1, A2, B), (gA1, gA2, gB)


def _softmax(x):
    m = x.max(axis=-1, keepdims=True)
    e = np.exp(x - m)
    return e / e.sum(axis=-1, keepdims=True)


def _softmax_vjp(p, gp):
    """If p = softmax(z), given dL/dp = gp, return dL/dz = p * (gp - sum(p * gp))."""
    dot = np.sum(p * gp, axis=-1, keepdims=True)
    return p * (gp - dot)


def optimize_cl_fast(V, k, nu=3, mode="sum", restarts=20, seed=0,
                     betas=(50.0, 300.0, 2000.0, 15000.0), maxiter=600,
                     symmetric_users=False):
    """
    mode:
      'sum': maximize min(A1 + A2, B) / k
      'sym': maximize min(A1, A2, B/2) / k   (symmetric rate!)
    symmetric_users: if True, force P2 = P1 (or mirror? No, for symmetric strategies P2 = P1 works
                     only if same user roles, whereas in W_{1/2} optimal k=2 had P1 != P2 at u=0!
                     So default False!)
    """
    n1, n2, _ = V.shape
    HV, _ = _H_and_grad(V)
    rng = np.random.default_rng(seed)

    if symmetric_users:
        assert n1 == n2
        dim = nu + nu * n1
    else:
        dim = nu + nu * n1 + nu * n2

    def unpack(z):
        pu = _softmax(z[:nu])
        P1 = _softmax(z[nu:nu + nu * n1].reshape(nu, n1))
        if symmetric_users:
            P2 = P1
        else:
            P2 = _softmax(z[nu + nu * n1:].reshape(nu, n2))
        return pu, P1, P2

    def pack_grad(pu, P1, P2, gpu, gP1, gP2):
        gz_u = _softmax_vjp(pu, gpu)
        if symmetric_users:
            gz_1 = _softmax_vjp(P1, gP1 + gP2).ravel()
            return np.concatenate([gz_u, gz_1])
        else:
            gz_1 = _softmax_vjp(P1, gP1).ravel()
            gz_2 = _softmax_vjp(P2, gP2).ravel()
            return np.concatenate([gz_u, gz_1, gz_2])

    best_val = -np.inf
    best_res = None

    for r in range(restarts):
        z = rng.normal(scale=1.5, size=dim)
        for beta in betas:
            def obj_and_grad(zz):
                pu, P1, P2 = unpack(zz)
                (A1, A2, B), (gA1, gA2, gB) = cl_val_and_grad(pu, P1, P2, V, HV)
                if mode == "sum":
                    vals = np.array([A1 + A2, B])
                    m = vals.min()
                    ex = np.exp(-beta * (vals - m))
                    s = ex.sum()
                    f = (m - np.log(s) / beta) / k
                    w = ex / s  # softmin weights
                    # grad of f w.r.t. (pu, P1, P2)
                    gpu = (w[0] * (gA1[0] + gA2[0]) + w[1] * gB[0]) / k
                    gP1 = (w[0] * (gA1[1] + gA2[1]) + w[1] * gB[1]) / k
                    gP2 = (w[0] * (gA1[2] + gA2[2]) + w[1] * gB[2]) / k
                elif mode == "sym":
                    vals = np.array([A1, A2, 0.5 * B])
                    m = vals.min()
                    ex = np.exp(-beta * (vals - m))
                    s = ex.sum()
                    f = (m - np.log(s) / beta) / k
                    w = ex / s
                    gpu = (w[0] * gA1[0] + w[1] * gA2[0] + 0.5 * w[2] * gB[0]) / k
                    gP1 = (w[0] * gA1[1] + w[1] * gA2[1] + 0.5 * w[2] * gB[1]) / k
                    gP2 = (w[0] * gA1[2] + w[1] * gA2[2] + 0.5 * w[2] * gB[2]) / k
                else:
                    raise ValueError(mode)
                return -f, -pack_grad(pu, P1, P2, gpu, gP1, gP2)

            res = minimize(obj_and_grad, z, jac=True, method="L-BFGS-B",
                           options=dict(maxiter=maxiter, ftol=1e-13, gtol=1e-9))
            z = res.x

        pu, P1, P2 = unpack(z)
        (A1, A2, B), _ = cl_val_and_grad(pu, P1, P2, V, HV)
        val = (min(A1 + A2, B) if mode == "sum" else min(A1, A2, 0.5 * B)) / k
        if val > best_val:
            best_val = val
            best_res = dict(val=val, A1=A1 / k, A2=A2 / k, B=B / k, pu=pu, P1=P1, P2=P2)
    return best_res


if __name__ == "__main__":
    # Quick gradient check!
    W = np.zeros((2, 2, 2))
    for x1 in range(2):
        for x2 in range(2):
            p = 0.5 * (x1 + x2)
            W[x1, x2] = [1 - p, p]
    _, _, V2 = super_channel(W, 2)
    HV2, _ = _H_and_grad(V2)
    rng = np.random.default_rng(42)
    pu = _softmax(rng.normal(size=3))
    P1 = _softmax(rng.normal(size=(3, 8)))
    P2 = _softmax(rng.normal(size=(3, 8)))
    (A1, A2, B), (gA1, gA2, gB) = cl_val_and_grad(pu, P1, P2, V2, HV2)
    eps = 1e-6
    for name, arr, g_idx in [("pu", pu, 0), ("P1", P1, 1), ("P2", P2, 2)]:
        d = rng.normal(size=arr.shape)
        if name == "pu":
            (a1p, a2p, bp), _ = cl_val_and_grad(pu + eps * d, P1, P2, V2, HV2)
            (a1m, a2m, bm), _ = cl_val_and_grad(pu - eps * d, P1, P2, V2, HV2)
        elif name == "P1":
            (a1p, a2p, bp), _ = cl_val_and_grad(pu, P1 + eps * d, P2, V2, HV2)
            (a1m, a2m, bm), _ = cl_val_and_grad(pu, P1 - eps * d, P2, V2, HV2)
        else:
            (a1p, a2p, bp), _ = cl_val_and_grad(pu, P1, P2 + eps * d, V2, HV2)
            (a1m, a2m, bm), _ = cl_val_and_grad(pu, P1, P2 - eps * d, V2, HV2)
        err1 = abs((a1p - a1m) / (2 * eps) - np.sum(gA1[g_idx] * d))
        err2 = abs((a2p - a2m) / (2 * eps) - np.sum(gA2[g_idx] * d))
        errB = abs((bp - bm) / (2 * eps) - np.sum(gB[g_idx] * d))
        print(f"Grad check {name}: errA1={err1:.2e}, errA2={err2:.2e}, errB={errB:.2e}")
