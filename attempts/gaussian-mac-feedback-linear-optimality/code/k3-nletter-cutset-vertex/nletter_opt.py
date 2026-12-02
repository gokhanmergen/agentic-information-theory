"""Exhaustive-class search over n-letter linear-feedback codes for the 3-user Gaussian MAC.

Every linear-feedback code (AWKJ Def. 1) of block length n is, after Gaussianising the message
maps and choosing B_j optimally (B_j cancels the receiver's estimate of w_j), described by
PSD n x n matrices K_1, K_2, K_3 (covariances of w_j):
    rates   R_S <= f(S) = 1/(2n) log2 det(I + sum_{j in S} K_j / N)      (polymatroid)
    powers  P_j = (1/n) sum_i Var(w_{j,i} | V^{i-1}),  V = w_1 + w_2 + w_3 + Z.
Conversely every such (K, f) is achievable (super-letter Gaussian coding over blocks of n
uses, feedback inside each block).  Max of w.R over the polymatroid is at a greedy vertex.

This script maximises w.R over (K_1, K_2, K_3) for a given n (local optimisation, SLSQP with
torch gradients, multistart).  Usage:
    python nletter_opt.py P w1,w2,w3 n [nstart] [seed]
Prints the best value and the rate vector.  N = 1."""
import sys, json
import numpy as np
import torch
from scipy.optimize import minimize
torch.set_default_dtype(torch.float64)

SETS = [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]


def unpack(x, n):
    m = n * (n + 1) // 2
    idx = torch.tril_indices(n, n)
    Ks = []
    for j in range(3):
        L = torch.zeros(n, n)
        L[idx[0], idx[1]] = x[j * m:(j + 1) * m]
        Ks.append(L @ L.T)
    return Ks


def f_all(Ks, n):
    I = torch.eye(n)
    out = {}
    for S in SETS:
        KS = sum(Ks[j] for j in S)
        out[S] = torch.logdet(I + KS) / (2 * n * np.log(2))
    return out


def powers(Ks, n):
    KV = Ks[0] + Ks[1] + Ks[2] + torch.eye(n)
    G = torch.linalg.cholesky(KV)
    pw = []
    for K in Ks:
        # C = K G^{-T}; Var(w_i | V^{i-1}) = K_ii - sum_{k<i} C_ik^2
        C = torch.linalg.solve_triangular(G, K, upper=False).T   # = K G^{-T}
        strict = torch.tril(C, -1)
        pw.append((torch.diagonal(K).sum() - (strict ** 2).sum()) / n)
    return torch.stack(pw)


def greedy_value(f, w):
    order = sorted(range(3), key=lambda j: -w[j])
    val = 0.0; prev = 0.0; used = []
    R = [0.0] * 3
    for j in order:
        used.append(j)
        cur = f[tuple(sorted(used))]
        R[j] = cur - prev
        prev = cur
    val = sum(w[j] * R[j] for j in range(3))
    return val, R


def make_fns(P, w, n):
    def obj(xn):
        x = torch.tensor(xn, requires_grad=True)
        Ks = unpack(x, n)
        v, _ = greedy_value(f_all(Ks, n), w)
        (-v).backward()
        return float(-v.detach()), x.grad.numpy().copy()
    def con(xn):
        x = torch.tensor(xn)
        return (P - powers(unpack(x, n), n)).numpy()
    def con_jac(xn):
        x = torch.tensor(xn, requires_grad=True)
        J = torch.autograd.functional.jacobian(lambda z: P - powers(unpack(z, n), n), x)
        return J.numpy()
    return obj, con, con_jac


def evaluate(xn, n, w):
    x = torch.tensor(xn)
    Ks = unpack(x, n)
    f = f_all(Ks, n)
    v, R = greedy_value(f, w)
    return float(v), [float(r) for r in R], powers(Ks, n).numpy(), {S: float(f[S]) for S in SETS}


def optimise(P, w, n, nstart=8, seed=0, x0s=None, maxiter=3000):
    rng = np.random.default_rng(seed)
    obj, con, con_jac = make_fns(P, w, n)
    m = n * (n + 1) // 2
    best = (-np.inf, None)
    starts = list(x0s or [])
    while len(starts) < nstart:
        starts.append(rng.normal(0, np.sqrt(P / n), 3 * m))
    for x0 in starts:
        try:
            r = minimize(obj, x0, jac=True, method='SLSQP',
                         constraints=[{'type': 'ineq', 'fun': con, 'jac': con_jac}],
                         options={'maxiter': maxiter, 'ftol': 1e-14})
        except Exception as e:  # noqa
            continue
        v, R, pw, f = evaluate(r.x, n, w)
        if np.all(pw <= P * (1 + 1e-9)) and v > best[0]:
            best = (v, r.x.copy())
    return best


if __name__ == '__main__':
    P = float(sys.argv[1]); w = [float(v) for v in sys.argv[2].split(',')]; n = int(sys.argv[3])
    nstart = int(sys.argv[4]) if len(sys.argv) > 4 else 8
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    v, x = optimise(P, w, n, nstart, seed)
    if x is None:
        print(json.dumps({'P': P, 'w': w, 'n': n, 'value': None, 'note': 'no start converged to a feasible point'}))
        sys.exit(0)
    v, R, pw, f = evaluate(x, n, w)
    print(json.dumps({'P': P, 'w': w, 'n': n, 'value': v, 'R': R, 'powers': pw.tolist()}))
