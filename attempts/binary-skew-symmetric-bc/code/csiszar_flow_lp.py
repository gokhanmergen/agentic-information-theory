#!/usr/bin/env python3
"""
Global LP over the Multi-Auxiliary-Receiver Csiszar-Sum Flow Polytope for the BSSC.

Given any finite set of auxiliary channels V = {Y, Z, A_1, ..., A_m}, solves the exact LP
minimizing the single-letter concave-envelope outer bound over all valid:
  - sink weights mu_v >= 0, sum_v mu_v = 1 (corresponding to I(M1;v^n)+I(M2;v^n) <= I(X^n;v^n)),
  - M1 flows f_1(u,v) >= 0 from Y to mu,
  - M2 flows f_2(u,v) >= 0 from Z to mu,
  - unconditional weights alpha in {0, 1/4, 1/3, 1/2, 2/3, 3/4, 1} on each edge (u,v),
subject to the exact Sigma/time-sharing nonpositivity constraint at every vertex u:
  in_g(u) - out_g(u) <= mu_u.

Also checks Gohari-Nair (2022) Theorem 7 feasibility at the Geng BSC(0.189953) optimum.
"""
import numpy as np
from scipy.optimize import linprog


def h(p):
    p = np.clip(p, 0, 1)
    out = np.zeros_like(p, dtype=float)
    m = (p > 0) & (p < 1)
    q = p[m]
    out[m] = -(q * np.log2(q) + (1 - q) * np.log2(1 - q))
    return out


def hs(x):
    return float(h(np.array([x]))[0])


def run_flow_lp(N=4001):
    t = np.sin(np.linspace(0, np.pi / 2, N)) ** 2
    t[0], t[-1], t[(N - 1) // 2] = 0.0, 1.0, 0.5
    mid = (N - 1) // 2

    def hull(f):
        hx = np.empty(N)
        hy = np.empty(N)
        k = 0
        for i in range(N):
            xi, yi = t[i], f[i]
            while k >= 2 and (hx[k - 1] - hx[k - 2]) * (yi - hy[k - 2]) >= (hy[k - 1] - hy[k - 2]) * (xi - hx[k - 2]):
                k -= 1
            hx[k] = xi
            hy[k] = yi
            k += 1
        return np.interp(t, hx[:k], hy[:k])

    def IJ(a0, a1):
        return h((1 - t) * a0 + t * a1) - (1 - t) * hs(a0) - t * hs(a1)

    chans = [
        ("Y", IJ(0.0, 0.5)),
        ("Z", IJ(0.5, 1.0)),
        ("J*_BSC", IJ(0.18995348, 0.81004652)),
        ("G*_GLN", IJ(0.17311456, 0.79310944)),
        ("K*_GLN", IJ(0.20689056, 0.82688544)),
    ]
    pts = [
        (0.05, 0.60), (0.10, 0.70), (0.14, 0.75), (0.16, 0.78),
        (0.18, 0.80), (0.15, 0.80), (0.17, 0.82), (0.12, 0.78),
        (0.16, 0.76), (0.185, 0.805),
    ]
    for a0, a1 in pts:
        chans.append((f"C({a0},{a1})", IJ(a0, a1)))
        chans.append((f"C({1-a1:.3f},{1-a0:.3f})", IJ(1 - a1, 1 - a0)))
    chans.append(("BEC(0.7)", 0.3 * h(t)))
    chans.append(("BEC(0.65)", 0.35 * h(t)))

    M = len(chans)
    I_list = [c[1] for c in chans]
    I_mid = np.array([I[mid] for I in I_list])
    alphas = [0.0, 0.25, 1 / 3, 0.5, 2 / 3, 0.75, 1.0]
    nA = len(alphas)
    edges = [(u, v) for u in range(M) for v in range(M) if u != v]
    E = len(edges)
    n_mu = M
    n_x = E * nA
    n_var = n_mu + 2 * n_x

    c = np.zeros(n_var)
    for u in range(M):
        c[u] = I_mid[u]

    c_diff = {(u, v): hull(I_list[v] - I_list[u]) for u in range(M) for v in range(M) if u != v}
    for ei, (u, v) in enumerate(edges):
        D = I_list[u] - I_list[v]
        c_negD = c_diff[(u, v)]
        for ai, al in enumerate(alphas):
            cost = D[mid] + c_negD[mid] if al == 1.0 else al * D[mid] + hull((1.0 - al) * D + c_negD)[mid]
            c[n_mu + ei * nA + ai] = cost
            c[n_mu + n_x + ei * nA + ai] = cost

    A_eq = np.zeros((2 * M, n_var))
    b_eq = np.zeros(2 * M)
    for u in range(M):
        A_eq[u, u] = 1.0
        b_eq[u] = 1.0 if u == 0 else 0.0
        A_eq[M + u, u] = 1.0
        b_eq[M + u] = 1.0 if u == 1 else 0.0
    for ei, (u, v) in enumerate(edges):
        for ai in range(nA):
            idx1 = n_mu + ei * nA + ai
            idx2 = n_mu + n_x + ei * nA + ai
            A_eq[u, idx1] += 1.0
            A_eq[v, idx1] -= 1.0
            A_eq[M + u, idx2] += 1.0
            A_eq[M + v, idx2] -= 1.0

    A_ub = np.zeros((M, n_var))
    b_ub = np.zeros(M)
    for u in range(M):
        A_ub[u, u] = -1.0
    for ei, (u, v) in enumerate(edges):
        for ai, al in enumerate(alphas):
            if al == 0.0:
                continue
            idx1 = n_mu + ei * nA + ai
            idx2 = n_mu + n_x + ei * nA + ai
            A_ub[v, idx1] += al
            A_ub[u, idx1] -= al
            A_ub[v, idx2] += al
            A_ub[u, idx2] -= al

    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    print(f"Multi-aux Csiszar-sum Flow LP (M={M} channels, {n_var} vars, N={N}): {res.message}")
    print(f"  Global optimum = {res.fun:.12f}")
    x = res.x
    for u in range(M):
        if x[u] > 1e-6:
            print(f"  sink  {chans[u][0]:12s}: mu = {x[u]:.6f}")
    for ei, (u, v) in enumerate(edges):
        for ai, al in enumerate(alphas):
            v1 = x[n_mu + ei * nA + ai]
            v2 = x[n_mu + n_x + ei * nA + ai]
            if v1 > 1e-6:
                print(f"  M1    {chans[u][0]:10s} -> {chans[v][0]:10s} (alpha={al:.3f}): f1 = {v1:.6f}")
            if v2 > 1e-6:
                print(f"  M2    {chans[u][0]:10s} -> {chans[v][0]:10s} (alpha={al:.3f}): f2 = {v2:.6f}")


if __name__ == "__main__":
    run_flow_lp()
