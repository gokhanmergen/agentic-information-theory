"""Numerical companion to 2026-12-11-claude-opus-5-5-pairwise-layer-disproof.md.

Channel: t = r = 2, P = 3,
  H1 = I,  H2 = [[1,0],[0,0]],  H3 = [[1,1],[0,1]].
Target point p = (R0,R1,R2,R3) = (C(2), C(1), 0, 0), C(x) = 0.5*log2(1+x),
achievable by two independent AWGN codes (antenna 1: M0, power 2; antenna 2: M1, power 1),
receiver 3 decoding M1 from its second row and then M0 after subtraction.

Functional l(R) = R0 + mu*R1 with mu = 2/3.  l(p) = C(2) + (2/3) C(1) = V12.
Claim 2 of the attempt: sup over R_G of l  <=  max_{K0,Q1} G(K0,Q1),
  G = min_k [phi_k(K0+Q1) - phi_k(Q1)] + mu * phi_1(Q1),   tr(K0+Q1) <= P,
and max G < V12 (proved by compactness + unique maximiser).  This script estimates max G
(multi-start local search: a LOWER estimate of the max, i.e. evidence, not a certificate).
Run: python3 rg_gap.py   (numpy, scipy; ~1-2 min)
"""
import numpy as np
from scipy.optimize import minimize

H = [np.eye(2), np.array([[1., 0], [0, 0]]), np.array([[1., 1], [0, 1]])]
P, mu = 3.0, 2 / 3
C = lambda x: 0.5 * np.log2(1 + x)
phi = lambda Hk, A: 0.5 * np.log2(np.linalg.det(np.eye(2) + Hk @ A @ Hk.T))


def unpack(x):
    L0 = np.array([[x[0], 0], [x[1], x[2]]]); L1 = np.array([[x[3], 0], [x[4], x[5]]])
    K0, Q = L0 @ L0.T, L1 @ L1.T
    s = P / (np.trace(K0) + np.trace(Q) + 1e-300)   # full power is optimal (monotone in SNR)
    return K0 * s, Q * s


def cloud(K0, Q, which):
    return min(phi(H[k], K0 + Q) - phi(H[k], Q) for k in which)


def G(x, which=(0, 1, 2)):
    K0, Q = unpack(x)
    return cloud(K0, Q, which) + mu * phi(H[0], Q)


def best(fun, restarts, seed):
    rng = np.random.default_rng(seed); b, bx = -np.inf, None
    for _ in range(restarts):
        r = minimize(lambda x: -fun(x), rng.normal(size=6), method='Nelder-Mead',
                     options={'maxiter': 4000, 'xatol': 1e-10, 'fatol': 1e-12})
        if -r.fun > b: b, bx = -r.fun, r.x
    return b, bx


V12 = C(2) + mu * C(1)
print(f"V12 = l(p) = {V12:.6f};  p = (R0,R1) = ({C(2):.6f}, {C(1):.6f})")
K0s, Qs = np.diag([2., 0]), np.diag([0., 1])
print("at 2-receiver maximiser: c1,c2,c3 =",
      [round(phi(H[k], K0s + Qs) - phi(H[k], Qs), 6) for k in range(3)])
for which in [(1,), (0, 1, 2)]:
    b, bx = best(lambda x: G(x, which), 400, 1)
    K0, Q = unpack(bx)
    print(f"max over (K0,Q1) of min_{{k in {tuple(k+1 for k in which)}}} c_k + mu*phi1(Q1) ~ {b:.6f}")
    print("   K0 =", np.round(K0, 4).tolist(), " Q1 =", np.round(Q, 4).tolist())

# Largest R1 in the (unconvexified) R_G face at R0 = C(2):  max d + c - R0 s.t. c >= R0.
R0 = C(2)
def f(x):
    K0, Q = unpack(x); c = cloud(K0, Q, (0, 1, 2))
    return phi(H[0], Q) + c - R0 - 100 * max(0.0, R0 - c)
b, bx = best(f, 400, 2)
print(f"R_G (before hull): max R1 at R0 = C(2) ~ {b:.6f}   (capacity point has R1 = {C(1):.6f})")
