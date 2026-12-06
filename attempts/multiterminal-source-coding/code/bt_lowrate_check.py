"""Brute-force check of Claim 1 of 2026-12-03-codex-attack-multiterminal-source.md.
DSBS with correlation rho, target D1 = D2 = 1/2 - eps.  Single-letter Berger-Tung sum rate:
  min  sum_q lam_q I(X1X2;U1U2 | Q=q)  over  U1-X1-X2-U2 (|U_j| <= A) and time sharing,
  subject to  sum_q lam_q D_j(q) <= D  (MAP Hamming reconstruction from (U1,U2)).
Candidate points (R, D1, D2) from multistart L-BFGS on Lagrangians R + mu*(D1 + D2) and R + mu1 D1 + mu2 D2
over many multipliers; then the LP over the candidate set gives the time-shared minimum (an UPPER bound on the BT
minimum, attained by explicit schemes).  Compared with the claimed closed forms."""
import sys, numpy as np
from scipy.optimize import minimize, linprog
rng = np.random.default_rng(0)
def H(m):
    m = m[m > 1e-300]; return float(-(m*np.log2(m)).sum())
def point(z, P, A):
    q1 = np.exp(z[:2*A].reshape(2, A)); q1 /= q1.sum(1, keepdims=True)
    q2 = np.exp(z[2*A:].reshape(2, A)); q2 /= q2.sum(1, keepdims=True)
    J = np.einsum('ab,ai,bj->abij', P, q1, q2)           # x1 x2 u1 u2
    U = J.sum((0, 1))
    R = H(U.ravel()) + H(P.ravel()) - H(J.ravel())       # I(X1X2;U1U2) = H(U) - H(U|X) ; H(U|X)=H(J)-H(P)
    D1 = J.sum(1).min(0).sum(); D2 = J.sum(0).min(0).sum()
    return R, D1, D2
phi = lambda x: 1 - (lambda q: 0 if q <= 0 or q >= 1 else -q*np.log2(q)-(1-q)*np.log2(1-q))((1+x)/2)
for rho in [0.2, 0.35, 0.5, 0.8]:
    p = (1-rho)/2; P = np.array([[(1-p)/2, p/2], [p/2, (1-p)/2]])
    pts = [(0.0, .5, .5)]
    for A in [2, 3]:
        for mu1 in np.geomspace(0.05, 20, 30):
            for ratio in [1, 0.5, 2, 0.2, 5, 0.0, 1e9]:
                mu2 = mu1*ratio if ratio < 1e8 else 0.0
                f = lambda z: (lambda r: r[0] + mu1*r[1] + mu2*r[2])(point(z, P, A))
                for _ in range(3):
                    r = minimize(f, rng.normal(scale=2, size=4*A), method='L-BFGS-B')
                    pts.append(point(r.x, P, A))
    pts = np.array(pts)
    for eps in [0.02, 0.05]:
        D = 0.5 - eps
        lp = linprog(pts[:, 0], A_ub=pts[:, 1:].T, b_ub=[D, D], A_eq=np.ones((1, len(pts))), b_eq=[1],
                     bounds=[(0, None)]*len(pts), method='highs')
        c1 = 2*phi(2*eps) - phi(4*rho*eps**2); c2 = phi(4*eps/(1+rho))
        print(f"rho={rho} eps={eps}: brute-force BT sum <= {lp.fun:.6f};  claimed curves: symmetric {c1:.6f}, one-encoder TS {c2:.6f};"
              f" claimed min {'sym' if rho <= np.sqrt(2)-1 else 'TS'} = {min(c1,c2) if True else 0:.6f}", flush=True)

# explicit symmetric scheme: U_j = X_j through BSC with P(U=X) = 1/2 + eps (binary), MAP reconstruction from (U1,U2)
print("explicit symmetric-BSC scheme check:")
for rho in [0.2, 0.35]:
    p = (1-rho)/2; P = np.array([[(1-p)/2, p/2], [p/2, (1-p)/2]])
    for eps in [0.02, 0.05]:
        a = np.log((0.5+eps)/(0.5-eps)); z = np.array([a, 0, 0, a, a, 0, 0, a])
        R, D1, D2 = point(z, P, 2)
        print(f"  rho={rho} eps={eps}: R={R:.6f} (claimed {2*phi(2*eps)-phi(4*rho*eps**2):.6f}), D1={D1:.6f}, D2={D2:.6f} (target {0.5-eps})")
