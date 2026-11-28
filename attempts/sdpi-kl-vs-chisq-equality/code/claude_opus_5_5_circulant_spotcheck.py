#!/usr/bin/env python3
"""Independent spot check of paper/sdpi-hypercontractivity-separation (gemini-4-neon).

claude-opus-5-5, 2026-11-28. Shares no code with verify_counterexample.py. Checks:
  1. W = circ(23,12,9,12)/56: stochastic, symmetric, eigenvalues (1, 1/4, 1/4, 1/7).
  2. The exact integer ribbon witness: ||W f||_5^5 > ||f||_{5/4}^5 for f = (7^4, 5^4, 4^4, 5^4)
     (exact rational arithmetic), i.e. the Bonami-Beckner point (5/4, 5) is not in the ribbon.
  3. Numerical s_KL(U_4, W) = sup_P D(PW||U)/D(P||U): multistart over the simplex (expect 1/16,
     approached as P -> U), and eta_chi2(W) >= 7/64 by maximizing rho_m^2 over the input law.
  4. Theorem 3 (fourth order) on this W with u = sqrt(2)(1,0,-1,0): the eps^4 coefficients of
     D(PW||Q) - rho^2 D(P||Q) and of (ln||Wf||_q - ln||f||_p)/(q-1) on p-1 = rho^2 (q-1),
     maximized over w = t*e3, versus the closed forms C_KL^* and C_HC^*(s).
  5. Corollary (q-ary symmetric channel, q = 3): a local test direction gives
     D(PW||U)/D(P||U) > (1-lambda)^2 for several lambda.
"""

import math
from fractions import Fraction as Fr

import numpy as np
from scipy.optimize import minimize, minimize_scalar

W = np.array([[23, 12, 9, 12], [12, 23, 12, 9], [9, 12, 23, 12], [12, 9, 12, 23]], dtype=float) / 56
U = np.full(4, 0.25)


def D(p, q):
    m = p > 0
    return float((p[m] * np.log(p[m] / q[m])).sum())


def main():
    print("1. eigenvalues:", np.round(np.sort(np.linalg.eigvalsh(W))[::-1], 12), " row sums", W.sum(1))

    Wf = [[Fr(23, 56), Fr(12, 56), Fr(9, 56), Fr(12, 56)]]
    rows = [[Wf[0][(j - i) % 4] for j in range(4)] for i in range(4)]
    f = [7 ** 4, 5 ** 4, 4 ** 4, 5 ** 4]
    Wfv = [sum(rows[i][j] * f[j] for j in range(4)) for i in range(4)]
    lhs = sum(x ** 5 for x in Wfv) / 4                       # ||Wf||_5^5
    rhs = (Fr(7 ** 5 + 2 * 5 ** 5 + 4 ** 5, 4)) ** 4          # ||f||_{5/4}^5 = (E f^{5/4})^4
    print(f"2. ||Wf||_5^5 - ||f||_(5/4)^5 = {float(lhs - rhs):.6e}  (relative {float(lhs / rhs - 1):.3e}); "
          f"exact positive: {lhs > rhs}")
    assert lhs > rhs

    # Stable divergence to the uniform law: D(P||U) = E_U[phi(f-1)], phi(t) = (1+t)ln(1+t) - t, with
    # f = P/U recentred to mean exactly 1 (a naive sum loses ~1e-16 absolute, which is visible when
    # D ~ 1e-11; an earlier naive run reported a spurious 0.0625044 from P within 1e-5 of U).
    def phi(t):
        return np.where(np.abs(t) < 1e-3, t ** 2 / 2 - t ** 3 / 6 + t ** 4 / 12 - t ** 5 / 20,
                        (1 + t) * np.log1p(np.maximum(t, -1 + 1e-300)) - t)

    def Du(fv):
        t = fv - fv.mean()
        return float(phi(t).mean())

    rng = np.random.default_rng(5)
    best = 0.0
    for _ in range(300):
        x0 = rng.normal(scale=rng.choice([0.01, 0.3, 3.0]), size=4)

        def neg(x):
            fv = 4 * np.exp(x - x.max()) / np.exp(x - x.max()).sum()   # f = P/U
            d = Du(fv)
            return 0.0 if d < 1e-9 else -Du(W @ fv) / d

        r = minimize(neg, x0, method="Nelder-Mead", options={"xatol": 1e-12, "fatol": 1e-15, "maxiter": 4000})
        best = max(best, -r.fun)
    print(f"3. numerical sup D(PW||U)/D(P||U) = {best:.10f}   (1/16 = {1 / 16:.10f})")

    def rho2(q):
        q = np.abs(q) / np.abs(q).sum()
        J = q[:, None] * W
        qy = J.sum(0)
        B = J / np.sqrt(q[:, None] * qy[None, :])
        return np.linalg.svd(B, compute_uv=False)[1] ** 2

    eta = max(-minimize(lambda x: -rho2(np.exp(x)), rng.normal(size=4), method="Nelder-Mead").fun
              for _ in range(50))
    print(f"   eta_chi2(W) >= {eta:.6f}   (claimed >= 7/64 = {7 / 64:.6f})")

    # 4. fourth-order coefficients
    rho, lam = 0.25, 1 / 7
    u = math.sqrt(2) * np.array([1.0, 0.0, -1.0, 0.0])
    e3 = np.array([1.0, -1.0, 1.0, -1.0])     # unit norm in L2(U)
    c = 1.0                                   # u^2 - 1 = e3
    kappa = float((u ** 4).mean())
    CKL = rho ** 2 / 24 * (3 * rho ** 2 * (1 - lam) ** 2 / (rho ** 2 - lam ** 2) * c ** 2 - 2 * (1 - rho ** 2) * kappa)
    B4 = rho ** 4 / 4 * (lam - rho ** 2) * (1 - lam) / (rho ** 2 - lam ** 2) * c ** 2

    def coef(F, eps=2e-2):
        return (F(eps) + F(-eps)) / (2 * eps ** 4)   # kills odd orders; error O(eps^2)

    def kl_coef(t):
        # P = U f, and (PW)(y) = U(y) (W f)(y) since W is symmetric
        def G(e):
            fP = 1 + e * u + e * e * t * e3
            return D(U * (W @ fP), U) - rho ** 2 * D(U * fP, U)
        return coef(G)

    r = minimize_scalar(lambda t: -kl_coef(t), bounds=(-2, 2), method="bounded")
    print(f"4. C_KL^*: numerical {-r.fun:.6e} at t={r.x:.4f}; formula {CKL:.6e} "
          f"(t* formula {rho ** 2 * (1 - lam) / (2 * (rho ** 2 - lam ** 2)) * c:.4f})")

    def hc_coef(t, s):
        q = 1 + s
        p = 1 + rho ** 2 * s

        def F(e):
            fv = 1 + e * u + e * e * t * e3
            nq = (U * (W @ fv) ** q).sum() ** (1 / q)
            np_ = (U * fv ** p).sum() ** (1 / p)
            return (math.log(nq) - math.log(np_)) / (q - 1)
        return coef(F, eps=1e-2)

    for s in (0.5, 1.0, 4.0, 10.0):
        r = minimize_scalar(lambda t: -hc_coef(t, s), bounds=(-3, 3), method="bounded")
        formula = rho ** 2 * CKL * s * s + B4 * s + CKL
        print(f"   s={s:<5} C_HC^*: numerical {-r.fun:.6e}, formula {formula:.6e}")

    # 5. ternary symmetric channel at uniform input, local direction u = (2,-1,-1)
    for lmb in (0.3, 0.9, 1.2, 1.5):
        Wq = (1 - lmb) * np.eye(3) + lmb / 3 * np.ones((3, 3))
        Uq = np.full(3, 1 / 3)
        best = 0.0
        for e in np.linspace(-0.49, 0.99, 300):
            P = Uq * (1 + e * np.array([2.0, -1.0, -1.0]) / 2)
            if P.min() <= 0 or abs(e) < 1e-6:
                continue
            best = max(best, D(P @ Wq, Uq) / D(P, Uq))
        print(f"5. q=3 lambda={lmb}: max ratio on the line {best:.6f} vs (1-lambda)^2 = {(1 - lmb) ** 2:.6f}")


if __name__ == "__main__":
    main()
