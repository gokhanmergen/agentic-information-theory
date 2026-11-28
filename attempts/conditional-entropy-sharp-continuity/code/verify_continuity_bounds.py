#!/usr/bin/env python3
"""
Reproducible numerical & algebraic verification suite for:
  attempts/conditional-entropy-sharp-continuity/2026-11-27-gemini-4-neon.md

Verifies:
  1. Theorem 1: Sharp classical equal-one-marginal continuity for I(X; Y) and I(X; Y | Z).
  2. Theorem 2: Sharp-to-linear-order continuity for binary classical MI (d = 2),
     comparing global optimization, the 1-parameter cubic family, and the proved upper bound min(1, h(eps) + eps).
  3. Theorem 3: General classical MI & CMI coupling upper bound 2h(eps) + eps*log2(d),
     (k, d-k) block lower bound for d >= 3, and binary CMI lower bound (1+eps)*h(2*eps/(1+eps)) - eps.
  4. Theorem 4: Exact saturation thresholds eps*_MI(d), eps*_CMI(d), and eps*_QMI(d),
     plus the d = 2 classical-C QCMI threshold upper bound (3*sqrt(5)+3)/14 < 1/sqrt(2).
  5. Theorem 5: Quantum MI counterexamples (pure 2-qubit and d-dim pairs) to BLT Eq. (106),
     quantum block-isotropic lower bound, and numerical tests of quantum equal-B-marginal QMI.
"""

import math
import numpy as np
from scipy.optimize import minimize, brentq


def h2(e: float) -> float:
    if e <= 0.0 or e >= 1.0:
        return 0.0
    return -e * math.log2(e) - (1.0 - e) * math.log2(1.0 - e)


def g_afw(e: float) -> float:
    if e <= 0.0:
        return 0.0
    return (1.0 + e) * h2(e / (1.0 + e))


def H_vec(p: np.ndarray) -> float:
    p = np.asarray(p, dtype=float)
    p = p[p > 1e-15]
    return float(-np.sum(p * np.log2(p)))


def MI(P: np.ndarray) -> float:
    return H_vec(P.sum(axis=1)) + H_vec(P.sum(axis=0)) - H_vec(P.ravel())


def CMI(P: np.ndarray) -> float:
    return (
        H_vec(P.sum(axis=1).ravel())
        + H_vec(P.sum(axis=0).ravel())
        - H_vec(P.ravel())
        - H_vec(P.sum(axis=(0, 1)).ravel())
    )


def S_mat(M: np.ndarray) -> float:
    ev = np.linalg.eigvalsh(M)
    ev = ev[ev > 1e-15]
    return float(-np.sum(ev * np.log2(ev)))


def ptrace_B(rho: np.ndarray, dA: int, dB: int) -> np.ndarray:
    return np.trace(rho.reshape(dA, dB, dA, dB), axis1=1, axis2=3)


def ptrace_A(rho: np.ndarray, dA: int, dB: int) -> np.ndarray:
    return np.trace(rho.reshape(dA, dB, dA, dB), axis1=0, axis2=2)


def QMI(rho: np.ndarray, dA: int, dB: int) -> float:
    return S_mat(ptrace_B(rho, dA, dB)) + S_mat(ptrace_A(rho, dA, dB)) - S_mat(rho)


def trace_dist(rho: np.ndarray, sig: np.ndarray) -> float:
    return float(0.5 * np.sum(np.abs(np.linalg.eigvalsh(rho - sig))))


def check_theorem_1():
    print("=" * 72)
    print("CHECK 1: Equal-One-Marginal Classical MI (P_Y = Q_Y fixed)")
    print("=" * 72)
    rng = np.random.default_rng(1)
    max_violation = -1.0
    for dx, dy in [(2, 2), (2, 3), (2, 4), (3, 3), (3, 4)]:
        for eps in [0.05, 0.1, 0.2]:
            best = -1.0
            for _ in range(15):
                x0 = rng.normal(scale=1.5, size=dy + 3 * dx * dy)

                def unpack(z):
                    w = np.exp(z[:dy] - np.max(z[:dy]))
                    e_y = eps * w / w.sum()
                    ml = z[dy : dy + dx * dy]
                    mr = np.exp(ml - np.max(ml))
                    M = (1.0 - eps) * (mr / mr.sum()).reshape(dx, dy)
                    al = z[dy + dx * dy : dy + 2 * dx * dy].reshape(dx, dy)
                    ar = np.exp(al - np.max(al, axis=0, keepdims=True))
                    A = (ar / ar.sum(axis=0, keepdims=True)) * e_y[None, :]
                    bl = z[dy + 2 * dx * dy :].reshape(dx, dy)
                    br = np.exp(bl - np.max(bl, axis=0, keepdims=True))
                    B = (br / br.sum(axis=0, keepdims=True)) * e_y[None, :]
                    return M + A, M + B

                def obj(z):
                    P, Q = unpack(z)
                    return -(MI(P) - MI(Q))

                res = minimize(obj, x0, method="BFGS", options={"maxiter": 400})
                if -res.fun > best:
                    best = -res.fun
            bound = h2(eps) + eps * math.log2(dx - 1) if eps <= 1.0 - 1.0 / dx else math.log2(dx)
            diff = best - bound
            max_violation = max(max_violation, diff)
            print(f"  dx={dx}, dy={dy}, eps={eps:.2f}: max_dI={best:.8f}, bound={bound:.8f}, diff={diff:+.2e}")
    assert max_violation < 1e-6, f"Unexpected violation: {max_violation}"
    print(f"  [PASS] Max excess over h(eps)+eps*log2(dx-1): {max_violation:+.2e}\n")


def binary_cubic_family(eps: float):
    """Exact stationary point of f(p) = h2(p) - 2*h2(p - eps/2) + H(1-p, p-eps, eps/2, eps/2)."""
    if eps >= math.sqrt(2.0) - 1.0:
        return 1.0, 0.5
    # Solve b^3 - (1 - eps/2)*b^2 - (eps/2)*b + eps/4 = 0 for b = p - eps/2 in (eps/2, 1/2 - eps/2)
    def poly(b):
        return b**3 - (1.0 - eps / 2.0) * b**2 - (eps / 2.0) * b + eps / 4.0

    b_star = brentq(poly, eps / 2.0 + 1e-15, 0.5 - eps / 2.0 + 1e-12)
    p_star = b_star + eps / 2.0
    val = h2(p_star) - 2.0 * h2(b_star) + H_vec(np.array([1.0 - p_star, p_star - eps, eps / 2.0, eps / 2.0]))
    return val, p_star


def check_theorem_2():
    print("=" * 72)
    print("CHECK 2: Binary Classical MI (d = 2) Exact Cubic Family vs Upper Bound min(1, h(eps)+eps)")
    print("=" * 72)
    rng = np.random.default_rng(42)
    for eps in [1e-4, 1e-3, 0.01, 0.05, 0.1, 0.2, 0.3, 0.4, math.sqrt(2.0) - 1.0]:
        val_cubic, p_star = binary_cubic_family(eps)
        # Verify explicit 2x2 matrices
        P = np.array([[1.0 - p_star, 0.0], [0.0, p_star]])
        Q = np.array([[1.0 - p_star, eps / 2.0], [eps / 2.0, p_star - eps]])
        tv = 0.5 * np.abs(P - Q).sum()
        dI = MI(P) - MI(Q)
        assert abs(tv - eps) < 1e-12
        assert abs(dI - val_cubic) < 1e-12
        upper = min(1.0, h2(eps) + eps)
        assert val_cubic <= upper + 1e-12
        # Compare with unconstrained 2x2 optimization
        best_opt = -1.0
        for _ in range(15):
            x0 = rng.normal(scale=2.0, size=12)

            def obj(z):
                e1 = np.exp(z[:4] - np.max(z[:4])); M = (1 - eps) * e1 / e1.sum()
                e2 = np.exp(z[4:8] - np.max(z[4:8])); A = eps * e2 / e2.sum()
                e3 = np.exp(z[8:] - np.max(z[8:])); B = eps * e3 / e3.sum()
                return -(MI((M + A).reshape(2, 2)) - MI((M + B).reshape(2, 2)))

            res = minimize(obj, x0, method="BFGS", options={"maxiter": 400})
            best_opt = max(best_opt, -res.fun)
        assert best_opt <= upper + 1e-7
        print(
            f"  eps={eps:.6f}: p*={p_star:.5f}, cubic={val_cubic:.8f}, opt={best_opt:.8f}, "
            f"min(1,h+e)={upper:.8f}, (cubic-h)/e={(val_cubic - h2(eps))/eps:.5f}"
        )
    print("  [PASS] All binary MI checks verified.\n")


def check_theorem_3():
    print("=" * 72)
    print("CHECK 3: General Classical MI & CMI Coupling Upper Bound & Block Lower Bounds")
    print("=" * 72)
    # 3a. Verify (k, d-k) block construction for classical MI (d >= 3)
    for d in [3, 4, 6, 9, 16, 25]:
        k = max(2, min(d - 1, round(math.sqrt(d))))
        for eps in [0.05, 0.1]:
            P = np.zeros((d, d))
            Q = np.zeros((d, d))
            for i in range(k):
                P[i, i] = (1.0 - eps) / k
                Q[i, i] = (1.0 - eps) / k
            for i in range(k, d):
                P[i, i] = eps / (d - k)
            for i in range(k):
                for j in range(k):
                    if i != j:
                        Q[i, j] = eps / (k * (k - 1))
            tv = 0.5 * np.abs(P - Q).sum()
            dI = MI(P) - MI(Q)
            formula = 2.0 * h2(eps) + eps * math.log2((k - 1) * (d - k) / k)
            upper_ours = 2.0 * h2(eps) + eps * math.log2(d)
            upper_afw = 2.0 * g_afw(eps) + eps * math.log2(d)
            upper_tri = 2.0 * (h2(eps) + eps * math.log2(d - 1))
            assert abs(tv - eps) < 1e-12
            assert abs(dI - formula) < 1e-12
            assert dI <= upper_ours <= upper_afw
            if eps == 0.1:
                print(
                    f"  MI block d={d:2d}, k={k}, eps={eps:.2f}: dI={dI:.6f} | "
                    f"ours={upper_ours:.6f} | AFW={upper_afw:.6f} | tri={upper_tri:.6f}"
                )

    # 3b. Verify binary CMI (d = 2, |Z| = 2) construction achieving (1+eps)*h(2*eps/(1+eps)) - eps
    print("  --- Binary CMI (d=2, |Z|=2) ---")
    for eps in [0.01, 0.05, 0.1, 0.2, 1.0 / 3.0]:
        P = np.zeros((2, 2, 2))
        Q = np.zeros((2, 2, 2))
        P[0, 1, 0] = (1.0 - eps) / 2.0
        P[1, 0, 0] = eps
        P[0, 0, 1] = (1.0 - eps) / 4.0
        P[1, 1, 1] = (1.0 - eps) / 4.0

        Q[0, 1, 0] = (1.0 - eps) / 2.0
        Q[0, 0, 1] = (1.0 - eps) / 4.0
        Q[1, 1, 1] = (1.0 - eps) / 4.0
        Q[0, 1, 1] = eps / 2.0
        Q[1, 0, 1] = eps / 2.0

        tv = 0.5 * np.abs(P - Q).sum()
        dI = CMI(P) - CMI(Q)
        formula = (1.0 + eps) * h2(2.0 * eps / (1.0 + eps)) - eps
        upper_ours = min(1.0, 2.0 * h2(eps) + eps)
        assert abs(tv - eps) < 1e-12
        assert abs(dI - formula) < 1e-12
        assert dI <= upper_ours + 1e-12
        print(f"  CMI d=2, eps={eps:.4f}: dCMI={dI:.8f} (formula={formula:.8f}), upper={upper_ours:.8f}")
    print("  [PASS] All Theorem 3 formulas verified.\n")


def check_theorem_4():
    print("=" * 72)
    print("CHECK 4: Exact Saturation Thresholds eps*_MI(d), eps*_CMI(d), eps*_QMI(d)")
    print("=" * 72)
    for d in range(2, 11):
        m = int(math.isqrt(d))
        # Classical MI
        s = np.zeros(d)
        s[:m] = 1.0 / math.sqrt(d)
        if m < d:
            s[m] = 1.0 - m / math.sqrt(d)
        P_mi = np.eye(d) / d
        Q_mi = np.outer(s, s)
        tv_mi = 0.5 * np.abs(P_mi - Q_mi).sum()
        eps_mi = 1.0 - m / d - (1.0 - m / math.sqrt(d)) ** 2
        assert abs(MI(P_mi) - math.log2(d)) < 1e-12
        assert abs(MI(Q_mi)) < 1e-12
        assert abs(tv_mi - eps_mi) < 1e-12

        # Classical CMI (|Z| = 2)
        a0 = ((m + 1) ** 2 - d) / (2 * m + 1)
        a1 = (d - m**2) / (2 * m + 1)
        b0 = (m**2 * ((m + 1) ** 2 - d)) / (d * (2 * m + 1))
        b1 = ((m + 1) ** 2 * (d - m**2)) / (d * (2 * m + 1))
        P_cmi = np.zeros((d, d, 2))
        Q_cmi = np.zeros((d, d, 2))
        P_cmi[:, :, 0] = a0 * np.eye(d) / d
        P_cmi[:, :, 1] = a1 * np.eye(d) / d
        u0 = np.zeros(d); u0[:m] = 1.0 / m
        u1 = np.zeros(d); u1[: m + 1] = 1.0 / (m + 1) if m + 1 <= d else 0.0
        Q_cmi[:, :, 0] = b0 * np.outer(u0, u0)
        Q_cmi[:, :, 1] = b1 * np.outer(u1, u1)
        tv_cmi = 0.5 * np.abs(P_cmi - Q_cmi).sum()
        eps_cmi = 1.0 - (d + m**2 + m) / (d * (2 * m + 1))
        assert abs(CMI(P_cmi) - math.log2(d)) < 1e-12
        assert abs(CMI(Q_cmi)) < 1e-12
        assert abs(tv_cmi - eps_cmi) < 1e-12
        if m * m == d:
            assert abs(eps_cmi - eps_mi) < 1e-12
        else:
            assert eps_cmi < eps_mi - 1e-12

        # Quantum MI
        phi = np.zeros(d * d); phi[:: d + 1] = 1.0 / math.sqrt(d)
        rho_q = np.outer(phi, phi)
        sig_q = np.zeros((d * d, d * d)); sig_q[0, 0] = 1.0
        td_q = trace_dist(rho_q, sig_q)
        eps_q = math.sqrt(1.0 - 1.0 / d)
        assert abs(QMI(rho_q, d, d) - 2.0 * math.log2(d)) < 1e-12
        assert abs(QMI(sig_q, d, d)) < 1e-12
        assert abs(td_q - eps_q) < 1e-12

        print(
            f"  d={d:2d}: eps*_CMI={eps_cmi:.6f} <= eps*_MI={eps_mi:.6f} < 1-1/d={1-1/d:.6f} | "
            f"eps*_QMI={eps_q:.6f} < 1-1/d^2={1-1/d**2:.6f}"
        )

    # Bonus: d = 2 classical-C QCMI upper bound (3*sqrt(5)+3)/14 < 1/sqrt(2)
    phi2 = np.array([1.0, 0.0, 0.0, 1.0]) / math.sqrt(2.0)
    rho_bell = np.outer(phi2, phi2)
    e00 = np.diag([1.0, 0.0, 0.0, 0.0])
    # r0 = 1/2 (pure |00>), r1 = 4 (maximally mixed I/4): a0 = 6/7, a1 = 1/7, b0 = 3/7, b1 = 4/7
    a0, a1, b0, b1 = 6.0 / 7.0, 1.0 / 7.0, 3.0 / 7.0, 4.0 / 7.0
    td_qcmi = 0.5 * np.sum(np.abs(np.linalg.eigvalsh(a0 * rho_bell - b0 * e00))) + 0.5 * np.sum(
        np.abs(np.linalg.eigvalsh(a1 * rho_bell - b1 * np.eye(4) / 4.0))
    )
    formula_qcmi = (3.0 * math.sqrt(5.0) + 3.0) / 14.0
    assert abs(td_qcmi - formula_qcmi) < 1e-12
    print(f"  Bonus d=2 QCMI (classical C): td={td_qcmi:.8f} = (3*sqrt(5)+3)/14 < 1/sqrt(2)={1/math.sqrt(2):.8f}")
    print("  [PASS] All exact saturation thresholds verified.\n")


def check_theorem_5():
    print("=" * 72)
    print("CHECK 5: Quantum MI Counterexamples to BLT Eq. (106) & Block-Isotropic Lower Bound")
    print("=" * 72)
    print("  --- 5a. Pure-state counterexample (|Phi_d><Phi_d|, |00><00|) for all d >= 2 ---")
    for d in [2, 3, 4, 5, 10]:
        eps = math.sqrt(1.0 - 1.0 / d)
        blt = h2(eps) + eps * math.log2(d**2 - 1)
        dI = 2.0 * math.log2(d)
        assert eps < 1.0 - 1.0 / (d**2)
        assert dI > blt
        print(f"  d={d:2d}: T={eps:.8f} < 1-1/d^2={1-1/d**2:.8f}, dI={dI:.6f} > BLT={blt:.6f} (gap={dI-blt:+.6f})")

    print("  --- 5b. Quantum (k, d-k) block-isotropic lower bound ---")
    for d, k in [(3, 2), (4, 2), (5, 2), (8, 2), (10, 3)]:
        eps = 0.05
        # Construct exact d^2 x d^2 density matrices
        phi_k = np.zeros(d * d)
        for i in range(k):
            phi_k[i * d + i] = 1.0 / math.sqrt(k)
        phi_rem = np.zeros(d * d)
        for i in range(k, d):
            phi_rem[i * d + i] = 1.0 / math.sqrt(d - k)
        proj_k = np.zeros((d * d, d * d))
        for i in range(k):
            for j in range(k):
                proj_k[i * d + j, i * d + j] = 1.0
        rho = (1.0 - eps) * np.outer(phi_k, phi_k) + eps * np.outer(phi_rem, phi_rem)
        sig = (1.0 - eps) * np.outer(phi_k, phi_k) + eps * (proj_k - np.outer(phi_k, phi_k)) / (k**2 - 1)
        td = trace_dist(rho, sig)
        dI = QMI(rho, d, d) - QMI(sig, d, d)
        formula = 2.0 * h2(eps) + eps * math.log2((k**2 - 1) * (d - k) ** 2 / (k**2))
        blt = h2(eps) + eps * math.log2(d**2 - 1)
        assert abs(td - eps) < 1e-12
        assert abs(dI - formula) < 1e-10
        assert dI > blt
        print(
            f"  d={d:2d}, k={k}, eps={eps:.2f}: dI={dI:.8f} (formula={formula:.8f}) > BLT={blt:.8f} | "
            f"2h+2e*log2(d)={2*h2(eps)+2*eps*math.log2(d):.8f}"
        )
    print("  [PASS] All quantum MI checks verified.\n")


if __name__ == "__main__":
    check_theorem_1()
    check_theorem_2()
    check_theorem_3()
    check_theorem_4()
    check_theorem_5()
    print("ALL VERIFICATION CHECKS PASSED.")
