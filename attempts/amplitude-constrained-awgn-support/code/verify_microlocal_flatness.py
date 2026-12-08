"""Reproducible verification script for the microlocal optimal-weight flatness
and A^(4/3) support lower bound, MMSE-profile transition slope identity, and
strict boundary-atom mass dominance.

Requires only Python stdlib, numpy, and scipy.
"""

import json
import math
from math import comb, factorial
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq


def verify_operator_identity():
    """Verify d/ds V_s(y) = sum_{j=1}^m (Phi^(j)(y)/j!) Q_j(D_s) V_s(y)
    to machine precision for polynomial degrees m = 2, 4, 6, 8.
    """
    rng = np.random.default_rng(20261206)
    max_err = 0.0
    for deg in (2, 4, 6, 8):
        coeffs = rng.normal(scale=0.15, size=deg + 1)
        xs = np.array([-0.8, -0.25, 0.3, 0.9])
        ws = np.array([0.4, -0.7, 0.5, -0.2])
        y0 = -0.37
        s0 = 0.29

        def phi_d(y, k):
            val = 0.0
            for p in range(k, deg + 1):
                f = 1
                for r in range(k):
                    f *= (p - r)
                val += coeffs[p] * f * (y ** (p - k))
            return val

        M = deg + 2
        jet_P1 = np.array([phi_d(y0, k + 1) for k in range(M)])

        def jet_mul(a, b):
            out = np.zeros(M)
            for n in range(M):
                for k in range(n + 1):
                    out[n] += comb(n, k) * a[k] * b[n - k]
            return out

        def jet_deriv(a):
            out = np.zeros(M)
            out[:-1] = a[1:]
            return out

        def apply_Ds(jf):
            return jet_deriv(jf) + s0 * jet_mul(jet_P1, jf)

        # Build jet of V_s(y0 + h) = sum_i w_i K(y0 + h, x_i, s0)
        jet_V = np.zeros(M)
        lhs = 0.0
        for x0, w0 in zip(xs, ws):
            jet_E = np.zeros(M)
            jet_E[0] = -0.5 * (y0 - x0) ** 2 + s0 * (phi_d(x0, 0) - phi_d(y0, 0))
            jet_E[1] = -(y0 - x0) - s0 * phi_d(y0, 1)
            jet_E[2] = -1.0 - s0 * phi_d(y0, 2)
            for k in range(3, M):
                jet_E[k] = -s0 * phi_d(y0, k)
            jet_K = np.zeros(M)
            jet_K[0] = math.exp(jet_E[0]) / math.sqrt(2.0 * math.pi)
            for n in range(1, M):
                jet_K[n] = sum(
                    comb(n - 1, k) * jet_E[n - k] * jet_K[k] for k in range(n)
                )
            jet_V += w0 * jet_K
            lhs += w0 * (phi_d(x0, 0) - phi_d(y0, 0)) * jet_K[0]

        Q_jets = [jet_V, apply_Ds(jet_V)]
        for j in range(1, deg):
            Q_jets.append(apply_Ds(Q_jets[j]) + j * Q_jets[j - 1])

        rhs = sum(phi_d(y0, j) / factorial(j) * Q_jets[j][0] for j in range(1, deg + 1))
        err = abs(lhs - rhs) / max(1.0, abs(lhs))
        max_err = max(max_err, err)
        assert err < 1e-13, f"Operator identity failed for deg={deg}: err={err}"
    print(f"[PASS] Operator identity verified for deg=2,4,6,8 (max rel err = {max_err:.2e})")


def verify_admissible_polynomials_and_constants():
    """Construct explicit even polynomials P(u) satisfying Claim 1 and verify
    convergence of (1/(2*pi)) * int_{-1}^1 sqrt(P(u)) du to (3/4)^(4/3) * pi^(-2/3).
    """
    alpha_star = (3.0 * math.pi / 4.0) ** (2.0 / 3.0)
    c_star = (3.0 / 4.0) ** (4.0 / 3.0) * (math.pi ** (-2.0 / 3.0))
    c_old_codex = 0.25 * (math.pi / 4.0) ** (1.0 / 3.0)
    c_quad_gabor = 0.25 * (math.pi / 2.0) ** (1.0 / 3.0)

    print(f"  alpha_* = (3*pi/4)^(2/3) = {alpha_star:.10f}")
    print(f"  Prior constant (2026-12-03) = {c_old_codex:.10f}")
    print(f"  Quadratic + Gabor constant  = {c_quad_gabor:.10f}")
    print(f"  Extremal constant c_*       = {c_star:.10f} (+{(c_star/c_old_codex - 1)*100:.2f}%)")

    # Verify closed-form stretched-exponential integral for 0 < beta <= alpha_*
    max_int_err = 0.0
    for beta in np.linspace(0.05, alpha_star, 20):
        s_beta = (beta / alpha_star) ** 1.5
        u_break = 1.0 - s_beta
        pts = sorted({0.0, -u_break, u_break})
        num_val, _ = quad(
            lambda u: math.sqrt(min(alpha_star * (1.0 - abs(u)) ** (2.0 / 3.0), beta)),
            -1.0,
            1.0,
            points=pts,
            epsabs=1e-13,
            epsrel=1e-13,
        )
        num_val /= 2.0 * math.pi
        closed = (math.sqrt(beta) / math.pi) * (1.0 - (beta ** 1.5) / (3.0 * math.pi))
        err = abs(num_val - closed)
        max_int_err = max(max_int_err, err)
        assert err < 1e-12, f"Closed-form integral mismatch at beta={beta}: {err}"
    print(f"[PASS] Stretched-exponential closed form verified (max err = {max_int_err:.2e})")

    # Explicitly construct admissible even polynomials P(u) via odd Chebyshev fit
    # of psi'_{alpha_*, sigma}(u) on [-1, 1], then integrating with P(1) = 0.
    u_grid = np.linspace(0.0, 1.0, 20001)
    configs = [
        (2, 0.0),
        (40, 0.05),
        (120, 0.015),
        (360, 0.005),
    ]
    prev_val = 0.0
    for deg, sigma in configs:
        if deg == 2:
            alpha1 = (math.pi / 2.0 - 1e-4) ** (2.0 / 3.0)
            P_vals = alpha1 * (1.0 - u_grid ** 2)
            Pp_vals = -2.0 * alpha1 * u_grid
            P_p1 = -2.0 * alpha1
        else:
            n = deg - 1
            k = np.arange(n + 1)
            u_nodes = np.cos(math.pi * (2 * k + 1) / (2 * (n + 1)))
            d_nodes = np.sqrt(1.0 + sigma ** 2) - np.sqrt(u_nodes ** 2 + sigma ** 2)
            psip_nodes = (
                -(2.0 / 3.0)
                * alpha_star
                * ((d_nodes + sigma) ** (-1.0 / 3.0))
                * u_nodes
                / np.sqrt(u_nodes ** 2 + sigma ** 2)
            )
            cheb_Q = np.polynomial.chebyshev.Chebyshev.fit(
                u_nodes, psip_nodes, deg=n, domain=[-1.0, 1.0]
            )
            coef = cheb_Q.coef.copy()
            coef[0::2] = 0.0  # enforce exact oddness
            cheb_Q = np.polynomial.chebyshev.Chebyshev(coef, domain=[-1.0, 1.0])
            cheb_P = cheb_Q.integ()
            cP = cheb_P.coef.copy()
            cP[0] -= cheb_P(1.0)
            cheb_P = np.polynomial.chebyshev.Chebyshev(cP, domain=[-1.0, 1.0])
            P_vals = cheb_P(u_grid)
            P_vals[-1] = 0.0
            Pp_vals = cheb_Q(u_grid)
            P_p1 = float(cheb_Q(1.0))

        theta = float(np.max(np.abs(Pp_vals) * np.sqrt(np.maximum(P_vals, 0.0))))
        target_theta = math.pi / 2.0 - 1e-4
        scale = (target_theta / theta) ** (2.0 / 3.0)
        P_vals *= scale
        Pp_vals *= scale
        P_p1 *= scale
        theta = float(np.max(np.abs(Pp_vals) * np.sqrt(np.maximum(P_vals, 0.0))))

        assert theta < math.pi / 2.0, f"theta >= pi/2 for deg={deg}: {theta}"
        assert P_p1 < 0.0
        assert np.all(P_vals[:-1] > 0.0)
        const_val = float(np.trapezoid(np.sqrt(np.maximum(P_vals, 0.0)), u_grid) / math.pi)
        assert const_val > prev_val
        prev_val = const_val
        print(
            f"  deg={deg:3d}: theta(P)={theta:.6f} (< pi/2={math.pi/2:.6f}), "
            f"P'(1)={P_p1:+.4f}, c(P)={const_val:.6f} ({const_val/c_star*100:.2f}% of c_*)"
        )
    assert prev_val > 0.309, f"Expected deg=360 polynomial constant > 0.309, got {prev_val}"
    print("[PASS] Admissible even polynomials constructed and verified")


def verify_mmse_identity_and_boundary_dominance():
    """Verify Claim 4 (MMSE-profile transition slope identity) and Claim 5
    (strict boundary-atom mass dominance m_K > m_{K-1}) on transition data
    and the ternary branch.
    """
    data_path = (
        Path(__file__).resolve().parent
        / "transition-table"
        / "data"
        / "hp_transitions.json"
    )
    data = json.loads(data_path.read_text())

    # 1. Verify Claim 5 across all 31 transitions (K = 2..32)
    min_ratio = float("inf")
    for entry in data:
        st = entry["state_at_transition"]
        K = st["K"]
        if K < 3:
            continue
        pos_m = [float(x) for x in st["pos_masses"]]
        m_K = pos_m[-1]
        m_prev = float(st["w0"]) if K == 3 else pos_m[-2]
        assert m_K > m_prev, f"Boundary dominance failed at K={K}: {m_K} <= {m_prev}"
        min_ratio = min(min_ratio, m_K / m_prev)
    print(f"[PASS] Boundary-atom mass dominance m_K > m_{{K-1}} verified for K=3..32 (min ratio = {min_ratio:.6f})")

    # 2. Verify Claim 5 (w_A < 1/3) along the ternary branch A in [1.7, 8.0]
    y = np.arange(-16.0, 16.001, 0.02)
    h = 0.02
    phi0 = np.exp(-0.5 * y ** 2) / math.sqrt(2.0 * math.pi)
    max_wA = 0.0
    for A in np.linspace(1.7, 8.0, 32):
        cA = 0.5 * (np.exp(A * y - 0.5 * A ** 2) + np.exp(-A * y - 0.5 * A ** 2))
        phiA = np.exp(-0.5 * (y - A) ** 2) / math.sqrt(2.0 * math.pi)

        def fw(w):
            lnM = np.log(w + (1.0 - w) * cA)
            return -float(np.sum(phi0 * lnM) * h) - (0.5 * A ** 2 - float(np.sum(phiA * lnM) * h))

        assert fw(1.0 / 3.0) < 0.0, f"F'(1/3) not negative at A={A}"
        wA = brentq(fw, 1e-12, 1.0 / 3.0, xtol=1e-13)
        assert wA < 1.0 / 3.0
        max_wA = max(max_wA, wA)
    print(f"[PASS] Ternary bound w_A < 1/3 and F'(1/3) < 0 verified on A in [1.7, 8.0] (max w_A = {max_wA:.6f})")

    # 3. Verify Claim 4: compare A_0 * s'(A_0) from MMSE-profile int mu_0 dP_dot
    #    against direct implicit derivative F_{tA} - F_{tu} F_{uu}^{-1} F_{uA} for K=2..11
    max_mmse_rel_err = 0.0
    for entry in data[:10]:
        st = entry["state_at_transition"]
        K = st["K"]
        odd = K % 2
        A = float(st["A"])
        w0 = float(st["w0"]) if odd else 0.0
        pos_a = [float(x) for x in st["pos_atoms"]]
        pos_m = [float(x) for x in st["pos_masses"]]
        weights = ([w0] if odd else []) + [2.0 * m for m in pos_m]
        radii = ([0.0] if odd else []) + pos_a

        L = A + 14.0
        hq = 0.02
        yq = np.arange(-L, L + hq / 2.0, hq)
        p0 = np.exp(-0.5 * yq ** 2) / math.sqrt(2.0 * math.pi)

        G, dG = [], []
        for r in radii:
            if r == 0.0:
                G.append(np.ones_like(yq))
                dG.append(np.zeros_like(yq))
            else:
                e1 = np.exp(r * yq - 0.5 * r ** 2)
                e2 = np.exp(-r * yq - 0.5 * r ** 2)
                G.append(0.5 * (e1 + e2))
                dG.append(0.5 * ((yq - r) * e1 + (-yq - r) * e2))
        M = sum(w * g for w, g in zip(weights, G))
        py = p0 * M
        lnM = np.log(M)

        dp_u = [p0 * (G[j] - G[-1]) for j in range(len(weights) - 1)]
        dp_u += [p0 * weights[j] * dG[j] for j in range(odd, len(radii) - 1)]
        dp_A = p0 * weights[-1] * dG[-1]
        dp_t = p0 * (1.0 - G[-1]) if not odd else 0.5 * w0 * (yq ** 2 - 1.0) * p0

        # i'(A) and i''(a_j)
        zA = yq - A
        i1A = A - float(np.sum(zA * np.exp(-0.5 * zA ** 2) / math.sqrt(2.0 * math.pi) * lnM) * hq)
        i2_radii = []
        for j in range(odd, len(radii) - 1):
            r = radii[j]
            z = yq - r
            ker2 = (z ** 2 - 1.0) * np.exp(-0.5 * z ** 2) / math.sqrt(2.0 * math.pi)
            i2_radii.append(1.0 - float(np.sum(ker2 * lnM) * hq))

        dim_u = len(dp_u)
        F_uu = np.zeros((dim_u, dim_u))
        F_uA = np.zeros(dim_u)
        F_ut = np.zeros(dim_u)
        for i in range(dim_u):
            F_uA[i] = -float(np.sum(dp_u[i] * dp_A / py) * hq)
            F_ut[i] = -float(np.sum(dp_u[i] * dp_t / py) * hq)
            for j in range(dim_u):
                F_uu[i, j] = -float(np.sum(dp_u[i] * dp_u[j] / py) * hq)
        n_w = len(weights) - 1
        for idx, i2 in enumerate(i2_radii):
            F_uu[n_w + idx, n_w + idx] += weights[odd + idx] * i2
        for j in range(n_w):
            F_uA[j] -= i1A

        F_tA = -float(np.sum(dp_t * dp_A / py) * hq) - (i1A if not odd else 0.0)
        if dim_u > 0:
            U_t = -np.linalg.solve(F_uu, F_ut)
            s_prime_direct = F_tA + float(F_uA @ U_t)
            dp_total = dp_t + sum(U_t[i] * dp_u[i] for i in range(dim_u))
        else:
            s_prime_direct = F_tA
            dp_total = dp_t

        # MMSE profile formula: A * s'(A) = int (2*(ln p)'' + ((ln p)')^2) dp_total dy
        Mp = np.zeros_like(yq)
        Mpp = np.zeros_like(yq)
        for w, r in zip(weights, radii):
            if r > 0.0:
                e1 = np.exp(r * yq - 0.5 * r ** 2)
                e2 = np.exp(-r * yq - 0.5 * r ** 2)
                Mp += w * 0.5 * r * (e1 - e2)
                Mpp += w * 0.5 * r ** 2 * (e1 + e2)
        score = -yq + Mp / M
        dscore = -1.0 + Mpp / M - (Mp / M) ** 2
        q_y = 2.0 * dscore + score ** 2
        s_prime_mmse = float(np.sum(q_y * dp_total) * hq) / A

        rel_err = abs(s_prime_mmse - s_prime_direct) / abs(s_prime_direct)
        max_mmse_rel_err = max(max_mmse_rel_err, rel_err)
        assert rel_err < 1e-9, f"MMSE slope mismatch at K={K}: {rel_err}"
    print(f"[PASS] MMSE-profile transition slope identity verified for K=2..11 (max rel err = {max_mmse_rel_err:.2e})")


def main():
    verify_operator_identity()
    verify_admissible_polynomials_and_constants()
    verify_mmse_identity_and_boundary_dominance()
    print("ALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
