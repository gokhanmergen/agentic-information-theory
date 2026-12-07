#!/usr/bin/env python3
"""
Reproducible verification suite for:
  Zero-Rate Error-Exponent Slopes, Spectral Contraction, and Tensorization
  in Two-Terminal Distributed Hypothesis Testing
  (attempts/distributed-hypothesis-testing-exponent/2026-12-06-gemini-4-neon-zero-rate-slope.md)

Checks Claims 1-5 numerically and symbolically (exact identities to machine precision).
Exits with status 0 iff every assertion passes.
"""

import numpy as np
from scipy.optimize import minimize, minimize_scalar, brentq


def kl_bits(p, q):
    p = np.asarray(p, dtype=float)
    q = np.asarray(q, dtype=float)
    mask = p > 1e-15
    return float(np.sum(p[mask] * np.log2(p[mask] / q[mask])))


def kl_nats(p, q):
    p = np.asarray(p, dtype=float)
    q = np.asarray(q, dtype=float)
    mask = p > 1e-15
    return float(np.sum(p[mask] * np.log(p[mask] / q[mask])))


def kl_ber_bits(a, b):
    res = 0.0
    if a > 1e-15:
        res += a * np.log2(a / b)
    if a < 1.0 - 1e-15:
        res += (1.0 - a) * np.log2((1.0 - a) / (1.0 - b))
    return res


def sinkhorn(Q, Px, Py, iters=1000, tol=1e-14):
    A = np.array(Q, dtype=float)
    for _ in range(iters):
        A *= (Px / np.maximum(A.sum(axis=1), 1e-300))[:, None]
        A *= (Py / np.maximum(A.sum(axis=0), 1e-300))[None, :]
        if max(np.max(np.abs(A.sum(axis=1) - Px)), np.max(np.abs(A.sum(axis=0) - Py))) < tol:
            break
    return A


def compute_g(P_yx, Q_yx, r):
    """Exact g(r) = min_{pi_X=r, pi_Y=r P_{Y|X}} D(pi || r Q_{Y|X}) in bits."""
    r = np.asarray(r, dtype=float)
    rQ = r[:, None] * Q_yx
    rY_P = r @ P_yx
    # IPF on positive support of r
    pos = r > 1e-15
    sub_rQ = rQ[pos]
    sub_r = r[pos]
    pi = sinkhorn(sub_rQ, sub_r, rY_P)
    return kl_bits(pi, sub_rQ)


def compute_h(P_yx, Q_yx, Py, r):
    """Exact h(r) = min_{pi_X=r, D(pi_Y||Py) <= D(r P_{Y|X}||Py)} D(pi || r Q_{Y|X}) in bits."""
    r = np.asarray(r, dtype=float)
    kX, kY = P_yx.shape
    rQ = r[:, None] * Q_yx
    rY_P = r @ P_yx
    rY_Q = r @ Q_yx
    rad = kl_bits(rY_P, Py)
    if kl_bits(rY_Q, Py) <= rad + 1e-13:
        return 0.0
    if kY == 2:
        # 1D exact optimization over y1 on the boundary of the KL ball
        def min_kl_y1(y1):
            pi = sinkhorn(rQ, r, np.array([1.0 - y1, y1]))
            return kl_bits(pi, rQ)
        if rY_Q[1] < Py[1]:
            y1_b = 0.0 if kl_ber_bits(0.0, Py[1]) <= rad else brentq(
                lambda y: kl_ber_bits(y, Py[1]) - rad, 1e-14, Py[1]
            )
        else:
            y1_b = 1.0 if kl_ber_bits(1.0, Py[1]) <= rad else brentq(
                lambda y: kl_ber_bits(y, Py[1]) - rad, Py[1], 1.0 - 1e-14
            )
        return min_kl_y1(y1_b)
    # General kY >= 3 via SLSQP
    pi_g = sinkhorn(rQ, r, rY_P)
    def unpack(theta):
        M = np.hstack([theta.reshape(kX, kY - 1), np.zeros((kX, 1))])
        M -= M.max(axis=1, keepdims=True)
        E = np.exp(M)
        return r[:, None] * (E / E.sum(axis=1, keepdims=True))

    def obj(theta):
        return kl_bits(unpack(theta), rQ)

    def cons(theta):
        return rad - kl_bits(unpack(theta).sum(axis=0), Py)

    best = kl_bits(pi_g, rQ)
    for init_W in [pi_g / np.maximum(r[:, None], 1e-15), Q_yx]:
        W = np.clip(init_W, 1e-12, 1.0)
        th0 = np.log(W[:, :-1] / W[:, -1:]).ravel()
        res = minimize(obj, th0, method="SLSQP",
                       constraints=[{"type": "ineq", "fun": cons}],
                       options={"ftol": 1e-13, "maxiter": 600})
        if res.success and cons(res.x) >= -1e-9:
            best = min(best, float(res.fun))
    return best


def conditional_ops(P, Q0):
    """Return matrices KP, KQ0 acting from L^2_0(Px) to L^2_0(Py) in orthonormal bases."""
    Px = P.sum(axis=1)
    Py = P.sum(axis=0)
    AP = P.T / np.sqrt(np.outer(Py, Px))
    AQ = Q0.T / np.sqrt(np.outer(Py, Px))
    Qx, _ = np.linalg.qr(np.hstack([np.sqrt(Px)[:, None], np.eye(len(Px))]))
    Qy, _ = np.linalg.qr(np.hstack([np.sqrt(Py)[:, None], np.eye(len(Py))]))
    Bx = Qx[:, 1:]
    By = Qy[:, 1:]
    return By.T @ AP @ Bx, By.T @ AQ @ Bx, Bx, By


def spectral_slopes(P, Q0):
    KP, KQ, _, _ = conditional_ops(P, Q0)
    eQ, vQ = np.linalg.eigh(np.eye(KQ.shape[0]) - KQ @ KQ.T)
    inv_sqrt_Q = vQ @ np.diag(1.0 / np.sqrt(eQ)) @ vQ.T
    eP, vP = np.linalg.eigh(np.eye(KP.shape[1]) - KP.T @ KP)
    inv_sqrt_P = vP @ np.diag(1.0 / np.sqrt(eP)) @ vP.T
    M_han = inv_sqrt_Q @ (KP - KQ)
    M_cond = M_han @ inv_sqrt_P
    s_han = float(np.linalg.svd(M_han, compute_uv=False)[0] ** 2)
    s_cond = float(np.linalg.svd(M_cond, compute_uv=False)[0] ** 2)
    return s_han, s_cond


def verify_claim1(rng):
    print("[Claim 1] Marginal-projection identity, rare-posterior limit F(U_eps)/eps -> h(r), universal sandwich...")
    # 1a. Marginal-projection shift D(Pt || P_{U|X} Q) = D(Pt || P_{U|X} Q0) + Delta
    for _ in range(10):
        P = rng.dirichlet(np.ones(12)).reshape(4, 3)
        Q = rng.dirichlet(np.ones(12)).reshape(4, 3)
        Px, Py = P.sum(axis=1), P.sum(axis=0)
        Q0 = sinkhorn(Q, Px, Py)
        Delta = kl_bits(Q0, Q)
        # Random auxiliary U with |U|=3
        P_ux = np.zeros((3, 4))
        for x in range(4):
            P_ux[:, x] = Px[x] * rng.dirichlet(np.ones(3))
        P_u_x = P_ux / Px[None, :]
        # Random Pt with Pt_UX = P_ux and Pt_Y = Py
        # Construct via Sinkhorn on (U,X) x Y with row marginals P_ux.ravel() and col marginals Py
        ref = rng.dirichlet(np.ones(36)).reshape(12, 3)
        Pt = sinkhorn(ref, P_ux.ravel(), Py).reshape(3, 4, 3)
        Q_uxy = P_u_x[:, :, None] * Q[None, :, :]
        Q0_uxy = P_u_x[:, :, None] * Q0[None, :, :]
        diff = kl_bits(Pt, Q_uxy) - kl_bits(Pt, Q0_uxy)
        assert abs(diff - Delta) < 1e-11, f"Shift mismatch: {diff} vs {Delta}"

    # 1b. Rare-posterior limit F(U_eps)/eps -> h(r) on a binary Case (ii) pair where h(r) > 0
    rhoP, rhoQ = 0.2, 0.8
    P = np.array([[1 + rhoP, 1 - rhoP], [1 - rhoP, 1 + rhoP]]) / 4.0
    Q0 = np.array([[1 + rhoQ, 1 - rhoQ], [1 - rhoQ, 1 + rhoQ]]) / 4.0
    Px, Py = P.sum(axis=1), P.sum(axis=0)
    P_yx = P / Px[:, None]
    Q_yx = Q0 / Px[:, None]
    r = np.array([0.8, 0.2])
    h_exact = compute_h(P_yx, Q_yx, Py, r)
    g_exact = compute_g(P_yx, Q_yx, r)
    assert abs(h_exact - g_exact) < 1e-10, f"Binary Case (ii) must have h=g: {h_exact} vs {g_exact}"

    # Compute F(U_eps) directly for eps = 1e-2, 1e-3, 1e-4
    prev_err = 1e9
    for eps in [1e-2, 1e-3, 1e-4]:
        r0 = (Px - eps * r) / (1.0 - eps)
        rY1 = r @ P_yx
        rY0 = r0 @ P_yx
        I_P_UY = eps * kl_bits(rY1, Py) + (1.0 - eps) * kl_bits(rY0, Py)
        # Under Pt: U=1 has X-marginal r and Y-marginal q1=[1-y1, y1];
        # U=0 has X-marginal r0 and Y-marginal q0=(Py - eps*q1)/(1-eps).
        def F_obj(y1):
            q1 = np.array([1.0 - y1, y1])
            q0 = (Py - eps * q1) / (1.0 - eps)
            if np.any(q0 <= 1e-14):
                return 1e9
            pi1 = sinkhorn(r[:, None] * Q_yx, r, q1)
            pi0 = sinkhorn(r0[:, None] * Q_yx, r0, q0)
            return eps * kl_bits(pi1, r[:, None] * Q_yx) + (1.0 - eps) * kl_bits(pi0, r0[:, None] * Q_yx)

        def I_Pt(y1):
            q1 = np.array([1.0 - y1, y1])
            q0 = (Py - eps * q1) / (1.0 - eps)
            return eps * kl_bits(q1, Py) + (1.0 - eps) * kl_bits(q0, Py)

        # Since rY_Q[1] = 0.8*0.1 + 0.2*0.9 = 0.26 < 0.5 and rY_P[1] = 0.8*0.4 + 0.2*0.6 = 0.44 < 0.5,
        # boundary is left of 0.5 where I_Pt(y1) == I_P_UY
        y1_star = brentq(lambda y: I_Pt(y) - I_P_UY, 0.05, 0.4999, xtol=1e-14)
        F_val = F_obj(y1_star)
        err = abs(F_val / eps - h_exact)
        assert err < prev_err, f"Error did not decrease: {err} vs {prev_err}"
        prev_err = err
    assert prev_err < 1e-3, f"F(U_eps)/eps did not converge to h(r): err={prev_err}"

    # 1c. Universal sandwich on random 3x3 pairs
    for _ in range(10):
        P = rng.dirichlet(np.ones(9)).reshape(3, 3)
        Q = rng.dirichlet(np.ones(9)).reshape(3, 3)
        Px, Py = P.sum(axis=1), P.sum(axis=0)
        Q0 = sinkhorn(Q, Px, Py)
        P_yx, Q_yx = P / Px[:, None], Q0 / Px[:, None]
        rs = rng.dirichlet(np.ones(3), size=40)
        s_han = max(compute_g(P_yx, Q_yx, r) / kl_bits(r, Px) for r in rs)
        s_cond = max(compute_g(P_yx, Q_yx, r) / (kl_bits(r, Px) - kl_bits(r @ P_yx, Py)) for r in rs)
        eta_kl = max(kl_bits(r @ P_yx, Py) / kl_bits(r, Px) for r in rs)
        assert s_han <= s_cond + 1e-12
        assert s_cond <= s_han / (1.0 - eta_kl) + 1e-9
    print("  PASSED Claim 1.")


def verify_claim2(rng):
    print("[Claim 2] Local second-order expansion of g(P_X(1+eps f)) and spectral norms...")
    for _ in range(10):
        P = rng.dirichlet(np.ones(12)).reshape(4, 3)
        Q = rng.dirichlet(np.ones(12)).reshape(4, 3)
        Px, Py = P.sum(axis=1), P.sum(axis=0)
        Q0 = sinkhorn(Q, Px, Py)
        P_yx, Q_yx = P / Px[:, None], Q0 / Px[:, None]
        KP, KQ, Bx, By = conditional_ops(P, Q0)

        # Random unit vector in L^2_0(Px)
        c = rng.normal(size=Bx.shape[1])
        c /= np.linalg.norm(c)
        f = (Bx @ c) / np.sqrt(Px)
        assert abs(np.sum(Px * f)) < 1e-13
        assert abs(np.sum(Px * f * f) - 1.0) < 1e-13

        # Theoretical quadratic form
        v = (KP - KQ) @ c
        A_inv = np.linalg.inv(np.eye(KQ.shape[0]) - KQ @ KQ.T)
        quad_pred = float(v @ (A_inv @ v))

        # Numerical g(P_X(1 + eps f)) * (2 ln 2 / eps^2)
        errs = []
        for eps in [1e-2, 1e-3, 1e-4]:
            r = Px * (1.0 + eps * f)
            g_val = compute_g(P_yx, Q_yx, r)
            est = g_val * (2.0 * np.log(2.0)) / (eps ** 2)
            errs.append(abs(est - quad_pred))
        assert errs[2] < 1e-4 and errs[2] < errs[0], f"Quadratic expansion mismatch: {errs}"

        # Check testing against independence recovers maximal correlation squared
        Q_ind = np.outer(Px, Py)
        sig_han_ind, _ = spectral_slopes(P, Q_ind)
        rho_m_sq = float(np.linalg.svd(KP, compute_uv=False)[0] ** 2)
        assert abs(sig_han_ind - rho_m_sq) < 1e-12
    print("  PASSED Claim 2.")


def verify_claim3(rng):
    print("[Claim 3] Class B (binary Case i reversible contraction) and Class C (k x 2 mixture-degraded null)...")
    # 3a. Class C: random 3x2 and 4x2 with P_{Y|X} = (1-lam) P_Y + lam Q0_{Y|X}, lam in [0,1]
    for kX in [2, 3, 4]:
        for _ in range(5):
            Q0 = rng.dirichlet(np.ones(2 * kX)).reshape(kX, 2)
            Px, Py = Q0.sum(axis=1), Q0.sum(axis=0)
            Q_yx = Q0 / Px[:, None]
            lam = rng.uniform(0.1, 0.9)
            P_yx = (1.0 - lam) * Py[None, :] + lam * Q_yx
            for _ in range(10):
                r = rng.dirichlet(np.ones(kX))
                g = compute_g(P_yx, Q_yx, r)
                h = compute_h(P_yx, Q_yx, Py, r)
                assert abs(g - h) < 1e-10, f"Class C h != g: {h} vs {g}"

    # 3b. Explicit 3x2 finite-rate strict gap F(X) < E0(X) while s_SHA = s_cond
    Q0 = np.array([[0.30, 0.05], [0.15, 0.20], [0.05, 0.25]])
    Px, Py = Q0.sum(axis=1), Q0.sum(axis=0)
    Q_yx = Q0 / Px[:, None]
    P_yx = 0.5 * Py[None, :] + 0.5 * Q_yx
    P = Px[:, None] * P_yx
    E0_X = kl_bits(P, Q0)
    I_P_XY = kl_bits(P, np.outer(Px, Py))

    def F_obj(z):
        a01, a11 = z
        a21 = Py[1] - a01 - a11
        A = np.array([[Px[0] - a01, a01], [Px[1] - a11, a11], [Px[2] - a21, a21]])
        if np.any(A <= 1e-15):
            return 1e6
        return kl_bits(A, Q0)

    def F_cons(z):
        a01, a11 = z
        a21 = Py[1] - a01 - a11
        A = np.array([[Px[0] - a01, a01], [Px[1] - a11, a11], [Px[2] - a21, a21]])
        if np.any(A <= 1e-15):
            return -1.0
        return I_P_XY - kl_bits(A, np.outer(Px, Py))

    res = minimize(F_obj, [P[0, 1], P[1, 1]], method="SLSQP",
                   constraints=[{"type": "ineq", "fun": F_cons}],
                   options={"ftol": 1e-14})
    F_X = float(res.fun)
    assert E0_X - F_X > 5e-6, f"Expected strict finite-rate gap E0(X) > F(X), got {E0_X} vs {F_X}"
    print(f"  3x2 Class C finite-rate gap verified: E0(X)={E0_X:.8f} > F(X)={F_X:.8f} (gap={E0_X - F_X:.2e})")

    # 3c. Class B: asymmetric binary Case (i) reversible factorization Q0_{Y|X} = P_{Y|X} P_{Z|Y} P_{Y|Z}
    for _ in range(10):
        px, py = rng.uniform(0.15, 0.85, 2)
        hi = min(px, py)
        ind = px * py
        p11 = rng.uniform(ind + 0.1 * (hi - ind), hi - 0.1 * (hi - ind))
        lam = rng.uniform(0.05, 0.95)
        q11 = ind + lam * (p11 - ind)
        P = np.array([[1 - px - py + p11, py - p11], [px - p11, p11]])
        Q0 = np.array([[1 - px - py + q11, py - q11], [px - q11, q11]])
        Px, Py = P.sum(axis=1), P.sum(axis=0)
        P_yx, Q_yx = P / Px[:, None], Q0 / Px[:, None]
        # Construct binary P_{Z|Y} whose reversible kernel W = P_{Z|Y} P_{Y|Z} has eigenvalue lam on L^2_0(Py):
        # Take Z = Y with prob sqrt(lam), independent copy ~ Py with prob 1 - sqrt(lam)? Wait:
        # Take (Y, Z) with marginals (Py, Py) and joint P_{YZ} = (1 - sqrt(lam)) Py x Py + sqrt(lam) diag(Py)!
        # Then P_{Z|Y} = (1 - sqrt(lam)) 1 Py^T + sqrt(lam) I is symmetric in L^2(Py), so P_{Z|Y} = P_{Y|Z},
        # and P_{Z|Y} P_{Y|Z} = (1 - lam) 1 Py^T + lam I!
        s_lam = np.sqrt(lam)
        P_zy = (1.0 - s_lam) * np.tile(Py, (2, 1)) + s_lam * np.eye(2)
        P_yz = (Py[:, None] * P_zy).T / Py[:, None]  # = P_zy since P_{YZ} is symmetric!
        W = P_zy @ P_yz
        assert np.all(P_zy >= 0) and np.allclose(P_zy.sum(axis=1), 1.0)
        assert np.allclose(P_yx @ W, Q_yx, atol=1e-13)
    print("  PASSED Claim 3.")


def verify_claim4(rng):
    print("[Claim 4] Tensorization of sigma_cond / E_cond vs strict non-tensorization of s_Han...")
    # 4a. Exact tensorization of sigma_cond on 40 random non-commuting 3x3 product pairs
    max_diff = 0.0
    for _ in range(40):
        P1 = rng.dirichlet(np.ones(9)).reshape(3, 3)
        Q1 = sinkhorn(rng.dirichlet(np.ones(9)).reshape(3, 3), P1.sum(1), P1.sum(0))
        P2 = rng.dirichlet(np.ones(9)).reshape(3, 3)
        Q2 = sinkhorn(rng.dirichlet(np.ones(9)).reshape(3, 3), P2.sum(1), P2.sum(0))
        _, s1 = spectral_slopes(P1, Q1)
        _, s2 = spectral_slopes(P2, Q2)
        _, s12 = spectral_slopes(np.kron(P1, P2), np.kron(Q1, Q2))
        max_diff = max(max_diff, abs(s12 - max(s1, s2)))
    assert max_diff < 1e-10, f"sigma_cond tensorization failed: max_diff={max_diff}"
    print(f"  sigma_cond tensorization max |s12 - max(s1,s2)| over 40 random 3x3 pairs = {max_diff:.2e}")

    # 4b. Direct check of sequential coupling inequality E0^(12)(U) <= E0^(1)(U,X2) + E0^(2)(U,Y1)
    # and I(U,X2; X1|Y1) + I(U,Y1; X2|Y2) <= I(U; X1,X2 | Y1,Y2) on random non-product U
    for _ in range(15):
        P1 = rng.dirichlet(np.ones(4)).reshape(2, 2)
        Q1 = sinkhorn(rng.dirichlet(np.ones(4)).reshape(2, 2), P1.sum(1), P1.sum(0))
        P2 = rng.dirichlet(np.ones(4)).reshape(2, 2)
        Q2 = sinkhorn(rng.dirichlet(np.ones(4)).reshape(2, 2), P2.sum(1), P2.sum(0))
        P12 = np.kron(P1, P2)  # shape (4, 4)
        Q12 = np.kron(Q1, Q2)
        Px12 = P12.sum(axis=1)
        P12_yx = P12 / Px12[:, None]
        Q12_yx = Q12 / Px12[:, None]
        # Random auxiliary U with |U|=2
        P_u_x12 = np.zeros((2, 4))
        for x in range(4):
            a = rng.uniform(0.1, 0.9)
            P_u_x12[:, x] = [a, 1.0 - a]
        P_u = P_u_x12 @ Px12
        # Joint P(u, x1, x2, y1, y2)
        P_full = np.zeros((2, 2, 2, 2, 2))
        for u in range(2):
            for x1 in range(2):
                for x2 in range(2):
                    idx = 2 * x1 + x2
                    for y1 in range(2):
                        for y2 in range(2):
                            P_full[u, x1, x2, y1, y2] = P_u_x12[u, idx] * P1[x1, y1] * P2[x2, y2]
        # E0^(12)(U)
        E0_12 = sum(P_u[u] * compute_g(P12_yx, Q12_yx, (P_u_x12[u] * Px12) / P_u[u]) for u in range(2))
        # E0^(1)(U, X2)
        P1_yx, Q1_yx = P1 / P1.sum(1)[:, None], Q1 / P1.sum(1)[:, None]
        P2_yx, Q2_yx = P2 / P2.sum(1)[:, None], Q2 / P2.sum(1)[:, None]
        E0_1 = 0.0
        P_ux2 = P_full.sum(axis=(1, 3, 4))
        for u in range(2):
            for x2 in range(2):
                r1 = P_full[u, :, x2, :, :].sum(axis=(1, 2)) / P_ux2[u, x2]
                E0_1 += P_ux2[u, x2] * compute_g(P1_yx, Q1_yx, r1)
        # E0^(2)(U, Y1)
        E0_2 = 0.0
        P_uy1 = P_full.sum(axis=(1, 2, 4))
        for u in range(2):
            for y1 in range(2):
                r2 = P_full[u, :, :, y1, :].sum(axis=(0, 2)) / P_uy1[u, y1]
                E0_2 += P_uy1[u, y1] * compute_g(P2_yx, Q2_yx, r2)
        assert E0_12 <= E0_1 + E0_2 + 1e-10, f"E0 subadditivity violated: {E0_12} > {E0_1 + E0_2}"

        # Mutual informations I(U; X1,X2|Y1,Y2) vs I(U,X2; X1|Y1) + I(U,Y1; X2|Y2)
        def cond_mi(joint_abc):
            # I(A; B | C) where joint_abc has shape (|A|, |B|, |C|)
            P_c = joint_abc.sum(axis=(0, 1))
            P_ac = joint_abc.sum(axis=1)
            P_bc = joint_abc.sum(axis=0)
            ref = P_ac[:, None, :] * P_bc[None, :, :] / np.maximum(P_c[None, None, :], 1e-300)
            return kl_bits(joint_abc, ref)

        I_12 = cond_mi(P_full.reshape(2, 4, 4))
        I_1 = cond_mi(np.transpose(P_full.sum(axis=4), (0, 2, 1, 3)).reshape(4, 2, 2))
        I_2 = cond_mi(np.transpose(P_full.sum(axis=1), (0, 2, 1, 3)).reshape(4, 2, 2))
        assert I_1 + I_2 <= I_12 + 1e-10, f"CMI superadditivity violated: {I_1 + I_2} > {I_12}"

    # 4c. Strict non-tensorization of Han on DSBS (0.7, 0.8)
    rhoP, rhoQ = 0.7, 0.8
    P = np.array([[1 + rhoP, 1 - rhoP], [1 - rhoP, 1 + rhoP]]) / 4.0
    Q = np.array([[1 + rhoQ, 1 - rhoQ], [1 - rhoQ, 1 + rhoQ]]) / 4.0
    sig1, _ = spectral_slopes(P, Q)
    sig2, _ = spectral_slopes(np.kron(P, P), np.kron(Q, Q))
    sig3, _ = spectral_slopes(np.kron(np.kron(P, P), P), np.kron(np.kron(Q, Q), Q))
    assert abs(sig1 - 1.0 / 36.0) < 1e-12
    assert abs(sig2 - 25.0 / 656.0) < 1e-12
    assert sig1 < sig2 < sig3
    print(f"  Non-tensorization of Han on DSBS(0.7, 0.8): k=1: {sig1:.6f} < k=2: {sig2:.6f} < k=3: {sig3:.6f}")
    print("  PASSED Claim 4.")


def verify_claim5(rng):
    print("[Claim 5] Exact DSBS closed-form slopes, envelope identities, and rational factorizations...")
    # 5a. Verify envelope formula g'(t) = p arctanh(u) - arctanh(q u) against finite differences
    max_env_err = 0.0
    for _ in range(100):
        p = rng.uniform(-0.95, 0.95)
        q = rng.uniform(-0.95, 0.95)
        if abs(p - q) < 1e-3:
            continue
        if p < q:
            p, q = -p, -q
        umax = (p - q) / (1.0 - p * q)
        u = rng.uniform(0.05, 0.95) * umax
        D = (p - q) + q * (1.0 - p * q) * u ** 2
        t = (1.0 - q ** 2) * u / D
        gp_formula = p * np.arctanh(u) - np.arctanh(q * u)
        P = np.array([[1 + p, 1 - p], [1 - p, 1 + p]]) / 4.0
        Q = np.array([[1 + q, 1 - q], [1 - q, 1 + q]]) / 4.0
        P_yx, Q_yx = P / 0.5, Q / 0.5
        dt = 1e-6
        g_plus = compute_g(P_yx, Q_yx, [(1 - (t + dt)) / 2, (1 + (t + dt)) / 2]) * np.log(2.0)
        g_minus = compute_g(P_yx, Q_yx, [(1 - (t - dt)) / 2, (1 + (t - dt)) / 2]) * np.log(2.0)
        gp_fd = (g_plus - g_minus) / (2.0 * dt)
        max_env_err = max(max_env_err, abs(gp_formula - gp_fd))
    assert max_env_err < 1e-8, f"Envelope error too large: {max_env_err}"

    # 5b. Verify exact rational factorizations and derivative ratio bounds across 5000 random points
    max_f1, max_f2, max_rc_err, max_rh_err = 0.0, 0.0, 0.0, 0.0
    min_rc, min_rh = 1e9, 1e9
    for _ in range(5000):
        p = rng.uniform(-0.99, 0.99)
        q = rng.uniform(-0.99, 0.99)
        if abs(p - q) < 1e-4:
            continue
        if p < q:
            p, q = -p, -q
        umax = (p - q) / (1.0 - p * q)
        u = rng.uniform(1e-5, 0.9999) * umax
        D = (p - q) + q * (1.0 - p * q) * u ** 2
        t = (1.0 - q ** 2) * u / D
        assert D > 0 and (p - q) - q * (1.0 - p * q) * u ** 2 > 0

        f1 = abs((D ** 2 - (1.0 - q ** 2) ** 2 * u ** 2) -
                 (1.0 - q ** 2 * u ** 2) * ((p - q) ** 2 - (1.0 - p * q) ** 2 * u ** 2))
        f2 = abs((D ** 2 - p ** 2 * (1.0 - q ** 2) ** 2 * u ** 2) -
                 (1.0 - u ** 2) * ((p - q) ** 2 - q ** 2 * (1.0 - p * q) ** 2 * u ** 2))
        max_f1 = max(max_f1, f1)
        max_f2 = max(max_f2, f2)

        dg_du = p / (1.0 - u ** 2) - q / (1.0 - q ** 2 * u ** 2)
        dt_du = (1.0 - q ** 2) * ((p - q) - q * (1.0 - p * q) * u ** 2) / (D ** 2)
        dIXgY_du = dt_du * (1.0 - p ** 2) / ((1.0 - t ** 2) * (1.0 - p ** 2 * t ** 2))
        dIX_du = dt_du / (1.0 - t ** 2)

        sig_cond = (p - q) ** 2 / ((1.0 - p ** 2) * (1.0 - q ** 2))
        sig_han = (p - q) ** 2 / (1.0 - q ** 2)
        x = ((1.0 - p * q) * u / (p - q)) ** 2

        rc_dir = sig_cond * dIXgY_du / dg_du
        rc_closed = (1.0 - q ** 2 * x * u ** 2) / ((1.0 - x) * (1.0 - q ** 2 * x))
        max_rc_err = max(max_rc_err, abs(rc_dir - rc_closed) / max(1.0, abs(rc_closed)))
        min_rc = min(min_rc, rc_dir)

        if q <= 0.0:  # covers Case (ii) (via (p,q)->(-p,-q)), Case (iii), TAI, TAD
            rh_dir = sig_han * dIX_du / dg_du
            rh_closed = ((p - q) - q * (1.0 - p * q) * u ** 2) / D * (1.0 - u ** 2) / (1.0 - x)
            max_rh_err = max(max_rh_err, abs(rh_dir - rh_closed) / max(1.0, abs(rh_closed)))
            min_rh = min(min_rh, rh_dir)

    assert max_f1 < 1e-14 and max_f2 < 1e-14
    assert max_rc_err < 1e-11 and max_rh_err < 1e-11
    assert min_rc > 1.0 and min_rh > 1.0

    # 5c. Strict interior maximum for Han in Case (i) at (0.9, 0.2)
    p, q = 0.9, 0.2
    P_yx = np.array([[1 + p, 1 - p], [1 - p, 1 + p]]) / 2.0
    Q_yx = np.array([[1 + q, 1 - q], [1 - q, 1 + q]]) / 2.0
    sig_han = (p - q) ** 2 / (1.0 - q ** 2)
    r_test = np.array([0.8, 0.2])
    slope_interior = compute_g(P_yx, Q_yx, r_test) / kl_ber_bits(0.2, 0.5)
    assert slope_interior > sig_han + 9e-4
    print(f"  DSBS envelope max_err={max_env_err:.2e}, fact_err=({max_f1:.1e},{max_f2:.1e}), "
          f"min_ratios=(cond:{min_rc:.8f}, han:{min_rh:.8f})")
    print(f"  Case (i) DSBS(0.9, 0.2) Han interior exceed: sigma_Han={sig_han:.6f} < {slope_interior:.6f} at r=(0.8,0.2)")
    print("  PASSED Claim 5.")


def main():
    rng = np.random.default_rng(20261206)
    verify_claim1(rng)
    verify_claim2(rng)
    verify_claim3(rng)
    verify_claim4(rng)
    verify_claim5(rng)
    print("\nALL VERIFICATION CHECKS PASSED (exit 0).")


if __name__ == "__main__":
    main()
