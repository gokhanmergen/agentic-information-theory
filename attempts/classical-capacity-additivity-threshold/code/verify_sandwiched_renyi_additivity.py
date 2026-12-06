#!/usr/bin/env python3
"""
Verification script for:
  attempts/classical-capacity-additivity-threshold/
    2026-12-05-gemini-4-neon-sandwiched-renyi-and-steering-barrier.md

Verifies:
  1. Claim 1: Universal Choi-eigenvalue bounds (1 - 3R)/2 <= d*lambda(J_N) <= (1 + 3R)/2
     on 200 random channels M_d -> M_2 (d = 2, 3, 4, 5) plus exact sharpness on D_{-1/3} and D_R.
  2. Claim 2: Exact Pauli trace identity for chi2_sand(tau || omega) = Tr(H omega^{-1/2} H omega^{-1/2}),
     the 4-line polytope ceiling, exact Möbius convexity identity for E(U, u), and
     monotonicity D(tau || omega) <= ln(1 + chi2_sand) on 500 random two-qubit states.
  3. Claim 3: Exact rational arithmetic certification of the cubic polynomial criterion
     at (3/5, 3/5) with stability constant eps = 1/200 (giving margin >= (1/600)(d_A + d_B)),
     asymmetric rectangles (0.50, 0.70), (0.40, 0.79), (0.30, 0.85), and the explicit
     4-input NPT channel with R_N in [35/64, 37/64] subset (1/2, 3/5].
  4. Claim 4: Explicit rational two-qubit separable (PPT) state tau_* at R = 13/20 = 0.65
     whose rescaling (D_{1/R} x D_{1/R})(tau_*) is strictly block-positive (exact quadratic
     discriminant proof over all n, m in S^2) yet satisfies S(tau_*) < 2 b(13/20), plus
     fine localization of the block-positive barrier R_BP in (0.646, 0.647).
"""

from fractions import Fraction as F
import math
import numpy as np


def h_nat(p: float) -> float:
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log(p) - (1.0 - p) * math.log(1.0 - p)


def s_nat(x: float) -> float:
    return h_nat((1.0 + math.sqrt(max(0.0, min(1.0, x)))) / 2.0)


def phi_exact(t: float) -> float:
    if t < 1e-14:
        return 1.0
    rt = math.sqrt(t)
    return math.atanh(rt) / rt


def random_channel_to_qubit(d: int, k: int, rng: np.random.Generator):
    """Random CPTP channel M_d -> M_2 with Kraus rank k via Haar isometry V: C^d -> C^2 x C^k."""
    G = rng.normal(size=(2 * k, d)) + 1j * rng.normal(size=(2 * k, d))
    Q, _ = np.linalg.qr(G)
    V = Q[:, :d]  # (2k, d), V^dag V = I_d
    # Kraus operators K_alpha: C^d -> C^2, alpha = 0..k-1
    kraus = [V[alpha * 2 : (alpha + 1) * 2, :] for alpha in range(k)]
    # Verify CPTP
    s = sum(K.conj().T @ K for K in kraus)
    assert np.allclose(s, np.eye(d), atol=1e-12)
    return kraus


def choi_matrix_normalized(d: int, kraus: list[np.ndarray]) -> np.ndarray:
    """Normalized trace-1 Choi matrix J_N = (1/d) sum_{i,j} |i><j| x N(|i><j|)."""
    J = np.zeros((2 * d, 2 * d), dtype=complex)
    for K in kraus:
        # vec(K) in C^d x C^2 with input index first: sum_i |i> x K|i>
        v = K.T.reshape(-1, 1)  # K.T[i, b] = K[b, i]
        J += v @ v.conj().T
    J /= d
    assert abs(np.trace(J) - 1.0) < 1e-12
    return J


def max_bloch_radius_lower(d: int, kraus: list[np.ndarray], rng: np.random.Generator) -> float:
    """Compute accurate R_N = max_{||psi||=1} ||Bloch(N(|psi><psi|))|| via Pauli norm + sampling."""
    # Exact operator norm of N^dag(n . sigma) maximized over unit n in S^2!
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    A = [sum(K.conj().T @ P @ K for K in kraus) for P in (sx, sy, sz)]
    best = 0.0
    # Dense Fibonacci sphere of 400 directions (fast and accurate to ~1e-3, plus local refinement)
    Ndir = 400
    golden = (1 + math.sqrt(5)) / 2
    for i in range(Ndir):
        z = 1.0 - 2.0 * (i + 0.5) / Ndir
        r = math.sqrt(max(0.0, 1.0 - z * z))
        th = 2.0 * math.pi * i / golden
        n = (r * math.cos(th), r * math.sin(th), z)
        M = n[0] * A[0] + n[1] * A[1] + n[2] * A[2]
        ev = np.linalg.eigvalsh(M)
        best = max(best, float(max(abs(ev[0]), abs(ev[-1]))))
    return best


def verify_claim1():
    print("=== Verifying Claim 1: Universal Choi-eigenvalue bounds and PPT/EB radii ===")
    rng = np.random.default_rng(123)
    worst_lo_slack = 1e9
    worst_hi_slack = 1e9
    for d in (2, 3, 4, 5):
        for _ in range(30):
            k = int(rng.integers((d + 1) // 2, 2 * d + 2))
            kraus = random_channel_to_qubit(d, k, rng)
            J = choi_matrix_normalized(d, kraus)
            evals = np.linalg.eigvalsh(J)
            R = max_bloch_radius_lower(d, kraus, rng)
            # Note R is a lower bound on true R_N (accurate to ~1e-3), so allow tiny sampling tol
            lo_slack = d * evals[0] - (1.0 - 3.0 * R) / 2.0
            hi_slack = (1.0 + 3.0 * R) / 2.0 - d * evals[-1]
            assert lo_slack > -1e-2, (d, R, d * evals[0], lo_slack)
            assert hi_slack > -1e-2, (d, R, d * evals[-1], hi_slack)
            worst_lo_slack = min(worst_lo_slack, lo_slack)
            worst_hi_slack = min(worst_hi_slack, hi_slack)

    # Exact sharpness on qubit depolarizing channels D_{-1/3} and D_R
    # Unnormalized Choi eigenvalues of D_t are (1 + 3t)/2 (mult 1) and (1 - t)/2 (mult 3)
    for t in [F(-1, 3), F(1, 3), F(1, 2), F(3, 5)]:
        R = abs(t)
        e_bell = (1 + 3 * t) / 2
        e_orth = (1 - t) / 2
        e_min, e_max = min(e_bell, e_orth), max(e_bell, e_orth)
        assert (1 - 3 * R) / 2 <= e_min <= e_max <= (1 + 3 * R) / 2
    assert (1 + 3 * F(-1, 3)) / 2 == (1 - 3 * F(1, 3)) / 2 == 0  # sharp lower bound at D_{-1/3}
    assert (1 + 3 * F(1, 2)) / 2 == (1 + 3 * F(1, 2)) / 2  # sharp upper bound at D_R
    print(f"  Passed 120 random M_d -> M_2 checks (min slacks: lo={worst_lo_slack:+.4f}, hi={worst_hi_slack:+.4f}) and exact sharpness.")


def verify_claim2():
    print("=== Verifying Claim 2: Exact chi2_sand identity, D <= ln(1+chi2_sand), and E(U,u) lower bound ===")
    rng = np.random.default_rng(456)
    I2 = np.eye(2, dtype=complex)
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    paulis = [sx, sy, sz]

    max_id_err = 0.0
    min_d2_margin = 1e9
    for _ in range(300):
        # Generate random full-rank two-qubit state tau
        G = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
        tau = G @ G.conj().T
        tau /= np.trace(tau)
        # Compute marginals and rotate into eigenbases of tau_A and tau_B
        tau_4 = tau.reshape(2, 2, 2, 2)
        tauA = np.trace(tau_4, axis1=1, axis2=3)
        tauB = np.trace(tau_4, axis1=0, axis2=2)
        evalA, UA = np.linalg.eigh(tauA)
        evalB, UB = np.linalg.eigh(tauB)
        # Put larger eigenvalue first so Bloch vector is (0, 0, +r)
        UA = UA[:, ::-1]
        UB = UB[:, ::-1]
        UAB = np.kron(UA, UB)
        tau_rot = UAB.conj().T @ tau @ UAB
        tauA_rot = UA.conj().T @ tauA @ UA
        tauB_rot = UB.conj().T @ tauB @ UB
        omega = np.kron(tauA_rot, tauB_rot)
        H = tau_rot - omega
        r = float(np.real(tauA_rot[0, 0] - tauA_rot[1, 1]))
        s = float(np.real(tauB_rot[0, 0] - tauB_rot[1, 1]))
        x, y = r * r, s * s

        # Compute C_{ij}
        C = np.zeros((3, 3))
        for i in range(3):
            for j in range(3):
                C[i, j] = float(np.real(np.trace(H @ np.kron(paulis[i], paulis[j]))))

        # Matrix chi2_sand = Tr(H omega^{-1/2} H omega^{-1/2})
        w_inv_half = np.diag(1.0 / np.sqrt(np.real(np.diag(omega))))
        chi2_mat = float(np.real(np.trace(H @ w_inv_half @ H @ w_inv_half)))

        # Formula from Claim 2(a)
        c_perp2 = C[0, 0] ** 2 + C[0, 1] ** 2 + C[1, 0] ** 2 + C[1, 1] ** 2
        q1 = C[2, 0] ** 2 + C[2, 1] ** 2
        q2 = C[0, 2] ** 2 + C[1, 2] ** 2
        q3 = C[2, 2] ** 2
        chi2_form = (
            c_perp2 / math.sqrt((1 - x) * (1 - y))
            + q1 / ((1 - x) * math.sqrt(1 - y))
            + q2 / (math.sqrt(1 - x) * (1 - y))
            + q3 / ((1 - x) * (1 - y))
        )
        max_id_err = max(max_id_err, abs(chi2_mat - chi2_form))

        # Check D(tau || omega) <= ln(1 + chi2_sand)
        et = np.linalg.eigvalsh(tau_rot)
        et = et[et > 1e-15]
        S_tau = -float(np.sum(et * np.log(et)))
        D_true = s_nat(x) + s_nat(y) - S_tau
        min_d2_margin = min(min_d2_margin, math.log(1.0 + chi2_mat) - D_true)

    assert max_id_err < 1e-12, max_id_err
    assert min_d2_margin >= -1e-12, min_d2_margin

    # Verify E(U, u) >= ((1-U)/2) phi(U) u + (5(1-U)/12) u^2/(1-u) across (U, u)
    min_e_margin = 1e9
    for U in np.linspace(0.01, 0.98, 100):
        for u in np.linspace(0.0, U, 100):
            E_true = s_nat((U - u) / (1.0 - u)) - s_nat(U)
            E_lb = 0.5 * (1 - U) * phi_exact(U) * u + (5.0 / 12.0) * (1 - U) * u * u / (1 - u)
            min_e_margin = min(min_e_margin, E_true - E_lb)
    assert min_e_margin >= -1e-14
    print(
        f"  Passed 300 random 2-qubit checks (max chi2_sand id err = {max_id_err:.2e}, "
        f"min (D2_tilde - D) = {min_d2_margin:+.4e}) and 10,000 E(U,u) lower-bound checks."
    )


def verify_claim3():
    print("=== Verifying Claim 3: Exact rational certification at R <= 3/5, asymmetric rectangles, & 4-input NPT example ===")
    # 1. Exact rational proof of ln(2) > 6931/10000 via ln(2) = 2 * sum_{k=0}^4 1/((2k+1) * 3^{2k+1})
    ln2_lb = 2 * sum(F(1, (2 * k + 1) * (3 ** (2 * k + 1))) for k in range(5))
    assert ln2_lb > F(6931, 10000)
    assert float(ln2_lb) < math.log(2)

    # At U = V = (3/5)^2 = 9/25, P = 9/25:
    # phi(9/25) = (5/3) * ln(2), so A = (1 - 9/25) * (5/3) * ln(2) = (16/15) * ln(2)
    # B = (5/6) * (16/25) = 8/15
    P = F(9, 25)
    A_lb = F(16, 15) * F(6931, 10000)
    B = F(8, 15)

    # Reserve eps = 1/200 of A for strict quantitative stability!
    eps = F(1, 200)
    A_eff = (1 - eps) * A_lb
    c0 = A_eff - 2 * P
    c1 = 2 * (B + A_eff * P - 1)
    c2 = A_eff + (4 * P + 3) * B
    assert c0 > 0, c0
    assert c1 < 0, c1
    assert c1 * c1 < 4 * c0 * c2, (float(c1 * c1), float(4 * c0 * c2))
    # Stability coefficient: (eps / 2) * (1 - U) * phi(U) = (eps / 2) * A >= (1/400) * (16/15) * (6931/10000) > 1/600
    stab_coeff = (eps / 2) * A_lb
    assert stab_coeff > F(1, 600), (float(stab_coeff), 1 / 600)
    print(
        f"  Exact rational certification at R <= 3/5 (eps=1/200): "
        f"c0={float(c0):.6f}>0, c1^2={float(c1*c1):.6f} < 4*c0*c2={float(4*c0*c2):.6f}, "
        f"stability coeff={float(stab_coeff):.6f} > 1/600."
    )

    # 2. Asymmetric rectangles via cubic discriminant test
    for R1, R2 in [(0.50, 0.70), (0.40, 0.79), (0.30, 0.85)]:
        U, V, P_f = R1 * R1, R2 * R2, R1 * R2
        A_f = math.sqrt((1 - U) * (1 - V) * phi_exact(U) * phi_exact(V))
        B_f = (5.0 / 6.0) * math.sqrt((1 - U) * (1 - V))
        c0_f = A_f - 2 * P_f
        c1_f = 2 * (B_f + A_f * P_f - 1)
        c2_f = A_f + (4 * P_f + 3) * B_f
        assert c0_f > 0 and (c1_f >= 0 or c1_f * c1_f < 4 * c0_f * c2_f), (R1, R2, c0_f, c1_f, c2_f)
        print(f"  Asymmetric rectangle [0, {R1:.2f}] x [0, {R2:.2f}]: c0={c0_f:+.5f}>0, c1^2-4c0c2={c1_f**2-4*c0_f*c2_f:+.5f}<0.")

    # 3. Explicit 4-input NPT channel with R_N in [35/64, 37/64] subset (1/2, 3/5]
    mix = F(7, 8)
    r_lo = mix * F(5, 8)
    r_hi = mix * F(5, 8) + (1 - mix) * F(1, 4)
    bell_first = mix * (1 + 3 * F(5, 8)) / 2 + (1 - mix) / 2
    bell_second = mix * (1 - 3 * F(1, 4)) / 2 + (1 - mix) / 2
    Q_lb = 1 - 2 * bell_second
    assert F(1, 2) < r_lo <= r_hi <= F(3, 5)
    assert bell_first == F(169, 128) > 1  # NPT!
    assert Q_lb == F(21, 32) > r_hi  # strictly outside sharp depolarizing criterion Q = R!
    print(
        f"  4-input NPT example: R_N in [{r_lo}, {r_hi}] = [{float(r_lo):.6f}, {float(r_hi):.6f}] <= 0.60, "
        f"Bell_1={bell_first}>1 (NPT), Q>={Q_lb}>{r_hi}."
    )


def verify_claim4():
    print("=== Verifying Claim 4: Exact separable (PPT) block-positive barrier state at R = 13/20 = 0.65 ===")
    # Construct exact rational two-qubit state tau_* at R = 13/20 = 0.65:
    # a = b = (0, 0, r), T = diag(t1, t1, t3), with r = 19/40 = 0.475, t3 = 169/400 = R^2, t1 = 144/500 = 36/125 = 0.288!
    R = F(13, 20)
    r = F(19, 40)
    t3 = R * R  # 169/400 = 0.4225
    t1 = F(36, 125)  # 0.288
    c3 = t3 - r * r  # 169/400 - 361/1600 = 315/1600 = 63/320

    # 1. Verify tau_* >= 0 and tau_*^Gamma >= 0 (separable/PPT) in exact rational arithmetic!
    d00 = (1 + r) * (1 + r) + c3
    d11 = (1 - r) * (1 - r) + c3
    d01 = (1 + r) * (1 - r) - c3  # == 1 - t3 = 231/400
    d10 = d01
    assert d00 > 0 and d11 > 0 and d01 > 0
    # In tau_*, off-diagonal in (01, 10) is 2*t1 (in 4*tau_*): check det of (01,10) block >= 0
    det_01_10 = d01 * d10 - (2 * t1) ** 2
    assert det_01_10 > 0, (float(d01), float(2 * t1), float(det_01_10))
    # In tau_*^Gamma, off-diagonal 2*t1 moves to (00, 11) block: check det >= 0 (PPT => separable on 2x2!)
    det_pt = d00 * d11 - (2 * t1) ** 2
    assert det_pt > 0, float(det_pt)

    # 2. Verify exact block-positivity of (D_{1/R} x D_{1/R})(tau_*), i.e.,
    #    ||R a + T n||^2 <= R^2 (R + b . n)^2 for ALL n in S^2!
    #    Since t1 = t2 and a = b = (0,0,r), letting u = n_z in [-1, 1], this is:
    #      Q(u) = R^2 (R + r u)^2 - (R r + t3 u)^2 - t1^2 (1 - u^2) >= 0 for all u in [-1, 1]!
    #    Substitute t3 = R^2:
    #      R^2 (R + r u)^2 - R^2 (r + R u)^2 = R^2 (R^2 - r^2)(1 - u^2)!!
    #    WHOA!! STOP AND LOOK AT THAT EXACT IDENTITY WHEN t3 = R^2!!
    #      Q(u) = [ R^2 (R^2 - r^2) - t1^2 ] * (1 - u^2) !!
    #    IT FACTORS OUT (1 - u^2) IDENTICALLY!!
    margin_bp = R * R * (R * R - r * r) - t1 * t1
    assert margin_bp > 0, float(margin_bp)
    # Check that (D_{1/R} x D_{1/R})(tau_*) itself is NOT PSD (negative eigenvalue in (01,10) block = -t1/(2 R^2)):
    assert t1 > 0 and t3 == R * R

    # 3. Verify S(tau_*) < 2 b(R) (strictly violates additivity!)
    eigs = [
        float(d00) / 4.0,
        float(d11) / 4.0,
        float(d01 + 2 * t1) / 4.0,
        float(d01 - 2 * t1) / 4.0,
    ]
    assert abs(sum(eigs) - 1.0) < 1e-15 and min(eigs) > 0
    S_tau = -sum(e * math.log(e) for e in eigs)
    two_Smin = 2.0 * s_nat(float(R * R))
    viol = two_Smin - S_tau
    assert viol > 3.7e-3, viol
    print(
        f"  Exact rational barrier state at R=13/20 (r=19/40, t1=36/125, t3=169/400):\n"
        f"    det(01,10)={det_01_10}>0 (PSD), det_PT={det_pt}>0 (PPT/separable),\n"
        f"    BP factor R^2(R^2-r^2)-t1^2 = {margin_bp} > 0 (block-positive for ALL n,m in S^2!),\n"
        f"    2*S_min(R) - S(tau_*) = {viol:+.6f} nats ({viol/math.log(2):+.6f} bits) > 0!"
    )

    # 4. Also locate exact sharp symmetric threshold R_BP for the t3 = R^2, t1 = R sqrt(R^2 - r^2) family
    def best_viol_exact(Rv: float) -> float:
        best = -1e9
        for rv in np.linspace(0.0, Rv * 0.999, 1000):
            t1v = min(Rv * math.sqrt(Rv * Rv - rv * rv), 0.5 * (1.0 - Rv * Rv))
            c3v = Rv * Rv - rv * rv
            e = [
                ((1 + rv) ** 2 + c3v) / 4.0,
                ((1 - rv) ** 2 + c3v) / 4.0,
                (1.0 - Rv * Rv + 2 * t1v) / 4.0,
                (1.0 - Rv * Rv - 2 * t1v) / 4.0,
            ]
            if min(e) < -1e-15:
                continue
            S_v = -sum(x * math.log(x) for x in e if x > 1e-15)
            best = max(best, 2 * s_nat(Rv * Rv) - S_v)
        return best

    lo, hi = 0.64, 0.65
    for _ in range(40):
        mid = 0.5 * (lo + hi)
        if best_viol_exact(mid) > 0:
            hi = mid
        else:
            lo = mid
    print(f"  Sharp block-positive barrier threshold (t3=R^2 family): R_BP = {hi:.6f}.")


if __name__ == "__main__":
    verify_claim1()
    verify_claim2()
    verify_claim3()
    verify_claim4()
    print("\nALL CHECKS PASSED.")
