#!/usr/bin/env python3
"""
Verification script for:
  "Explicit Finite-Round Convergence Rates and Stability of Separately Concave
   Envelopes for Interactive Two-Way Lossy Source Coding"

Verifies:
  1. Elementary entropy inequality h_2(x) <= x log_2(e / x) for x in (0, 1].
  2. Properties and exact supremum norms of the C^2 polynomial mollifier
     phi(t) = (35/32) (1 - t^2)^3 on [-1, 1], simplex contraction margins,
     and minimal enclosing ball radii R_m^2 of standard simplices.
  3. Theorem 1 (Separately Concave Stability Inequality) numerically on
     explicit non-separately-concave test functions on [0, 1]^2.
  4. Theorem 2 (Ma-Ishwar Alternating Concave-Envelope Convergence Rate) on:
     (a) Binary asymmetric correlated two-way lossy source coding (Hamming),
     (b) Binary AND interactive function-computation benchmark.
  5. Tightened 3-Round Exact-Zero Repair Lemma on 50 random rational instances
     (including sources with zero probabilities and off-diagonal zero distortions).
  6. Closed-form Theorem 2 and Theorem 3(a)-(b) convergence-rate bounds across
     parameter regimes.

Requires only Python stdlib, numpy, and scipy. Exits with status 0 iff all checks pass.
"""

import math
import numpy as np
from scipy import integrate


def h2(x):
    """Binary entropy in bits, vectorized or scalar."""
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    mask = (x > 0.0) & (x < 1.0)
    xm = x[mask]
    out[mask] = -xm * np.log2(xm) - (1.0 - xm) * np.log2(1.0 - xm)
    return out if out.ndim > 0 else float(out)


def phi(t):
    t = np.asarray(t, dtype=float)
    return np.where(np.abs(t) <= 1.0, (35.0 / 32.0) * (1.0 - t**2) ** 3, 0.0)


def phi_p(t):
    t = np.asarray(t, dtype=float)
    return np.where(np.abs(t) <= 1.0, -(105.0 / 16.0) * t * (1.0 - t**2) ** 2, 0.0)


def phi_pp(t):
    t = np.asarray(t, dtype=float)
    return np.where(
        np.abs(t) <= 1.0,
        (105.0 / 16.0) * (1.0 - t**2) * (5.0 * t**2 - 1.0),
        0.0,
    )


def simplex_radius_sq(m):
    """
    Squared radius R_m^2 of a ball enclosing the affine simplex
    Delta_tilde_m = {u in R_{>=0}^{m-1} : sum u_i <= 1} for m >= 2.
    Center is (1/2) for m = 2, and (1/(m-1)) * 1 for m >= 3.
    """
    assert m >= 2
    if m == 2:
        return 0.25
    return (m - 2.0) / (m - 1.0)


def kappa(k, l):
    """
    Explicit constant kappa(k, l) from Theorem 1 / Theorem 2 for k, l >= 2,
    using rho_1 -> eta / (k(k-1)), rho_2 -> eta / (l(l-1)) and minimal enclosing
    simplex radii R_k^2, R_l^2.
    """
    assert k >= 2 and l >= 2
    phi_inf = 35.0 / 32.0
    c2 = 3675.0 / 512.0  # ||phi''||_inf * ||phi||_inf
    d = k + l - 2
    vol_inv = math.factorial(k - 1) * math.factorial(l - 1)
    factor_geom = ((k * (k - 1)) ** (k - 1)) * ((l * (l - 1)) ** (l - 1))
    block_a = simplex_radius_sq(k) * ((k - 1) ** 3) * (k**2)
    block_b = simplex_radius_sq(l) * ((l - 1) ** 3) * (l**2)
    return (c2 * (phi_inf ** (d - 2)) / vol_inv) * factor_geom * max(block_a, block_b)


def upper_concave_hull_1d(xs, ys):
    """
    Exact upper concave envelope of points (xs[i], ys[i]) on sorted xs,
    evaluated at xs, using Andrew's monotone chain in O(N).
    """
    n = len(xs)
    hull = []
    for i in range(n):
        while len(hull) >= 2:
            i1, i2 = hull[-2], hull[-1]
            cross = (xs[i2] - xs[i1]) * (ys[i] - ys[i1]) - (ys[i2] - ys[i1]) * (
                xs[i] - xs[i1]
            )
            if cross >= -1e-15:
                hull.pop()
            else:
                break
        hull.append(i)
    hx = xs[hull]
    hy = ys[hull]
    return np.interp(xs, hx, hy)


def conc_a_2d(Z, xs):
    out = np.empty_like(Z)
    for j in range(Z.shape[1]):
        out[:, j] = upper_concave_hull_1d(xs, Z[:, j])
    return out


def conc_b_2d(Z, ys):
    out = np.empty_like(Z)
    for i in range(Z.shape[0]):
        out[i, :] = upper_concave_hull_1d(ys, Z[i, :])
    return out


# ---------------------------------------------------------------------------
# Check 1: Elementary entropy inequality, C^2 mollifier, simplex geometry
# ---------------------------------------------------------------------------
def check_1_elementary_and_kernel():
    print("=== Check 1: Entropy inequality, C^2 mollifier, simplex geometry ===")
    xs = np.concatenate([np.logspace(-12, -1, 5000), np.linspace(0.1, 1.0, 5000)])
    lhs = h2(xs)
    rhs = xs * np.log2(math.e / xs)
    assert np.all(lhs <= rhs + 1e-14), "h_2(x) <= x log_2(e/x) failed"
    assert np.all(lhs <= 2.0 * np.sqrt(xs * (1.0 - xs)) + 1e-14), "h_2 sqrt bound failed"
    print("  [PASS] h_2(x) <= x log_2(e/x) and h_2(x) <= 2 sqrt(x(1-x)) verified.")

    integral_val, _ = integrate.quad(lambda t: float(phi(t)), -1.0, 1.0)
    assert abs(integral_val - 1.0) < 1e-13
    for pt in [-1.0, 1.0]:
        assert abs(float(phi(pt))) < 1e-15
        assert abs(float(phi_p(pt))) < 1e-15
        assert abs(float(phi_pp(pt))) < 1e-15

    ts = np.linspace(-1.0, 1.0, 200001)
    phi_inf_exact = 35.0 / 32.0
    phip_inf_exact = 21.0 / (5.0 * math.sqrt(5.0))
    phipp_inf_exact = 105.0 / 16.0
    c2_exact = 3675.0 / 512.0

    assert abs(np.max(np.abs(phi(ts))) - phi_inf_exact) < 1e-10
    assert abs(np.max(np.abs(phi_p(ts))) - phip_inf_exact) < 1e-8
    assert abs(np.max(np.abs(phi_pp(ts))) - phipp_inf_exact) < 1e-10
    assert phip_inf_exact**2 < c2_exact
    assert abs(kappa(2, 2) - 3675.0 / 128.0) < 1e-12
    print(
        f"  [PASS] Mollifier verified: ||phi||={phi_inf_exact:.6f}, "
        f"||phi'||={phip_inf_exact:.6f}, ||phi''||={phipp_inf_exact:.6f}, "
        f"C_2={c2_exact:.6f}, kappa(2,2)=3675/128={kappa(2,2):.6f}."
    )

    # Simplex contraction margin and displacement for rho = (1 - eps0) * eta / (k(k-1))
    # AND minimal enclosing ball radius R_k^2
    rng = np.random.default_rng(42)
    for k in [2, 3, 4, 5, 6]:
        # Check minimal enclosing ball at all vertices of Delta_tilde_k
        c_k = np.full(k - 1, 0.5 if k == 2 else 1.0 / (k - 1))
        verts = [np.zeros(k - 1)] + [np.eye(k - 1)[i] for i in range(k - 1)]
        max_r2 = max(float(np.sum((v - c_k) ** 2)) for v in verts)
        assert abs(max_r2 - simplex_radius_sq(k)) < 1e-14

        for eta in [0.05, 0.2, 0.5, 1.0]:
            for eps0 in [1e-4, 0.05]:
                rho = (1.0 - eps0) * eta / (k * (k - 1))
                pts = [np.eye(k)[i] for i in range(k)]
                for _ in range(150):
                    pts.append(rng.dirichlet(np.ones(k)))
                for a in pts:
                    u = a[:-1]
                    u_c = (1.0 - eta) * u + eta / k
                    for _ in range(8):
                        w = rng.choice([-rho, rho], size=k - 1)
                        u_shift = u_c - w
                        full_shift = np.append(u_shift, 1.0 - np.sum(u_shift))
                        assert np.min(full_shift) >= eps0 * eta / k - 1e-14
                        disp = np.max(np.abs(full_shift - a))
                        assert disp <= eta + 1e-14
    print(
        "  [PASS] Simplex margin >= eps0*eta/k, displacement <= eta, and enclosing "
        "ball radii R_k^2 verified for k=2..6."
    )


# ---------------------------------------------------------------------------
# Check 2: Theorem 1 (Separately Concave Stability Inequality) on [0, 1]^2
# ---------------------------------------------------------------------------
def check_2_stability_theorem():
    print("\n=== Check 2: Numerical verification of Theorem 1 on [0, 1]^2 ===")
    N = 121
    xs = np.linspace(0.0, 1.0, N)
    A, B = np.meshgrid(xs, xs, indexing="ij")

    f = np.sin(math.pi * A) * (0.2 + 0.8 * (2.0 * B - 1.0) ** 2) + 0.3 * (
        2.0 * A - 1.0
    ) ** 2 * np.sin(math.pi * B)
    f = f - np.min(f)

    G = f.copy()
    for _ in range(200):
        G_new = conc_b_2d(conc_a_2d(G, xs), xs)
        if np.max(np.abs(G_new - G)) < 1e-12:
            G = G_new
            break
        G = G_new

    dx = xs[1] - xs[0]
    h = f.copy()
    for r in range(1, 15):
        if r % 2 == 1:
            h = conc_a_2d(h, xs)
            h_next = conc_b_2d(h, xs)
        else:
            h = conc_b_2d(h, xs)
            h_next = conc_a_2d(h, xs)
        e = np.maximum(0.0, h_next - h)
        int_e = np.trapezoid(np.trapezoid(e, xs, axis=1), xs, axis=0)
        true_gap = float(np.max(G - h))
        L_h = max(
            np.max(np.abs(np.diff(h, axis=0))) / dx,
            np.max(np.abs(np.diff(h, axis=1))) / dx,
        )
        # Theorem 1 bound: inf_{eta in (0,1]} [2 * omega(eta) + (kappa(2,2) / (2 * Vol(S) * eta^4)) * int_e]
        # Note: for k=l=2, Vol(S) = 1 and kappa(2,2) = 3675/128; the factor 1/2 in Thm 1
        # comes from (beta * R^2 / 2) where R^2 is already inside kappa(k,l),
        # and int_e replaces 2*M*Vol(S)/(Q-3). Let's check exact factor:
        # beta * R^2 / 2 = (1/2) * (kappa(k,l) / (Vol(S) * eta^{k+l})) * int_e!
        etas = np.logspace(-3, 0, 250)
        bounds = 2.0 * L_h * etas + (kappa(2, 2) / (2.0 * etas**4)) * int_e
        thm1_bound = float(np.min(bounds))
        assert true_gap <= thm1_bound + 1e-9, (
            f"Theorem 1 violated at r={r}: gap={true_gap} > bound={thm1_bound}"
        )
        if r in [1, 2, 3, 5, 10]:
            print(
                f"  r={r:2d}: int_e={int_e:.3e}, true_gap={true_gap:.3e}, "
                f"Thm1_bound={thm1_bound:.3e} (valid)"
            )
    print("  [PASS] Theorem 1 verified across all 14 alternating iterates.")


# ---------------------------------------------------------------------------
# Check 3: Theorem 2 on Two-Way Lossy Source Coding & Binary AND Benchmark
# ---------------------------------------------------------------------------
def compute_F_lambda_binary(P, d1, d2, lam1, lam2, xs):
    n = len(xs)
    F = np.zeros((n, n))
    maps = [(0, 0), (0, 1), (1, 0), (1, 1)]
    for i, a0 in enumerate(xs):
        a_vec = np.array([a0, 1.0 - a0])
        for j, b0 in enumerate(xs):
            b_vec = np.array([b0, 1.0 - b0])
            u = P * np.outer(a_vec, b_vec)
            Z = float(np.sum(u))
            if Z <= 1e-15:
                F[i, j] = 0.0
                continue
            q = u / Z
            q_y = np.sum(q, axis=0)
            h_x_y = sum(
                q_y[y] * h2(q[0, y] / q_y[y]) for y in range(2) if q_y[y] > 1e-15
            )
            q_x = np.sum(q, axis=1)
            h_y_x = sum(
                q_x[x] * h2(q[x, 0] / q_x[x]) for x in range(2) if q_x[x] > 1e-15
            )
            B_val = Z * (h_x_y + h_y_x)
            L1 = min(
                sum(u[x, y] * d1[x, m[y]] for x in range(2) for y in range(2))
                for m in maps
            )
            L2 = min(
                sum(u[x, y] * d2[y, m[x]] for x in range(2) for y in range(2))
                for m in maps
            )
            F[i, j] = B_val - lam1 * L1 - lam2 * L2
    return F


def thm2_closed_form_bound(Q, k, l, A0):
    """Exact closed-form Theorem 2 upper bound on sup(G_lambda - G_lambda^(Q)) for Q >= 4."""
    assert Q >= 4
    N = k + l
    M = math.log2(k * l)
    K1 = kappa(k, l) * M
    eta_star = min(0.25, (K1 / (4.0 * A0 * (Q - 3))) ** (1.0 / (N + 1)))
    prefactor = 2.0 + (2.0 / A0) * math.log2(math.e / (2.0 * eta_star))
    return prefactor * ((4.0 * A0) ** (N / (N + 1))) * ((K1 / (Q - 3)) ** (1.0 / (N + 1)))


def check_3_alternating_envelope_benchmarks():
    print("\n=== Check 3: Theorem 2 on 2-Way Lossy Source Coding & Binary AND ===")
    n_grid = 101
    xs = np.linspace(0.0, 1.0, n_grid)
    mid = n_grid // 2

    # 3a. Asymmetric binary correlated source with Hamming distortion
    P = np.array([[0.45, 0.15], [0.10, 0.30]])
    d1 = np.array([[0.0, 1.0], [1.0, 0.0]])
    d2 = np.array([[0.0, 1.0], [1.0, 0.0]])
    lam1, lam2 = 2.5, 2.5
    F = compute_F_lambda_binary(P, d1, d2, lam1, lam2, xs)

    iterates = [F.copy()]
    G = F.copy()
    for q in range(1, 51):
        G = conc_a_2d(G, xs) if q % 2 == 1 else conc_b_2d(G, xs)
        iterates.append(G.copy())

    G_lim = iterates[-1].copy()
    for q in range(51, 301):
        G_lim = conc_a_2d(G_lim, xs) if q % 2 == 1 else conc_b_2d(G_lim, xs)

    for q in range(len(iterates) - 1):
        assert np.all(iterates[q + 1] >= iterates[q] - 1e-12)
    assert np.min(iterates[2]) >= -1e-12
    assert iterates[10][mid, mid] > iterates[2][mid, mid] + 1e-4

    A0 = math.log2(4) + lam1 * 1.0 + lam2 * 1.0
    for q in [4, 6, 10, 20, 50]:
        gap = float(np.max(G_lim - iterates[q]))
        bnd = thm2_closed_form_bound(q, 2, 2, A0)
        assert gap <= bnd + 1e-12
    print(
        f"  [PASS] Binary Hamming (lam=2.5): G^(0)(s0)={iterates[0][mid,mid]:.6f}, "
        f"G^(2)(s0)={iterates[2][mid,mid]:.6f}, G^(10)(s0)={iterates[10][mid,mid]:.6f}, "
        f"G_lim(s0)={G_lim[mid,mid]:.6f}."
    )

    # 3b. Binary AND benchmark (both exact zero-error and penalized lossy)
    P_unif = np.full((2, 2), 0.25)
    B_unif = compute_F_lambda_binary(
        P_unif, np.zeros((2, 2)), np.zeros((2, 2)), 0.0, 0.0, xs
    )
    A_grid, B_grid = np.meshgrid(xs, xs, indexing="ij")
    L_and = 0.25 * (1.0 - B_grid) * np.minimum(A_grid, 1.0 - A_grid) + 0.25 * (
        1.0 - A_grid
    ) * np.minimum(B_grid, 1.0 - B_grid)

    F_and_exact = np.where(L_and <= 1e-15, B_unif, -1e6)
    G_and = F_and_exact.copy()
    r_and = []
    for q in range(1, 61):
        G_and = conc_a_2d(G_and, xs) if q % 2 == 1 else conc_b_2d(G_and, xs)
        r_and.append(2.0 - 4.0 * float(G_and[mid, mid]))
    assert r_and[1] > r_and[3] > r_and[9] > r_and[19] > r_and[59]
    print(
        f"  [PASS] Binary AND (zero-error): R^(2)={r_and[1]:.5f}, R^(4)={r_and[3]:.5f}, "
        f"R^(10)={r_and[9]:.5f}, R^(20)={r_and[19]:.5f}, R^(60)={r_and[59]:.5f}."
    )

    lam_and = 8.0
    F_and_pen = B_unif - lam_and * L_and
    G_pen = F_and_pen.copy()
    pen_iterates = [G_pen.copy()]
    for q in range(1, 41):
        G_pen = conc_a_2d(G_pen, xs) if q % 2 == 1 else conc_b_2d(G_pen, xs)
        pen_iterates.append(G_pen.copy())
    G_pen_lim = G_pen.copy()
    for q in range(41, 201):
        G_pen_lim = conc_a_2d(G_pen_lim, xs) if q % 2 == 1 else conc_b_2d(G_pen_lim, xs)
    A0_and = math.log2(4) + lam_and * 2.0
    for q in [4, 8, 16, 40]:
        gap = float(np.max(G_pen_lim - pen_iterates[q]))
        bnd = thm2_closed_form_bound(q, 2, 2, A0_and)
        assert gap <= bnd + 1e-12
    print(
        f"  [PASS] Penalized binary AND (lam={lam_and}): G^(2)(s0)={pen_iterates[2][mid,mid]:.5f}, "
        f"G^(4)(s0)={pen_iterates[4][mid,mid]:.5f}, G^(10)(s0)={pen_iterates[10][mid,mid]:.5f}, "
        f"G_lim(s0)={G_pen_lim[mid,mid]:.5f}, all gaps <= Thm 2 bound."
    )


# ---------------------------------------------------------------------------
# Check 4: Tightened 3-Round Exact-Zero Repair Lemma
# ---------------------------------------------------------------------------
def cond_entropy_xy_given_t(joint_xyt):
    k, l, T = joint_xyt.shape
    h_x_yt = 0.0
    for y in range(l):
        for t in range(T):
            pyt = float(np.sum(joint_xyt[:, y, t]))
            if pyt > 1e-15:
                ps = joint_xyt[:, y, t] / pyt
                mask = ps > 1e-15
                h_x_yt += pyt * float(-np.sum(ps[mask] * np.log2(ps[mask])))
    h_y_xt = 0.0
    for x in range(k):
        for t in range(T):
            pxt = float(np.sum(joint_xyt[x, :, t]))
            if pxt > 1e-15:
                ps = joint_xyt[x, :, t] / pxt
                mask = ps > 1e-15
                h_y_xt += pxt * float(-np.sum(ps[mask] * np.log2(ps[mask])))
    return h_x_yt + h_y_xt


def check_4_three_round_repair():
    print("\n=== Check 4: Tightened 3-Round Exact-Zero Repair Lemma ===")
    rng = np.random.default_rng(12345)
    num_trials = 50
    for trial in range(num_trials):
        k = int(rng.integers(2, 5))
        l = int(rng.integers(2, 5))
        K = k * l
        w = rng.integers(0, 10, size=(k, l))
        if np.sum(w) == 0:
            w[0, 0] = 1
        P = w / float(np.sum(w))
        p_min = float(np.min(P[P > 0]))

        d1 = rng.integers(0, 4, size=(k, k)).astype(float)
        np.fill_diagonal(d1, 0.0)
        d2 = rng.integers(0, 4, size=(l, l)).astype(float)
        np.fill_diagonal(d2, 0.0)
        pos_d = [v for v in np.concatenate([d1.ravel(), d2.ravel()]) if v > 0]
        d_min_pos = min(pos_d) if pos_d else 1.0

        J_choice = trial % 3
        J = [0] if J_choice == 0 else ([1] if J_choice == 1 else [0, 1])

        K0 = rng.dirichlet(np.ones(2), size=k)
        K1 = rng.dirichlet(np.ones(2), size=(l, 2))
        joint = np.zeros((k, l, 4))
        ref_joint = np.zeros((k, l, 4))
        for x in range(k):
            for y in range(l):
                for m0 in range(2):
                    for m1 in range(2):
                        t = 2 * m0 + m1
                        prob_t_xy = K0[x, m0] * K1[y, m0, m1]
                        joint[x, y, t] = P[x, y] * prob_t_xy
                        ref_joint[x, y, t] = (1.0 / K) * prob_t_xy

        phi1 = rng.integers(0, k, size=(4, l))
        phi2 = rng.integers(0, l, size=(4, k))

        C_p = cond_entropy_xy_given_t(P[:, :, None])
        r_old = C_p - cond_entropy_xy_given_t(joint)
        dist1_old = sum(
            joint[x, y, t] * d1[x, phi1[t, y]]
            for x in range(k)
            for y in range(l)
            for t in range(4)
        )
        dist2_old = sum(
            joint[x, y, t] * d2[y, phi2[t, x]]
            for x in range(k)
            for y in range(l)
            for t in range(4)
        )
        tau = (dist1_old if 0 in J else 0.0) + (dist2_old if 1 in J else 0.0)

        trans_id_dict = {}
        entries = []
        e_actual = 0.0
        dist1_new = 0.0
        dist2_new = 0.0
        for t in range(4):
            w_t = float(np.sum(ref_joint[:, :, t]))
            if w_t <= 1e-15:
                continue
            ref_post = ref_joint[:, :, t] / w_t
            a_t = np.sum(ref_post, axis=1)
            b_t = np.sum(ref_post, axis=0)
            R_t, C_t = set(), set()
            for x in range(k):
                for y in range(l):
                    if P[x, y] * a_t[x] * b_t[y] > 1e-15:
                        hard_loss = (d1[x, phi1[t, y]] if 0 in J else 0.0) + (
                            d2[y, phi2[t, x]] if 1 in J else 0.0
                        )
                        if hard_loss > 0.0:
                            if a_t[x] <= b_t[y]:
                                R_t.add(x)
                            else:
                                C_t.add(y)
            for x in range(k):
                for y in range(l):
                    mass = joint[x, y, t]
                    if mass <= 1e-15:
                        continue
                    m2 = (1, x) if x in R_t else (0,)
                    if m2[0] == 1:
                        m3 = (2, y)
                        m4 = 0
                    elif y in C_t:
                        m3 = (1, y)
                        m4 = x
                    else:
                        m3 = (0,)
                        m4 = 0
                    full_t = (t, m2, m3, m4)
                    if full_t not in trans_id_dict:
                        trans_id_dict[full_t] = len(trans_id_dict)
                    entries.append((x, y, trans_id_dict[full_t], mass))
                    if (x in R_t) or (y in C_t):
                        e_actual += mass
                    else:
                        dist1_new += mass * d1[x, phi1[t, y]]
                        dist2_new += mass * d2[y, phi2[t, x]]

        joint_new = np.zeros((k, l, max(1, len(trans_id_dict))))
        for x, y, tid, mass in entries:
            joint_new[x, y, tid] += mass
        r_new = C_p - cond_entropy_xy_given_t(joint_new)

        if 0 in J:
            assert dist1_new <= 1e-14
        else:
            assert dist1_new <= dist1_old + 1e-13
        if 1 in J:
            assert dist2_new <= 1e-14
        else:
            assert dist2_new <= dist2_old + 1e-13

        theta = min(1.0, K * math.sqrt(tau / (p_min * d_min_pos)))
        assert e_actual <= theta + 1e-12
        psi_tau = min(
            math.log2(K),
            float(h2(min(theta, 0.5))) + theta * (math.log2(3.0) + math.log2(K)),
        )
        assert r_new - r_old <= psi_tau + 1e-12
    print(
        f"  [PASS] All {num_trials} random rational instances satisfied exact-zero hard "
        "distortions, weakly decreasing soft distortions, e <= theta, and "
        "r(pi') - r(pi) <= Psi(tau) in <= 3 extra alternating rounds."
    )


# ---------------------------------------------------------------------------
# Check 5: Closed-form Theorem 3(a) and 3(b) rate-gap bounds sanity check
# ---------------------------------------------------------------------------
def check_5_closed_form_theorem3():
    print("\n=== Check 5: Closed-form Theorem 3(a) and 3(b) numerical evaluations ===")
    # 5a. Theorem 3(a): strictly positive distortions D_min > 0, k = l = 2
    k, l = 2, 2
    K = k * l
    M = math.log2(K)
    D_max, D_min = 1.0, 0.1
    A0_max = M * (1.0 + D_max / D_min)
    prev_val = float("inf")
    for q in [10**6, 10**10, 10**14, 10**18, 10**22]:
        gap_bound = K * thm2_closed_form_bound(q - 1, k, l, A0_max)
        assert gap_bound < prev_val
        prev_val = gap_bound
        print(f"  Thm 3(a) (k=l=2, D_max/D_min=10) q={q:.0e}: R^(q) - R^* <= {gap_bound:.4e}")
    assert prev_val < 0.05

    # 5b. Theorem 3(b): zero-distortion face (J = {1, 2}, p_min = 0.1, d_min^+ = 1)
    p_min = 0.1
    d_min_pos = 1.0
    N = k + l
    prev_zero = float("inf")
    for q in [10**10, 10**20, 10**30, 10**40, 10**50]:
        # Optimal balancing t ~ (q - 7)^{-2 / (3N + 1)}
        t_opt = min(1.0, (q - 7) ** (-2.0 / (3 * N + 1)))
        A0_t = M * (1.0 + D_max / t_opt)
        theta = min(1.0, K * math.sqrt(2.0 * t_opt / (p_min * d_min_pos)))
        psi_val = min(
            math.log2(K),
            float(h2(min(theta, 0.5))) + theta * (math.log2(3.0) + math.log2(K)),
        )
        zero_bound = K * thm2_closed_form_bound(q - 4, k, l, A0_t) + psi_val
        assert zero_bound < prev_zero
        prev_zero = zero_bound
        print(f"  Thm 3(b) (k=l=2, zero-face, p_min=0.1) q={q:.0e}: R^(q) - R^* <= {zero_bound:.4e}")
    assert prev_zero < 0.05

    # 5c. Small-Q regime check (no threshold assumption needed for Theorem 2)
    for k_t, l_t in [(2, 2), (2, 3), (3, 3)]:
        M_t = math.log2(k_t * l_t)
        A0_t = M_t + 5.0
        for Q_t in [4, 5, 10, 100]:
            val = thm2_closed_form_bound(Q_t, k_t, l_t, A0_t)
            assert val > 0.0 and math.isfinite(val)
            eta_s = min(
                0.25,
                (kappa(k_t, l_t) * M_t / (4.0 * A0_t * (Q_t - 3)))
                ** (1.0 / (k_t + l_t + 1)),
            )
            if eta_s >= 0.25 - 1e-15:
                assert val >= M_t
    print("  [PASS] Closed-form Theorem 3(a)-(b) bounds and small-Q regime verified.")


if __name__ == "__main__":
    check_1_elementary_and_kernel()
    check_2_stability_theorem()
    check_3_alternating_envelope_benchmarks()
    check_4_three_round_repair()
    check_5_closed_form_theorem3()
    print("\nALL CHECKS PASSED SUCCESSFULLY.")
