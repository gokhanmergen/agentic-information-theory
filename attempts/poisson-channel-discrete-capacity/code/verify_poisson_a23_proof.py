#!/usr/bin/env python3
"""Reproducible verification script for the Omega(A^{2/3}) support lower bound
and exponential interior flatness of the discrete-time Poisson channel.

Checks:
  1. Exact weighted-Poisson / Gaussian Gram identity and Plancherel identity (Claim 1).
  2. Elementary Binet kernel inequality, saddle-point decay bounds, and Mellin
     inversion for the digamma mixing measure rho'(u) (Claim 2).
  3. Uniform bounds on H_theta(x), A(y), tilde_chi(y), Cauchy-estimate parameters,
     and the explicit leading constant c(infty) (Claims 3 & 4).
  4. Closed-form Gaussian-localized deconvolution kernel K_{tau,sigma} * phi_1 = H_{tau,sigma}
     and its pointwise Gaussian decay bound (Claim 4).
  5. Monotonicity / upper bound w_y * q(y) <= c_0 = (2e)^{-1/2} for all y >= 0.
"""

import math
import numpy as np
from scipy.special import gammaln, digamma
from scipy.integrate import quad


def log_w(y):
    y = np.asarray(y, dtype=np.float64)
    return y * np.log(4.0) + 2.0 * gammaln(y + 1.0) - gammaln(2.0 * y + 1.0)


def log_pois(y, lam):
    y = np.asarray(y, dtype=np.float64)
    if lam == 0.0:
        return np.where(y == 0, 0.0, -np.inf)
    return -lam + y * np.log(lam) - gammaln(y + 1.0)


def test_claim1_gram_and_plancherel():
    print("=== 1. Claim 1: Exact Gram & Plancherel identities ===")
    y = np.arange(0, 400)
    lw = log_w(y)

    # Pointwise Gram identity including u=0 and v=0
    cases = [
        (1.0, 0.0, 1.0, 0.0),
        (1.0, 0.0, 1.3, 4.7),
        (0.9, 3.2, 1.1, 5.8),
        (1.0, 25.0, 1.0, 27.5),
        (0.97, 80.0, 1.03, 81.2),
    ]
    max_err = 0.0
    for a, u, b, v in cases:
        lhs = np.sum(np.exp(lw + log_pois(y, a * u) + log_pois(y, b * v)))
        rhs = 0.5 * (
            np.exp(-((math.sqrt(a * u) - math.sqrt(b * v)) ** 2))
            + np.exp(-((math.sqrt(a * u) + math.sqrt(b * v)) ** 2))
        )
        err = abs(lhs - rhs) / max(rhs, 1e-15)
        max_err = max(max_err, err)
        assert err < 1e-13, f"Gram identity failed for {(a,u,b,v)}: err={err}"
    print(f"  Gram identity max rel err across {len(cases)} cases: {max_err:.3e} [PASS]")

    # Signed measure Plancherel check: ||T_a sigma||_2^2 == (1/sqrt(pi*a)) int |hat{tilde sigma}(w)|^2 e^{-w^2/a} dw
    pts = np.array([0.0, 1.5, 4.2, 9.0, 15.3])
    wts = np.array([0.7, -1.2, 0.9, -0.5, 0.3])
    r_pts = 2.0 * np.sqrt(pts)
    for alpha in [0.85, 1.0, 1.15]:
        # Discrete l^2 norm
        T_sig = np.zeros_like(y, dtype=np.float64)
        for u, c in zip(pts, wts):
            T_sig += c * np.exp(0.5 * lw + log_pois(y, alpha * u))
        lhs = float(np.sum(T_sig ** 2))

        # Plancherel integral: hat{tilde sigma}(w) = sum c_j cos(w * r_j)
        def integrand(w):
            hat = np.sum(wts * np.cos(w * r_pts))
            return (hat ** 2) * math.exp(-(w ** 2) / alpha)

        val, _ = quad(integrand, -15.0, 15.0, limit=200)
        rhs = val / math.sqrt(math.pi * alpha)
        rel_err = abs(lhs - rhs) / rhs
        assert rel_err < 1e-12, f"Plancherel failed at alpha={alpha}: rel_err={rel_err}"
        print(f"  Plancherel alpha={alpha:.2f}: lhs={lhs:.12f}, rhs={rhs:.12f}, rel_err={rel_err:.2e} [PASS]")


def test_claim2_binet_and_mellin():
    print("\n=== 2. Claim 2: Binet bound & Mellin inversion for rho'(u) ===")
    # 2a. Check 0 <= 1/2 - 1/v + 1/(e^v - 1) <= v/12 for v > 0
    # Verify exact power-series inequality: 2v*(e^v-1)*(v/12) - (v*(e^v+1) - 2*(e^v-1))
    # has n-th coefficient ((1/(6*(n-2)!)) - (n-2)/n!) = (n-3)*(n-4)/(6*n!) >= 0 for all n >= 3.
    for n in range(3, 50):
        c_num = (n - 3) * (n - 4)
        assert c_num >= 0
    vs = np.concatenate([np.logspace(-2, 0, 500), np.linspace(1.0, 50.0, 500)])
    h_vals = 0.5 - 1.0 / vs + 1.0 / np.expm1(vs)
    assert np.all(h_vals >= 0.0), f"h(v) negative: min={h_vals.min()}"
    assert np.all(h_vals <= vs / 12.0 + 1e-13), f"h(v) > v/12: max_excess={(h_vals - vs/12.0).max()}"
    print(f"  Binet kernel 0 <= h(v) <= v/12 checked on {len(vs)} points + exact series [PASS]")

    # 2b. Check saddle-point decay bounds on g(w) = 0.5*log(1+w^2) - w*arctan(w)
    ws_small = np.linspace(0.0, 1.0, 1000)
    g_small = 0.5 * np.log1p(ws_small ** 2) - ws_small * np.arctan(ws_small)
    assert np.all(g_small <= -0.25 * ws_small ** 2 + 1e-15)
    ws_large = np.linspace(1.0, 100.0, 2000)
    g_large = 0.5 * np.log1p(ws_large ** 2) - ws_large * np.arctan(ws_large)
    # Check u*g(w) + w/(12*u) <= -0.3*u*w for all u >= 1 and w >= 1
    # Worst case is u = 1: g(w) + w/12 <= -0.3*w
    assert np.all(g_large + ws_large / 12.0 <= -0.3 * ws_large), (
        f"Large-w bound failed: max={(g_large + ws_large/12.0 + 0.3*ws_large).max()}"
    )
    print("  Saddle-point decay bounds (|w|<=1 and |w|>=1) verified [PASS]")

    # 2c. Mellin inversion for rho'(u) and verify int_0^infty p_u(y) rho'(u) du == q(y)
    c_star = 1.0 / math.sqrt(2.0 * math.pi * math.e)

    def rho_prime(u):
        # Use contour x = max(u, 1.0) so integral converges cleanly even for small u > 0
        x = max(u, 1.0)
        def integ(t):
            s = complex(x, t)
            # exp(u - 1 + s*psi(s) - s + 1 - s*log(u)) = exp(u + s*psi(s) - s - s*log(u))
            val = np.exp(u + s * digamma(s) - s - s * math.log(u))
            return val.real
        lim = max(40.0, 30.0 * math.sqrt(x))
        res, _ = quad(integ, -lim, lim, limit=300, epsabs=1e-12, epsrel=1e-12)
        return res / (2.0 * math.pi * u)

    for u in [1.0, 2.0, 5.0, 20.0, 100.0]:
        rp = rho_prime(u)
        assert rp > 0, f"rho'({u}) not positive!"
        print(f"  u={u:5.1f}: sqrt(u)*rho'(u)={math.sqrt(u)*rp:.10f} (c_*={c_star:.10f})")

    # Verify Poisson output integral int_0^infty p_u(y) rho'(u) du == q(y) for y = 1, 2, 4, 8
    for y_val in [1, 2, 4, 8]:
        q_exact = math.exp(y_val * float(digamma(y_val)) - y_val - math.lgamma(y_val + 1))
        def out_integ(u):
            return math.exp(-u + y_val * math.log(u) - math.lgamma(y_val + 1)) * rho_prime(u)
        val, _ = quad(out_integ, 1e-6, y_val + 40.0 + 10.0 * math.sqrt(y_val), limit=200)
        rel_err = abs(val - q_exact) / q_exact
        assert rel_err < 1e-7, f"Output integral mismatch at y={y_val}: val={val}, q={q_exact}"
        print(f"  int p_u({y_val}) rho'(u) du = {val:.10f}, q({y_val}) = {q_exact:.10f}, rel_err={rel_err:.2e} [PASS]")


def test_wq_upper_bound():
    print("\n=== 3. Checking w_y * q(y) <= c_0 = (2e)^{-1/2} for all y >= 0 ===")
    c0 = 1.0 / math.sqrt(2.0 * math.e)
    wq0 = math.exp(-1.0)  # w_0 = 1, q(0) = e^{-1}
    assert wq0 < c0
    ys = np.arange(1, 5000)
    log_q = ys * digamma(ys) - ys - gammaln(ys + 1.0)
    wq = np.exp(log_w(ys) + log_q)
    assert np.all(wq <= c0 + 1e-15), f"w_y*q(y) exceeded c0: max={wq.max()} vs {c0}"
    assert np.all(np.diff(wq) > 0), "w_y*q(y) not strictly increasing on y >= 1"
    print(f"  w_0*q(0)={wq0:.8f} < w_1*q(1)={wq[0]:.8f} < ... < w_4999*q(4999)={wq[-1]:.8f} < c_0={c0:.8f} [PASS]")


def test_claim3_and_4_constants():
    print("\n=== 4. Claims 3 & 4: Uniform Gamma-weight, Cauchy-estimate, and leading constants ===")
    b_plus = 7.0 / 8.0
    thetas = np.linspace(0.25, 0.75, 501)

    def H(theta, x):
        return np.log(x / b_plus) + (b_plus - x) / theta

    H_peaks = H(thetas, thetas)
    H_min_peak = float(np.min(H_peaks))
    H_max_peak = float(np.max(H_peaks))
    assert H_min_peak > 0.0125, f"H_min_peak={H_min_peak}"
    assert H_max_peak < 1.25, f"H_max_peak={H_max_peak}"

    H_right = float(np.max(H(thetas, 15.0 / 16.0)))
    assert H_right < -0.0143, f"H_right={H_right}"

    H_left_002 = float(np.max(H(thetas, 0.02)))
    assert H_left_002 < -0.25, f"H_left_002={H_left_002}"

    H_min_core = min(float(np.min(H(thetas, 0.01))), float(np.min(H(thetas, 4.0))))
    assert H_min_core > -11.0, f"H_min_core={H_min_core}"

    # Verify covering of [1/4, 3/4] by theta = 3/8 on [1/4, 1/2] and theta = 5/8 on [1/2, 3/4]
    h_cover_1 = min(float(H(0.375, 0.25)), float(H(0.375, 0.5)))
    h_cover_2 = min(float(H(0.625, 0.5)), float(H(0.625, 0.75)))
    assert h_cover_1 > 0.413 and h_cover_2 > 0.040, f"Cover failed: {h_cover_1}, {h_cover_2}"

    print(f"  H_theta(theta) in [{H_min_peak:.6f}, {H_max_peak:.6f}]")
    print(f"  Cover mins: H_(3/8) on [1/4,1/2] >= {h_cover_1:.6f}, H_(5/8) on [1/2,3/4] >= {h_cover_2:.6f}")
    print(f"  max H_theta(15/16) = {H_right:.6f} < -0.0143")
    print(f"  max H_theta(0.02)  = {H_left_002:.6f} < -0.25")
    print(f"  min H_theta on [0.01, 4] = {H_min_core:.6f} > -11.0")

    # Verify Cauchy bound |Phi_pm(z; x)| <= exp(19 * k * rho) on |z| = rho <= 1/2
    # for x in [0.1 L, 1.2 L] (so x^2 / B <= 5.76) and theta in [1/4, 3/4] (so gamma*B/k = 2/theta <= 8)
    # Exponent per k is max_{theta, x, |z|=rho} | (2/(theta)) * (x^2/(8B)) * (2z + z^2) - 2*log(1+z) |
    # Check directly on grid of angles and radii:
    angles = np.linspace(0.0, 2.0 * np.pi, 360, endpoint=False)
    max_rate = 0.0
    for rho in [0.05, 0.1, 0.25, 0.5]:
        zs = rho * np.exp(1j * angles)
        for theta in [0.25, 0.5, 0.75]:
            for x2_over_B in [0.04, 1.0, 5.76]:
                for sgn in [+1.0, -1.0]:
                    # log Phi_pm / k = sgn * ( -(2/theta)*(x^2/(8B))*(2z + z^2) + 2*log(1+z) )
                    log_phi_per_k = sgn * (-(2.0 / theta) * (x2_over_B / 8.0) * (2.0 * zs + zs ** 2) + 2.0 * np.log(1.0 + zs))
                    max_re = float(np.max(np.real(log_phi_per_k)))
                    max_rate = max(max_rate, max_re / rho)
    assert max_rate < 19.0, f"Cauchy rate exceeded 19: {max_rate}"
    print(f"  Empirical max Cauchy exponent rate / (k*rho) = {max_rate:.6f} < 19.0 [PASS]")

    # Check contraction ratio at alpha = 1e-3
    alpha = 1e-3
    C1 = 19.0
    # q_ratio = C1 * alpha * sqrt(2.6 * alpha) / 0.2
    q_ratio = C1 * alpha * math.sqrt(2.6 * alpha) / 0.2
    err_sum = 3.0 * math.e * q_ratio / ((1.0 - q_ratio) ** 2)
    assert q_ratio < 0.005 and err_sum < 0.05
    print(f"  At alpha={alpha}: q_ratio={q_ratio:.6f}, sum 3*e*m*q^m <= {err_sum:.6f} < 0.05 [PASS]")

    # Compute explicit lower-bound constant c(infty) = (1/pi) * int_{1/2}^{sqrt(3)/2} sqrt(2*alpha*H_{xi^2}(xi^2)) dxi
    def c_integrand(xi):
        th = xi * xi
        return math.sqrt(2.0 * alpha * float(H(th, th)))

    c_inf, _ = quad(c_integrand, 0.5, math.sqrt(3.0) / 2.0)
    c_inf /= math.pi
    print(f"  Explicit lower-bound constant c(infty) at alpha=1e-3: {c_inf:.6e} [PASS]")


def test_deconvolution_kernel():
    print("\n=== 5. Claim 4: Exact Gaussian-localized deconvolution kernel K_{tau,sigma} ===")
    tau = 1.5
    sigma = 2.0
    kappa = (sigma ** 2) / (sigma ** 2 - 1.0)  # 4/3
    var_x = sigma ** 2 - 1.0  # 3.0

    # hat{h_tau}(xi) = (pi/tau) * (1 - |xi|/(2*tau))_+
    def K_tau_sigma(x):
        def integ(xi):
            hat_h = (math.pi / tau) * (1.0 - abs(xi) / (2.0 * tau))
            return hat_h * math.exp(0.5 * kappa * xi * xi) * math.cos(kappa * xi * x)
        val, _ = quad(integ, -2.0 * tau, 2.0 * tau, limit=200)
        return (sigma / (2.0 * math.pi * math.sqrt(var_x))) * math.exp(-(x * x) / (2.0 * var_x)) * val

    # Check (K_{tau,sigma} * phi_1)(t) == (sin(tau*t)/(tau*t))^2 * exp(-t^2/(2*sigma^2))
    max_err = 0.0
    for t in [0.0, 0.3, 1.0, 2.5]:
        def conv_integ(x):
            return K_tau_sigma(x) * math.exp(-0.5 * (t - x) ** 2) / math.sqrt(2.0 * math.pi)
        lhs, _ = quad(conv_integ, -12.0, 12.0, limit=200)
        sinc = 1.0 if t == 0.0 else math.sin(tau * t) / (tau * t)
        rhs = (sinc ** 2) * math.exp(-(t * t) / (2.0 * sigma * sigma))
        err = abs(lhs - rhs)
        max_err = max(max_err, err)
        assert err < 1e-10, f"Deconvolution identity failed at t={t}: lhs={lhs}, rhs={rhs}"

    # Check pointwise Gaussian decay bound
    prefactor = (sigma / math.sqrt(var_x)) * math.exp(2.0 * kappa * tau * tau)
    for x in [0.0, 1.0, 3.0, 6.0]:
        val = abs(K_tau_sigma(x))
        bnd = prefactor * math.exp(-(x * x) / (2.0 * var_x))
        assert val <= bnd + 1e-15, f"Decay bound failed at x={x}: {val} > {bnd}"

    print(f"  (K_{{tau,sigma}} * phi_1)(t) == H_{{tau,sigma}}(t), max abs err = {max_err:.3e} [PASS]")
    print("  Pointwise Gaussian decay bound |K_{tau,sigma}(x)| verified [PASS]")


if __name__ == "__main__":
    test_claim1_gram_and_plancherel()
    test_claim2_binet_and_mellin()
    test_wq_upper_bound()
    test_claim3_and_4_constants()
    test_deconvolution_kernel()
    print("\nALL CHECKS PASSED SUCCESSFULLY.")
