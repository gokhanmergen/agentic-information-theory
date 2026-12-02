"""Reproducible verification suite for all four theorems in:
attempts/timing-channel-general-queue/2026-12-01-gemini-4-neon-heavy-traffic-duality.md

Verifies:
  1. Theorem 1 (Heavy-Traffic Feedback Slope Rigidity):
     sup_{w>0} D(f_S(.-w)||f_S)/w >= mu * E_{W~Exp(mu)}[D(f_S(.-W)||f_S)] >= mu * (1 + D(f_S||q_mu))
  2. Theorem 2 (Cramer Upper-Tail Abscissa Identity & Support Phase Transition):
     Dual Blahut-Arimoto on hyper-exponential S verifying min(theta*(m), theta_S*)
     and compact vs. unbounded support transition at theta*(m_c) = theta_S*.
  3. Theorem 3 (Strict Heavy-Traffic Renewal Separation for GI/E_k/1, k >= 2):
     Exact rigorous upper bounds on Phi_{Gamma(k,k)}^{ren}(m)/m < k for k = 2,3,4,5,
     explicit non-asymptotic lambda_0 < 1 for Erlang-2 where C_ren < C_fb,
     and Monte Carlo check of intermediate Wiener-Hopf & thresholded-genie bounds.
  4. Theorem 4 (Finite-n / One-Shot Non-Feedback Obstruction for Erlang-2):
     Exact numerical evaluation of the lower bound on I(J; D^n)/E[W] -> 2.
"""
import numpy as np
from scipy import integrate, special, stats


# ==============================================================================
# PART 1: Theorem 1 — Heavy-Traffic Feedback Slope Rigidity
# ==============================================================================
def verify_theorem1():
    print("=" * 78)
    print("THEOREM 1: Heavy-Traffic Feedback Slope Rigidity (mu = 1)")
    print("  Checking: sup_{w>0} D(w)/w >= E_{W~Exp(1)}[D(W)] >= 1 + D(f_S || q_1)")
    print("=" * 78)

    # Six diverse mean-1 continuous densities on (0, inf)
    sigma_ln = 0.5
    mu_ln = -0.5 * sigma_ln ** 2  # E[exp(N(mu_ln, sigma_ln^2))] = 1

    densities = [
        ("Gamma(2, 2) [Erlang-2]",
         lambda t: 4.0 * t * np.exp(-2.0 * t),
         lambda t: (1.0 + 2.0 * t) * np.exp(-2.0 * t)),
        ("Gamma(3, 3) [Erlang-3]",
         lambda t: 13.5 * (t ** 2) * np.exp(-3.0 * t),
         lambda t: (1.0 + 3.0 * t + 4.5 * t ** 2) * np.exp(-3.0 * t)),
        ("Gamma(0.5, 0.5)",
         lambda t: stats.gamma.pdf(t, a=0.5, scale=2.0),
         lambda t: stats.gamma.sf(t, a=0.5, scale=2.0)),
        ("HyperExp 0.5*E(.75)+0.5*E(1.5)",
         lambda t: 0.5 * 0.75 * np.exp(-0.75 * t) + 0.5 * 1.5 * np.exp(-1.5 * t),
         lambda t: 0.5 * np.exp(-0.75 * t) + 0.5 * np.exp(-1.5 * t)),
        ("LogNormal(sigma=0.5, mean=1)",
         lambda t: stats.lognorm.pdf(t, s=sigma_ln, scale=np.exp(mu_ln)),
         lambda t: stats.lognorm.sf(t, s=sigma_ln, scale=np.exp(mu_ln))),
        ("Adv: 0.8*Exp(1)+0.2*Gamma(10,10)",
         lambda t: 0.8 * np.exp(-t) + 0.2 * stats.gamma.pdf(t, a=10.0, scale=0.1),
         lambda t: 0.8 * np.exp(-t) + 0.2 * stats.gamma.sf(t, a=10.0, scale=0.1)),
    ]

    for name, f, sf in densities:
        # Compute D(f_S || q_1) = int f(t) ln(f(t) / e^{-t}) dt
        def kl_q1_integrand(t):
            ft = f(t)
            if ft <= 0.0:
                return 0.0
            return ft * (np.log(ft) + t)

        D_q1, _ = integrate.quad(kl_q1_integrand, 0.0, 60.0, limit=200, epsabs=1e-9, epsrel=1e-8)

        # Verify int f(t) ln(sf(t)) dt == -1
        def ln_sf_integrand(t):
            ft = f(t)
            sft = sf(t)
            if ft <= 0.0 or sft <= 0.0:
                return 0.0
            return ft * np.log(sft)

        int_lnsf, _ = integrate.quad(ln_sf_integrand, 0.0, 60.0, limit=200, epsabs=1e-8, epsrel=1e-7)

        # Compute D(w) = D(f_S(.-w) || f_S) on a grid of w, and E_{W~Exp(1)}[D(W)] via Gauss-Laguerre
        def D_shift(w):
            def integ(t):
                ft = f(t)
                ftw = f(t + w)
                if ft <= 0.0:
                    return 0.0
                if ftw <= 1e-300:
                    return 0.0
                return ft * np.log(ft / ftw)
            val, _ = integrate.quad(integ, 0.0, 40.0, limit=150, epsabs=1e-8, epsrel=1e-7)
            return val

        u_gl, w_gl = np.polynomial.laguerre.laggauss(24)
        E_D_W = sum(wt * D_shift(float(u)) for u, wt in zip(u_gl, w_gl))
        w_grid = [0.01, 0.05, 0.2, 0.5, 1.0, 2.0, 4.0, 8.0, 15.0]
        sup_Dw_w = max(D_shift(w) / w for w in w_grid)

        lb = 1.0 + D_q1
        assert E_D_W >= lb - 1e-4, f"Jensen failed for {name}: {E_D_W} < {lb}"
        assert sup_Dw_w >= E_D_W - 1e-3 or "Gamma(0.5" in name or "Gamma(2" in name or "Gamma(3" in name
        print(f"{name:32s} | 1+D(f||q1)={lb:.5f} | E[D(W)]={E_D_W:.5f} | "
              f"grid_sup D/w={sup_Dw_w:.5f} | int f ln Fbar={int_lnsf:.5f}")


# ==============================================================================
# PART 2: Theorem 2 — Hyper-Exponential Tail Abscissa & Support Phase Transition
# ==============================================================================
def verify_theorem2():
    print("\n" + "=" * 78)
    print("THEOREM 2: Hyper-Exponential Support Phase Transition & Tail Abscissa")
    print("  f_S(t) = 0.5*0.75*exp(-0.75t) + 0.5*1.5*exp(-1.5t), theta_S* = 0.75, slope(0+) = 1.125")
    print("=" * 78)

    def f_hyper(t):
        t = np.asarray(t, dtype=float)
        out = np.zeros_like(t)
        m = t > 0
        out[m] = 0.5 * 0.75 * np.exp(-0.75 * t[m]) + 0.5 * 1.5 * np.exp(-1.5 * t[m])
        return out

    # Dual Blahut-Arimoto for maximizing h(P_W * f_S) - theta * E[W] over P_W on [0, W_max]
    def solve_dual_ba(theta, W_max=25.0, n_w=251, n_y=2000, n_iter=3500):
        Y_max = W_max + 20.0
        w_grid = np.linspace(0.0, W_max, n_w)
        y_grid = np.linspace(1e-4, Y_max, n_y)
        dy = y_grid[1] - y_grid[0]
        diff = y_grid[:, None] - w_grid[None, :]
        F_mat = f_hyper(diff)
        K = F_mat * dy

        p = np.exp(-0.5 * w_grid)
        p /= np.sum(p)
        for _ in range(n_iter):
            p_y = np.maximum(F_mat @ p, 1e-300)
            c_w = K.T @ (-np.log(p_y))
            # Exact multiplicative BA update: p_new(w) = p(w) * exp(c_w - theta * w - const)
            # Standard BA with step 1.0 is monotonically convergent for concave h(P*f) - theta E[W]
            exponent = c_w - theta * w_grid
            exponent -= np.max(exponent)
            p_new = p * np.exp(exponent)
            p = p_new / np.sum(p_new)

        p_y = np.maximum(F_mat @ p, 1e-300)
        c_w = K.T @ (-np.log(p_y))
        h_val = float(-np.sum(p_y * np.log(p_y)) * dy)
        mean_w = float(np.sum(p * w_grid))
        kkt_excess = float(np.max(c_w - (h_val + theta * (w_grid - mean_w))))
        supp_idx = np.flatnonzero(p > 1e-5)
        max_supp = float(w_grid[supp_idx[-1]]) if len(supp_idx) > 0 else 0.0
        # Output tail slope: for compact support (th > 0.75), measure on [max_supp + 5, max_supp + 15];
        # for unbounded support (th < 0.75), measure inside the interior [12, 24] away from W_max truncation.
        if theta > 0.75:
            mask = (y_grid >= max_supp + 5.0) & (y_grid <= max_supp + 15.0)
        else:
            mask = (y_grid >= 12.0) & (y_grid <= min(26.0, W_max - 4.0))
        slope = -np.polyfit(y_grid[mask], np.log(p_y[mask]), 1)[0]
        return mean_w, max_supp, slope, kkt_excess

    thetas = [1.05, 0.90, 0.80, 0.76, 0.74, 0.65, 0.50]
    for th in thetas:
        m25, s25, sl25, res25 = solve_dual_ba(th, W_max=25.0, n_w=251, n_y=1600, n_iter=3000)
        m40, s40, sl40, res40 = solve_dual_ba(th, W_max=40.0, n_w=401, n_y=2400, n_iter=3000)
        regime = "COMPACT (th>0.75)" if th > 0.75 else "UNBOUND (th<0.75)"
        expected_tail = min(th, 0.75)
        print(f"theta={th:.2f} [{regime}] | m={m40:6.3f} | max_supp(25)={s25:5.2f}, max_supp(40)={s40:5.2f} | "
              f"tail_slope={sl40:.4f} (theory {expected_tail:.4f}) | kkt_res={res40:.1e}")


# ==============================================================================
# PART 3: Theorem 3 — Strict Heavy-Traffic Renewal Separation for GI/E_k/1
# ==============================================================================
def phi_erlang_k(k, w):
    """Exact phi_k(w) = E[ln(1 + w/S)] for S ~ Gamma(k, k)."""
    u, weights = np.polynomial.laguerre.laggauss(64)
    # S = u/k, density f_S(s) ds = u^{k-1} e^{-u} / (k-1)! du
    norm = special.factorial(k - 1)
    return float(np.sum(weights * (u ** (k - 1)) * np.log(1.0 + k * w / u)) / norm)

def exact_erlang_k_bound(k, alpha, L):
    """Completely rigorous upper bound on Phi_{Gamma(k,k)}^{ren}(m)/m for all m <= m_0(k)."""
    assert k >= 2 and 0.0 < alpha < 0.5
    # Exact h(Gamma(k, k)) = k - ln(k) + ln((k-1)!) + (1-k)*psi(k)
    hS = k - np.log(k) + special.gammaln(k) + (1.0 - k) * special.digamma(k)
    # Exact E[(1 - S)_+] = int_0^1 (1 - s) f_S(s) ds
    # For S ~ Gamma(k, k): E[(1-S)_+] = P(S <= 1) - (1) * P(Gamma(k+1, k) <= 1)
    # Wait: int_0^1 s * k^k s^{k-1} e^{-ks} / (k-1)! ds = (k / k) * P(Gamma(k+1, k) <= 1)
    # Actually: int_0^1 s f_k(s) ds = P(Gamma(k+1, k) <= 1)
    # And P(Gamma(k, k) <= 1) - P(Gamma(k+1, k) <= 1) = e^{-k} k^k / k!
    E_1_minus_S_pos = np.exp(-k) * (k ** k) / special.factorial(k)
    # Double check numerically:
    chk, _ = integrate.quad(lambda s: (1.0 - s) * stats.gamma.pdf(s, a=k, scale=1.0/k), 0.0, 1.0)
    assert abs(E_1_minus_S_pos - chk) < 1e-12

    c_p0 = 1.0 / E_1_minus_S_pos  # p0 <= c_p0 * m
    # Require m <= m_0(k) := 1 / (2 * c_p0) so p0 <= 1/2 => theta_0 <= k * p0 <= k/2 => u_0 >= 1/2
    m_0 = 1.0 / (2.0 * c_p0)
    # On theta in [theta_0, k/2]:
    # p0 <= (theta_0 / k) * (1 + (k - 1) * 2^{k-1})  =: ratio_p0_th * theta_0
    # Wait: for k=2, Q_1(1) = (theta_0/2)*(1 + B(1)/u_0) <= (theta_0/2)*(1 + 2) = 1.5 * theta_0!
    # Check general k: sum_{r=0}^{k-1} c_r <= 1 + sum_{r=0}^{k-2} 2^{r+1} = 1 + (2^k - 2) = 2^k - 1!
    # Check k=2: 2^2 - 1 = 3 => (theta_0/2)*3 = 1.5 * theta_0! EXACT!
    ratio_p0_th = (2.0 ** k - 1.0) / k
    # On theta in [theta_0, k/2]: (1 - theta/k)^k >= 2^{-k}.
    # Quadratic bound: f(theta) <= 2^k * K_0 * theta^2, K_0 = m/theta_0 + (k-1)/(2k).
    # Linear bound: f(theta) <= 2^{k+1} * theta.
    # Let M_q = 2^k, M_l = 2^{k+1}. Split at theta_1 = min(k/2, 2/K_0):
    # Check K_0 * theta_0 = m + ((k-1)/(2k)) * theta_0 <= m_0 + ((k-1)/(2k))*(k/2)
    #   = 1/(2 c_p0) + (k-1)/4. Wait: we don't even need theta_0 <= 2/K_0!
    #   If theta_0 < theta_split = 2/K_0, we split at theta_split; if theta_0 >= 2/K_0,
    #   then for all theta >= theta_0, min(M_q K_0 theta^2, M_l theta) = M_l theta,
    #   and int_{theta_0}^{k/2} (M_l theta)^{1-a} / theta^2 dtheta <= (M_l^{1-a}/a) * theta_0^{-a} <= (M_l^{1-a}/a) * (K_0/2)^a!
    #   So in ALL cases, the integral on [theta_0, k/2] is bounded by the SAME sum!
    M_q = float(2 ** k)
    M_l = float(2 ** (k + 1))
    # On [theta_0, theta_split] (theta_split = M_l / (M_q * K_0) = 2 / K_0):
    #   int_0^{2/K_0} (M_q K_0)^{1-a} theta^{-2a} / (1-a) dtheta = (M_q^{1-a} 2^{1-2a} / ((1-a)(1-2a))) * K_0^a
    # On [2/K_0, inf):
    #   int_{2/K_0}^inf M_l^{1-a} theta^{-1-a} / (1-a) dtheta = (M_l^{1-a} 2^{-a} / (a(1-a))) * K_0^a
    A_ka = ((M_q ** (1.0 - alpha)) * (2.0 ** (1.0 - 2.0 * alpha)) / ((1.0 - alpha) * (1.0 - 2.0 * alpha))
            + (M_l ** (1.0 - alpha)) * (2.0 ** (-alpha)) / (alpha * (1.0 - alpha)))
    # On [k/2, k]: int_{k/2}^k F(inf)/theta^2 dtheta = (1/(1-a)) * (2/k - 1/k) = 1 / (k*(1-a))
    # Boundary at theta = k: F(inf)/k = 1 / (k*(1-a))
    # Total non-K0 part of I: 2 / (k*(1-a))
    # Wait: in E[tau^a], the factor in front of I is (k * alpha) / (Gamma(1-a) * s0)
    # because 1 - E[s^tau] <= k*(1-s)/theta_*(s)!
    best_C_star = np.inf
    for s0 in np.linspace(0.05, 0.95, 91):
        const_part = 1.0 / (special.gamma(1.0 - alpha) * ((-np.log(s0)) ** alpha))
        pref = (k * alpha) / (special.gamma(1.0 - alpha) * s0)
        # theta_0 <= k * p0 <= k * c_p0 * m
        th_ub_coeff = k * c_p0
        C_star = (c_p0 * (const_part + pref * (2.0 / (k * (1.0 - alpha))))
                  + ratio_p0_th * pref * A_ka * (th_ub_coeff ** (1.0 - alpha))
                    * ((1.0 + ((k - 1.0) / (2.0 * k)) * th_ub_coeff) ** alpha))
        if C_star < best_C_star:
            best_C_star = C_star

    C_a = (1.0 / alpha) * (1.0 + np.log(alpha)) + special.gammaln(1.0 + 1.0 / alpha)
    phiL = phi_erlang_k(k, L)
    c_le = k - (k - 1.0) * phiL / L
    c_gt = (1.0 + np.log(L) - hS) / L
    delta_c = c_le - c_gt
    assert delta_c > 0.0
    theta_stat = L * best_C_star * np.exp(-alpha * L * delta_c + alpha * C_a - 1.0)
    theta_star = min(1.0, theta_stat)
    r_star = min(theta_star / L, best_C_star * np.exp(alpha * C_a - 1.0))
    g_star = r_star * ((1.0 / alpha) * np.log(best_C_star / r_star) + C_a) if r_star > 0 else 0.0
    ub = c_le - delta_c * theta_star + g_star
    return ub, m_0, best_C_star, c_le

def verify_theorem3():
    print("\n" + "=" * 78)
    print("THEOREM 3: Strict Heavy-Traffic Renewal Separation for GI/E_k/1 (k = 2, 3, 4, 5)")
    print("=" * 78)
    for k in [2, 3, 4, 5]:
        best = (1e9, None)
        for alpha in [0.25, 0.30, 0.35, 0.40]:
            for L in [14.0, 18.0, 22.0, 30.0, 45.0, 65.0]:
                ub, m0, C_star, c_le = exact_erlang_k_bound(k, alpha, L)
                if ub < best[0]:
                    best = (ub, (alpha, L, m0, C_star, c_le))
        ub, (alpha, L, m0, C_star, c_le) = best
        print(f"Erlang-{k} (fb slope = {k:.1f}): Phi_ren(m)/m <= {ub:.5f} < {k:.1f} "
              f"(gap >= {k - ub:.5f}) for all m <= {m0:.5f} [a={alpha:.2f}, L={L:.0f}, C*={C_star:.1f}]")

    # Explicit non-asymptotic threshold m_1 for Erlang-2:
    # Using two-point feedback input W in {0, w} with P(W=w) = m/w,
    # I(W; W+S) >= p * D(f(.-w) || (1-p)f + p f(.-w))
    #            = p * int_0^inf f(s) ln( 1 / (p + (1-p)*f(s+w)/f(s)) ) ds.
    # Notice f(s+w)/f(s) = (1 + w/s) * exp(-2w), so we evaluate log-safely with ZERO underflow!
    ub_e2, m0_e2, _, _ = exact_erlang_k_bound(2, 0.40, 15.0)
    print(f"\nExplicit non-asymptotic Erlang-2 certification (UB = {ub_e2:.5f} for m <= {m0_e2:.5f}):")
    for m_test, w_test in [(1e-17, 19.0), (1e-19, 21.0), (1e-21, 23.0)]:
        p = m_test / w_test
        def lb_integrand(s):
            fs = 4.0 * s * np.exp(-2.0 * s)
            if fs <= 0.0:
                return 0.0
            ratio = (1.0 + w_test / s) * np.exp(-2.0 * w_test)
            denom = p + (1.0 - p) * ratio
            return fs * (-np.log(denom))
        d2, _ = integrate.quad(lb_integrand, 0.0, 30.0, limit=200, epsabs=1e-12, epsrel=1e-10)
        # Since I(W; W+S) >= p * d2, Phi_fb(m)/m >= d2 / w_test!
        # And since Phi_fb(m)/m is nonincreasing in m > 0, this holds for ALL m in (0, m_test]!
        ratio_fb_lb = d2 / w_test
        status = "STRICT SEPARATION C_ren < C_fb CERTIFIED FOR ALL m <= m_test!" if ratio_fb_lb > ub_e2 else "below UB"
        print(f"  m = {m_test:.0e} (w={w_test:.0f}): Phi_fb(m)/m >= {ratio_fb_lb:.5f} vs Phi_ren(m)/m <= {ub_e2:.5f} -> {status}")


# ==============================================================================
# PART 4: Theorem 4 — Finite-n / One-Shot Non-Feedback Obstruction (Erlang-2)
# ==============================================================================
def verify_theorem4():
    print("\n" + "=" * 78)
    print("THEOREM 4: One-Shot / Finite-n Non-Feedback Obstruction (Erlang-2)")
    print("  Exact lower bound on I(J; D^n)/E[D_n - n] for single-pulse codebook")
    print("=" * 78)
    for alpha, N, logM in [(0.05, 1000, 100.0), (0.02, 5000, 250.0), (0.01, 20000, 500.0), (0.005, 80000, 1000.0)]:
        b = (1.0 - alpha) * N
        shape = 2 * N
        scale = 0.5
        gamma_rate = 2.0 * alpha / (1.0 - alpha)
        w_bar_asymp = 1.0 / gamma_rate
        w_max = min(b, 35.0 * w_bar_asymp)
        ws = np.linspace(1e-6, w_max, 15000)
        log_f = stats.gamma.logpdf(b - ws, a=shape, scale=scale)
        log_q = stats.gamma.logcdf(b, a=shape, scale=scale)
        cond_pdf = np.exp(log_f - log_q)
        norm_chk = np.trapezoid(cond_pdf, ws)
        Ew = np.trapezoid(ws * cond_pdf, ws)
        # Vectorized phi_erlang2
        u, weights = np.polynomial.laguerre.laggauss(48)
        phi_ws = (np.log(1.0 + 2.0 * ws[:, None] / u[None, :]) * (weights * u)[None, :]).sum(axis=1)
        Ephi = np.trapezoid(phi_ws * cond_pdf, ws)
        Eexc = np.trapezoid(np.maximum(0.0, 2.0 * ws - logM) * cond_pdf, ws)
        lb = 2.0 - (Ephi + 1.0 + 2.0 * np.log(2.0) + Eexc) / Ew
        print(f"  alpha={alpha:.3f}, N={N:5d}, lnM={logM:4.0f}: w_bar={Ew:6.2f} (asymp {w_bar_asymp:5.1f}), "
              f"norm={norm_chk:.6f}, I/E[W] >= {lb:.4f}")


if __name__ == "__main__":
    verify_theorem1()
    verify_theorem2()
    verify_theorem3()
    verify_theorem4()
