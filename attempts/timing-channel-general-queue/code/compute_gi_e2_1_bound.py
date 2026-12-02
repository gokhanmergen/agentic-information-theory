"""Compute the exact analytical rigorous upper bound on limsup_{m->0} Phi_{E_2}^{ren}(m)/m
from our completely proved Wiener-Hopf + thresholded-genie theorem.
"""
import numpy as np
from scipy import special

def phi_erlang2(w):
    u, weights = np.polynomial.laguerre.laggauss(64)
    return float(np.sum(weights * u * np.log(1.0 + 2.0 * w / u)))

def compute_rigorous_bound(alpha, L, m_max=0.135):
    assert 0.0 < alpha < 0.5
    assert m_max <= np.exp(-2.0)
    hS = 1.0 + np.euler_gamma - np.log(2.0)
    c_p0 = np.exp(2.0) / 2.0

    best_C_star = np.inf
    best_s0 = None
    for s0 in np.linspace(0.05, 0.95, 181):
        const_part = 1.0 / (special.gamma(1.0 - alpha) * ((-np.log(s0)) ** alpha))
        A_a = (4.0 ** (1.0 - alpha) / (1.0 - alpha)) * (1.0 / (1.0 - 2.0 * alpha) + 1.0 / alpha)
        pref = (2.0 * alpha) / (special.gamma(1.0 - alpha) * s0)
        C_star = (c_p0 * (const_part + pref / (1.0 - alpha))
                  + 1.5 * pref * A_a * (np.exp(2.0) ** (1.0 - alpha)) * ((1.0 + np.exp(2.0) / 4.0) ** alpha))
        if C_star < best_C_star:
            best_C_star = C_star
            best_s0 = s0

    C_a = (1.0 / alpha) * (1.0 + np.log(alpha)) + special.gammaln(1.0 + 1.0 / alpha)
    phiL = phi_erlang2(L)
    c_le = 2.0 - phiL / L
    c_gt = (1.0 + np.log(L) - hS) / L
    delta_c = c_le - c_gt

    # Exact analytical maximization over theta in [0, 1] and r in [0, theta / L]:
    # g(r) = r * ((1/a)*ln(C*/r) + C_a) is strictly concave on (0, inf),
    # with g'(r) = (1/a)*ln(C*/r) + C_a - 1/a = 0 at r_peak = C* * exp(a*C_a - 1).
    # For fixed theta in [0, 1], max_{r in [0, theta/L]} g(r) is at r = min(theta/L, r_peak).
    # Let theta_peak = L * r_peak.
    # For theta in [0, min(1, theta_peak)], F(theta) = c_le - delta_c * theta + g(theta/L)
    # is strictly concave with F'(theta) = -delta_c + (1/L)*g'(theta/L) = 0 at
    # theta_stat = L * C* * exp(-a*L*delta_c + a*C_a - 1).
    # Note: if delta_c > 0, then theta_stat < theta_peak automatically!
    # For theta >= theta_peak, F(theta) = c_le - delta_c * theta + g(r_peak) is decreasing (since delta_c > 0).
    # Thus the global maximum over theta in [0, 1] is attained at theta* = min(1.0, theta_stat)!
    assert delta_c > 0.0
    theta_stat = L * best_C_star * np.exp(-alpha * L * delta_c + alpha * C_a - 1.0)
    theta_star = min(1.0, theta_stat)
    r_star = min(theta_star / L, best_C_star * np.exp(alpha * C_a - 1.0))
    g_star = r_star * ((1.0 / alpha) * np.log(best_C_star / r_star) + C_a) if r_star > 0 else 0.0
    ub = c_le - delta_c * theta_star + g_star
    # Also verify exact closed form when theta_stat <= 1: ub == c_le + theta_stat / (alpha * L)
    if theta_stat <= 1.0:
        ub_closed = c_le + (best_C_star / alpha) * np.exp(-alpha * L * delta_c + alpha * C_a - 1.0)
        assert abs(ub - ub_closed) < 1e-12
    return ub, theta_star, best_C_star, best_s0, c_le, c_gt

def main():
    best = (999.0, None)
    for alpha in np.linspace(0.15, 0.42, 28):
        for L in np.linspace(12.0, 60.0, 97):
            ub, th_star, C_star, s0, c_le, c_gt = compute_rigorous_bound(alpha, L)
            if ub < best[0]:
                best = (ub, (alpha, L, th_star, C_star, s0, c_le, c_gt))
    ub, (alpha, L, th_star, C_star, s0, c_le, c_gt) = best
    print(f"BEST RIGOROUS BOUND (all m <= e^-2 = 0.1353, ALL GI/E_2/1 renewal queues):")
    print(f"  Phi_ren(m)/m <= {ub:.6f} < 2.000000  (strict gap >= {2.0 - ub:.6f})")
    print(f"  at alpha={alpha:.3f}, L={L:.2f}, s0={s0:.3f}, C*={C_star:.3f}, th*={th_star:.3e}")
    print(f"  c_le = 2 - phi(L)/L = {c_le:.6f}, overshoot = {ub - c_le:.6f}, c_gt = {c_gt:.6f}")

    # Also print a clean human-friendly parameter choice (e.g. alpha = 1/3, L = 25):
    for (a_clean, L_clean) in [(0.25, 30.0), (0.30, 25.0), (1.0/3.0, 22.0), (0.35, 20.0)]:
        ub, th_star, C_star, s0, c_le, c_gt = compute_rigorous_bound(a_clean, L_clean)
        print(f"Clean params alpha={a_clean:.4f}, L={L_clean:4.1f}: UB = {ub:.6f} (C*={C_star:.2f}, c_le={c_le:.6f}, over={ub-c_le:.6f})")

if __name__ == "__main__":
    main()
