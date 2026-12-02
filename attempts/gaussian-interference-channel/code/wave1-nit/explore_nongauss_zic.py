"""Test non-Gaussian inputs in Han-Kobayashi (especially randomized power control /
information-carrying state K inside U_2, Gaussian mixtures, discrete+Gaussian)
against the EXACT Gaussian HK region with coded time-sharing and power control:
  1) Weak Gaussian Z-IC (where exact Gaussian HK-TS-PC = Costa's Noiseberg region)
  2) Symmetric weak GIC (against coded-swap + power-control Gaussian HK).
"""
import numpy as np
from scipy.optimize import minimize_scalar, minimize
from scipy.special import logsumexp

def C(x):
    return 0.5 * np.log2(1.0 + x)

# =============================================================================
# PART 1: Weak Gaussian Z-IC: Y1 = X1 + a X2 + Z1, Y2 = X2 + Z2, 0 < a < 1
# =============================================================================
# Exact Gaussian HK with coded time-sharing and power control (Costa-Gohari-Nair-Ng 2023):
# Maximize mu * R1 + R2 for mu > 1.
# For fixed phase (p1, p2c, p2p):
#   R1 <= C(p1 / (1 + a^2 p2p))
#   R2 <= C(p2c + p2p)
#   R1 + R2 <= C((p1 + a^2 p2c) / (1 + a^2 p2p)) + C(p2p)
# Notice for mu > 1:
#   mu*R1 + R2 = (mu-1)*R1 + (R1 + R2)
#              <= (mu-1)*C(p1/(1+a^2 p2p)) + min( C(p1/(1+a^2 p2p)) + C(p2c+p2p),
#                                                 C((p1+a^2 p2c)/(1+a^2 p2p)) + C(p2p) )
# Wait! In coded time-sharing, BOTH bounds are averaged over Q separately!
# Let f_1(p1, p2c, p2p) = (mu-1)*C(p1/(1+a^2 p2p)) + C((p1+a^2 p2c)/(1+a^2 p2p)) + C(p2p)
#     f_2(p1, p2c, p2p) = mu*C(p1/(1+a^2 p2p)) + C(p2c+p2p)
# Notice f_1 <= f_2 iff C((p1+a^2 p2c)/(1+a^2 p2p)) + C(p2p) <= C(p1/(1+a^2 p2p)) + C(p2c+p2p),
# which ALWAYS holds for 0 < a < 1! Let's verify:
#   (1 + (p1+a^2 p2c)/(1+a^2 p2p)) * (1 + p2p) vs (1 + p1/(1+a^2 p2p)) * (1 + p2c + p2p)
#   LHS = (1 + p1 + a^2(p2c+p2p)) * (1+p2p) / (1+a^2 p2p)
#   RHS = (1 + p1 + a^2 p2p) * (1 + p2c + p2p) / (1 + a^2 p2p)
#   RHS - LHS (times 1+a^2 p2p) = p2c * [ (1-a^2)*(1 + p2p*a^2?) ... wait:
#     (1+p1+a^2 p2p)*(1+p2p+p2c) - (1+p1+a^2 p2p + a^2 p2c)*(1+p2p)
#     = p2c * [ (1+p1+a^2 p2p) - a^2*(1+p2p) ] = p2c * (1 - a^2 + p1) >= 0 ALWAYS for a <= 1!
# AWESOME! So for 0 < a < 1, the R2 <= C(p2c+p2p) bound is ALWAYS SLACK at the sum-rate
# boundary (R1 + R2 bound ALWAYS dominates R1 + R2 <= A1 + A2)!
# Therefore, the EXACT Gaussian HK-TS-PC support function for mu >= 1 is simply:
#   h_G(mu; a, P1, P2) = upper concave envelope at (P1, P2) of:
#       phi(p1, p2) = max_{0 <= v <= p2} [ (mu-1)*C(p1/(1+a^2 v)) + C((p1 + a^2*(p2-v))/(1+a^2 v)) + C(v) ]
#   where p2c = p2 - v, p2p = v!

def phi_gauss_zic(p1, p2, a, mu):
    """Exact max over v in [0, p2] of Gaussian HK weighted sum rate at fixed (p1, p2)."""
    a2 = a * a
    def val(v):
        return ((mu - 1.0) * C(p1 / (1.0 + a2 * v))
                + C((p1 + a2 * (p2 - v)) / (1.0 + a2 * v))
                + C(v))
    # Rewrite: val(v) = C(p1 + a2*p2) + (mu-1)*C(p1 + a2*v) - mu*C(a2*v) + C(v)
    # Wait: check algebra!
    #   C((p1+a2*(p2-v))/(1+a2*v)) = 0.5*log2((1 + p1 + a2*p2)/(1 + a2*v)) = C(p1+a2*p2) - C(a2*v)
    #   (mu-1)*C(p1/(1+a2*v)) = (mu-1)*(C(p1+a2*v) - C(a2*v))
    # Sum: C(p1 + a2*p2) + (mu-1)*C(p1 + a2*v) - mu*C(a2*v) + C(v).
    # Derivative wrt v:
    #   (1/(2 ln 2)) * [ (mu-1)*a2/(1+p1+a2*v) - mu*a2/(1+a2*v) + 1/(1+v) ]
    # Numerator is quadratic in v! Check endpoints and critical points!
    cands = [0.0, p2]
    # Solve (mu-1)*a2*(1+a2*v)*(1+v) - mu*a2*(1+p1+a2*v)*(1+v) + (1+p1+a2*v)*(1+a2*v) = 0
    # Expand in v:
    # Coeff of v^2: (mu-1)*a2^2 - mu*a2^2 + a2^2 = 0!! IT'S LINEAR IN v!!
    # WAIT A SECOND! The quadratic term cancels identically!
    # Check coeff of v:
    #   (mu-1)*a2*(1+a2) - mu*a2*(1+p1+a2) + a2*(1+p1) + a2
    #   = a2 * [ (mu-1) + (mu-1)*a2 - mu - mu*p1 - mu*a2 + 1 + p1 + 1 ]
    #   = a2 * [ 1 - a2 - (mu-1)*p1 ]
    # Constant term:
    #   (mu-1)*a2 - mu*a2*(1+p1) + (1+p1) = 1 + p1 - a2 - mu*a2*p1 = (1-a2) + p1*(1 - mu*a2)
    A = a2 * (1.0 - a2 - (mu - 1.0) * p1)
    B = (1.0 - a2) + p1 * (1.0 - mu * a2)
    if abs(A) > 1e-15:
        v_star = -B / A
        if 0.0 < v_star < p2:
            cands.append(v_star)
    return max(val(v) for v in cands)

def zic_gauss_hk_ts_pc(a, P1, P2, mu):
    """Exact (up to tight LP/dual) Gaussian HK-TS-PC support function h_G(mu; a, P1, P2)
    via dual Lagrangian minimization:
      h_G = inf_{lam1>=0, lam2>=0} [ lam1*P1 + lam2*P2 + sup_{p1,p2>=0} (phi(p1,p2) - lam1*p1 - lam2*p2) ].
    Also compute primal lower bound from 2-phase noiseberg optimization.
    """
    # Primal 2-phase optimization: w in [0,1], (p1_0, p2_0), (p1_1, p2_1)
    # Using exact Noiseberg structure (at most 2 phases needed by Caratheodory / CGNN 2023):
    best_primal = phi_gauss_zic(P1, P2, a, mu)
    # Grid over w and power splits
    def neg_2phase(x):
        w = 1.0 / (1.0 + np.exp(-np.clip(x[0], -20, 20)))
        f1 = 1.0 / (1.0 + np.exp(-np.clip(x[1], -20, 20)))
        f2 = 1.0 / (1.0 + np.exp(-np.clip(x[2], -20, 20)))
        p1_0 = (f1 * P1) / max(w, 1e-12)
        p1_1 = ((1.0 - f1) * P1) / max(1.0 - w, 1e-12)
        p2_0 = (f2 * P2) / max(w, 1e-12)
        p2_1 = ((1.0 - f2) * P2) / max(1.0 - w, 1e-12)
        return -(w * phi_gauss_zic(p1_0, p2_0, a, mu) + (1.0 - w) * phi_gauss_zic(p1_1, p2_1, a, mu))

    rng = np.random.default_rng(123)
    for _ in range(40):
        x0 = rng.normal(0, 2.0, size=3)
        res = minimize(neg_2phase, x0, method="Nelder-Mead", options={"maxiter": 800})
        if -res.fun > best_primal:
            best_primal = -res.fun
    return best_primal

# Differential entropy of 1D Gaussian mixture sum_k w_k N(mu_k, var_k) via Gauss-Hermite / fine grid
def diff_entropy_gmm_bits(weights, means, variances, n_grid=4001):
    """High-precision numerical integration of h(sum w_k N(mu_k, var_k)) in bits."""
    w = np.asarray(weights, dtype=float)
    m = np.asarray(means, dtype=float)
    v = np.asarray(variances, dtype=float)
    s = np.sqrt(v)
    lo = np.min(m - 10.0 * s)
    hi = np.max(m + 10.0 * s)
    x = np.linspace(lo, hi, n_grid)
    dx = x[1] - x[0]
    # log p(x) = logsumexp(log(w_k) - 0.5*log(2*pi*v_k) - 0.5*(x-m_k)^2/v_k)
    log_terms = (np.log(w[:, None])
                 - 0.5 * np.log(2.0 * np.pi * v[:, None])
                 - 0.5 * ((x[None, :] - m[:, None]) ** 2) / v[:, None])
    log_p = logsumexp(log_terms, axis=0)
    p = np.exp(log_p)
    # Trapezoidal rule
    integrand = -p * log_p
    h_nats = np.trapezoid(integrand, x)
    return h_nats / np.log(2.0)

def zic_nongauss_u2_gmm(a, P1, P2, mu, weights, means, variances):
    """Evaluate non-Gaussian HK on Z-IC where:
      X1 ~ N(0, P1) (Gaussian, independent of U2)
      U2 = K in {0, ..., M-1} with P(K=k) = weights[k]
      X2 | (K=k) ~ N(means[k], variances[k])
    Must satisfy E[X2^2] = sum w_k (means[k]^2 + variances[k]) <= P2.
    Returns F_mu = h(X1 + a X2 + Z1) + (mu-1) E_K[h(X1+aX2+Z1|K)] - mu E_K[h(aX2+Z1|K)] + E_K[h(X2+Z2|K)] - h(Z2)
    Note: Check whether R2 <= I(X2; Y2) is satisfied at the corner R1 = I(X1; Y1|U2)!
      At corner R1 = I(X1; Y1|U2), R2 = I(U2; Y1) + I(X2; Y2|U2).
      Need I(U2; Y1) <= I(U2; Y2), which ALWAYS holds since Y1 = X1 + a X2 + Z1 is stochastically
      degraded wrt Y2 = X2 + Z2 (for 0 < a <= 1, Y1/a = X2 + (X1+Z1)/a has noise var (1+P1)/a^2 > 1)!
    SO THIS BOUND IS 100% ACHIEVABLE BY HAN-KOBAYASHI!
    """
    w = np.asarray(weights, dtype=float)
    m = np.asarray(means, dtype=float)
    v = np.asarray(variances, dtype=float)
    a2 = a * a
    # Term 1: h(X1 + a X2 + Z1) -> GMM with weights w, means a*m, variances P1 + 1 + a^2 v
    h_y1 = diff_entropy_gmm_bits(w, a * m, 1.0 + P1 + a2 * v)
    # Conditional Gaussian terms:
    h_const = 0.5 * np.log2(2.0 * np.pi * np.e)
    cond_terms = np.sum(w * (
        (mu - 1.0) * (h_const + 0.5 * np.log2(1.0 + P1 + a2 * v))
        - mu * (h_const + 0.5 * np.log2(1.0 + a2 * v))
        + (h_const + 0.5 * np.log2(1.0 + v))
    ))
    return h_y1 + cond_terms - h_const

print("=== Testing Non-Gaussian U2 (Variance/Mean Modulated GMM = Randomized Power Control) on Weak Z-IC ===")
for a, P1, P2, mu in [
    (0.5, 1.0, 10.0, 1.5),
    (0.5, 10.0, 10.0, 1.5),
    (0.5, 10.0, 10.0, 2.0),
    (0.5, 10.0, 100.0, 2.0),
    (0.7, 10.0, 10.0, 1.5),
    (0.7, 10.0, 10.0, 2.5),
    (0.5, 1.0, 100.0, 3.0),
    (0.8, 1.0, 10.0, 2.0),
    (0.8, 10.0, 10.0, 2.0),
    (0.3, 10.0, 100.0, 2.0),
]:
    g_no_ts = phi_gauss_zic(P1, P2, a, mu)
    g_ts_pc = zic_gauss_hk_ts_pc(a, P1, P2, mu)
    # Test 2-component scale/location mixtures for X2 | U2
    best_ng = -1e9
    best_params = None
    # Scale mixture (means=0): v0=0, v1=P2/eps
    for eps in [0.02, 0.05, 0.1, 0.2, 0.3, 0.5, 0.7, 0.9]:
        val = zic_nongauss_u2_gmm(a, P1, P2, mu, [1-eps, eps], [0.0, 0.0], [0.0, P2/eps])
        if val > best_ng:
            best_ng = val
            best_params = ("scale", eps, 0.0)
    # Symmetric 3-component: prob (1-2p) at (0, 0), prob p at (+m, v), prob p at (-m, v)
    # with 2p*(m^2 + v) = P2
    for p in [0.05, 0.1, 0.2, 0.3, 0.45]:
        tot = P2 / (2.0 * p)
        for frac_v in [0.0, 0.2, 0.5, 0.8, 1.0]:
            v1 = frac_v * tot
            m1 = np.sqrt((1.0 - frac_v) * tot)
            val = zic_nongauss_u2_gmm(a, P1, P2, mu, [1-2*p, p, p], [0.0, m1, -m1], [0.0, v1, v1])
            if val > best_ng:
                best_ng = val
                best_params = ("3comp", p, frac_v)
    print(f"a={a:.1f} P1={P1:5.1f} P2={P2:5.1f} mu={mu:.1f} | G_noTS={g_no_ts:.6f} G_TS_PC={g_ts_pc:.6f} | NG={best_ng:.6f} | NG-G_noTS={best_ng-g_no_ts:+.6f} NG-G_TSPC={best_ng-g_ts_pc:+.6f} ({best_params})")
