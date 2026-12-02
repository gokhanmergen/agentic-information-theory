"""Exploratory numerical tests for Erlang-2 (Gamma(2,2)) timing channel:
1. Verify the exact single-pulse non-feedback codebook achieving I(J; D^n)/E[W] -> 2.
2. Test GI/E_2/1 renewal queues with thresholded genie E_k^(L) = 1_{W_k > L} and
   compute p_L * H(tau_L) / m, marginal bound, and true MI estimates.
"""
import numpy as np
from scipy import stats, special

def phi_erlang2(w):
    """Exact phi(w) = E[ln(1 + w/S)] for S ~ Gamma(2, 2), f_S(s) = 4 s e^{-2s}."""
    w = np.asarray(w, dtype=float)
    # Using Gauss-Laguerre quadrature: S = u/2, f_S(s)ds = u e^{-u} du
    u, weights = np.polynomial.laguerre.laggauss(64)
    # E[g(S)] = int_0^inf u e^{-u} g(u/2) du = sum_i weights_i * u_i * g(u_i / 2)
    res = np.zeros_like(w)
    for idx, val in np.ndenumerate(w):
        if val > 0:
            res[idx] = np.sum(weights * u * np.log(1.0 + 2.0 * val / u))
    return res

def test_single_pulse_codebook():
    """Numerically verify the exact lower bound on I(J; D^n) / E[W] for the
    single-pulse non-feedback codebook a^(j): a_k = 0 for k < N+j, a_k = b_j for k >= N+j.
    """
    print("=== TEST 1: Single-pulse non-feedback codebook (Erlang-2, Gamma(2,2)) ===")
    # For S ~ Gamma(2,2), D_k = sum_{i=1}^k S_i ~ Gamma(2k, 2).
    # Exact q_j = P(D_{N+j-1} < b_j), E[W_{N+j}], E[phi(W_{N+j})], E[(2W - ln M)_+].
    # Choose b_j = (1 - alpha) * (N + j - 1).
    for alpha, N, logM in [(0.05, 500, 100.0), (0.02, 2500, 250.0), (0.01, 10000, 500.0)]:
        k = N  # check representative term j=1 (actually holds for EVERY k >= N!)
        b = (1.0 - alpha) * k
        # D_k ~ Gamma(shape=2k, scale=1/2)
        shape = 2 * k
        scale = 0.5
        q = stats.gamma.cdf(b, a=shape, scale=scale)
        # Conditional W = b - D_k given D_k < b:
        # Compute E[W], E[phi(W)], E[(2W - logM)_+] via exact quadrature on x in [0, b]
        # Shift x = b - w, w in [0, b]. f_{D_k}(b - w) / q is concentrated on w = O(1/gamma),
        # where gamma = 2*alpha / (1 - alpha).
        gamma_rate = 2.0 * alpha / (1.0 - alpha)
        w_bar_asymp = 1.0 / gamma_rate
        # Exact log-density of D_k at x = b - w:
        w_max = min(b, 40.0 * w_bar_asymp)
        ws = np.linspace(1e-6, w_max, 20000)
        xs = b - ws
        log_f = stats.gamma.logpdf(xs, a=shape, scale=scale)
        log_q = stats.gamma.logcdf(b, a=shape, scale=scale)
        cond_pdf = np.exp(log_f - log_q)
        norm_check = np.trapezoid(cond_pdf, ws)
        Ew_cond = np.trapezoid(ws * cond_pdf, ws)
        Ephi_cond = np.trapezoid(phi_erlang2(ws) * cond_pdf, ws)
        Eexcess_cond = np.trapezoid(np.maximum(0.0, 2.0 * ws - logM) * cond_pdf, ws)
        # Lower bound on I_j / E[W_j]:
        # >= 2 - Ephi_cond / Ew_cond - (1 + 2*ln 2) / Ew_cond - Eexcess_cond / Ew_cond
        lb_slope = 2.0 - (Ephi_cond + (1.0 + 2.0 * np.log(2.0)) + Eexcess_cond) / Ew_cond
        print(f"alpha={alpha:.3f}, N={N}, lnM={logM:.0f}: "
              f"w_bar_exact={Ew_cond:.2f} (asymp {w_bar_asymp:.2f}), "
              f"norm={norm_check:.6f}, "
              f"log10(q)={log_q/np.log(10):.1f}, "
              f"EXACT LB on I/E[W] >= {lb_slope:.4f}")

def simulate_gi_e2_1(arrival_name, sample_X, n_steps=2_000_000, L=10.0, seed=42):
    """Simulate GI/E_2/1 queue and measure:
    - m = E[W]
    - p_0 = P(W > 0), p_L = P(W > L)
    - marginal bound: 2 - E[phi(W)]/m
    - thresholded genie bound: (p_L * H(tau_L) + (2 - phi(L)/L)*m_le + ((1+ln L - hS)/L)*m_gt) / m
    """
    rng = np.random.default_rng(seed)
    S = rng.gamma(2.0, 0.5, size=n_steps)
    X = sample_X(rng, n_steps)
    # Lindley recursion: Q_{k+1} = max(0, Q_k + S_k - X_{k+1}), W_{k+1} = max(0, X_{k+1} - Q_k - S_k)
    Q = 0.0
    W = np.empty(n_steps)
    for k in range(n_steps):
        diff = X[k] - Q - S[k]
        if diff > 0.0:
            W[k] = diff
            Q = 0.0
        else:
            W[k] = 0.0
            Q = -diff
    # Discard burn-in
    burn = n_steps // 10
    W = W[burn:]
    m_hat = np.mean(W)
    p0 = np.mean(W > 0)
    pL = np.mean(W > L)
    m_le = np.mean(W * (W <= L))
    m_gt = np.mean(W * (W > L))
    # Compute E[phi(W)] only on W > 0
    W_pos = W[W > 0]
    Ephi = np.mean(phi_erlang2(W_pos)) * p0 if len(W_pos) > 0 else 0.0
    marg_slope = 2.0 - Ephi / m_hat if m_hat > 0 else 0.0
    # Compute empirical entropy of inter-arrival times tau_L of {W > L}
    idx_L = np.flatnonzero(W > L)
    if len(idx_L) >= 50:
        taus = np.diff(idx_L)
        _, counts = np.unique(taus, return_counts=True)
        probs = counts / counts.sum()
        H_tauL = -np.sum(probs * np.log(probs))
        # Also upper bound via E[tau_L^alpha] with alpha = 0.25
        alpha = 0.25
        B = np.mean(taus ** alpha)
        # Upper bound H(T) <= (1/alpha) ln(B) + (1/alpha) + ln(Gamma(1 + 1/alpha)) + (1/alpha)*ln(alpha)
        # Let's check exact: min_beta (ln(Gamma(1+1/a) * beta^(-1/a)) + beta * B)
        # at beta = 1/(a*B): (1/a)*(1 + ln(a*B)) + ln(Gamma(1+1/a))
        H_tauL_ub = (1.0 / alpha) * (1.0 + np.log(alpha * B)) + special.gammaln(1.0 + 1.0 / alpha)
    else:
        H_tauL = np.nan
        H_tauL_ub = np.nan
    hS = 1.0 + np.euler_gamma - np.log(2.0)
    phiL = float(phi_erlang2(L))
    genie_emp = (pL * H_tauL + (2.0 - phiL / L) * m_le + ((1.0 + np.log(L) - hS) / L) * m_gt) / m_hat if not np.isnan(H_tauL) else np.nan
    print(f"{arrival_name:24s} | m={m_hat:.4f} | p0/m={p0/m_hat:.3f} | pL/m={pL/m_hat:.4f} | "
          f"H(tauL)={H_tauL:5.2f} | marg={marg_slope:.3f} | genie_emp={genie_emp:.3f}")

def test_gi_e2_1():
    print("\n=== TEST 2: GI/E_2/1 queues at m=0.05, L=10 ===")
    m = 0.05
    simulate_gi_e2_1("Exp(1/(1+m))", lambda r, n: r.exponential(1.0 + m, n), n_steps=1_000_000, L=10.0)
    simulate_gi_e2_1("Det(1+m)", lambda r, n: np.full(n, 1.0 + m), n_steps=1_000_000, L=10.0)
    simulate_gi_e2_1("{0, 20(1+m)} p=0.05", lambda r, n: np.where(r.random(n) < 0.05, 20.0*(1+m), 0.0), n_steps=1_000_000, L=10.0)
    simulate_gi_e2_1("{0, 100(1+m)} p=0.01", lambda r, n: np.where(r.random(n) < 0.01, 100.0*(1+m), 0.0), n_steps=2_000_000, L=10.0)
    simulate_gi_e2_1("{1, 1+20} p=m/20", lambda r, n: np.where(r.random(n) < m/20.0, 21.0, 1.0), n_steps=1_000_000, L=10.0)

if __name__ == "__main__":
    test_single_pulse_codebook()
    test_gi_e2_1()
