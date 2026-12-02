"""Adversarial test of GI/E_2/1 heavy-traffic bounds:
Test p0 * E[tau^alpha] / m (alpha = 1/4, 1/3) and p_L * H(tau_L) / m
across extreme renewal arrival distributions X with E[X] = 1 + m.
"""
import numpy as np
from scipy import special

def test_distribution(name, sample_X, m, L=15.0, n_steps=1_500_000, seed=123):
    rng = np.random.default_rng(seed)
    S = rng.gamma(2.0, 0.5, size=n_steps)
    X = sample_X(rng, n_steps)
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
    burn = n_steps // 10
    W = W[burn:]
    m_hat = np.mean(W)
    idx0 = np.flatnonzero(W > 0)
    idxL = np.flatnonzero(W > L)
    p0 = len(idx0) / len(W)
    pL = len(idxL) / len(W)
    if len(idx0) >= 20:
        taus = np.diff(idx0)
        E_tau_14 = np.mean(taus ** 0.25)
        E_tau_13 = np.mean(taus ** (1.0/3.0))
        _, c0 = np.unique(taus, return_counts=True)
        pr0 = c0 / c0.sum()
        H_tau = -np.sum(pr0 * np.log(pr0))
    else:
        E_tau_14 = E_tau_13 = H_tau = np.nan
    if len(idxL) >= 20:
        tausL = np.diff(idxL)
        _, cL = np.unique(tausL, return_counts=True)
        prL = cL / cL.sum()
        H_tauL = -np.sum(prL * np.log(prL))
    else:
        H_tauL = np.nan
    prod14 = (p0 * E_tau_14) / m_hat if m_hat > 0 else np.nan
    prod13 = (p0 * E_tau_13) / m_hat if m_hat > 0 else np.nan
    pLH_m = (pL * H_tauL) / m_hat if (m_hat > 0 and not np.isnan(H_tauL)) else 0.0
    # Also theoretical UB using alpha=1/4:
    alpha = 0.25
    C_a = (1.0/alpha)*(1.0 + np.log(alpha)) + special.gammaln(1.0 + 1.0/alpha)
    ub_pLH_m = (pL / m_hat) * ((1.0/alpha) * np.log(max(1.0, p0 * E_tau_14 / max(pL, 1e-15))) + C_a) if (m_hat > 0 and pL > 0) else 0.0
    print(f"{name:28s} | m={m_hat:.4f} | p0/m={p0/m_hat:5.2f} | E[t^.25]={E_tau_14:6.2f} | "
          f"p0*E[t^.25]/m={prod14:5.2f} | pL*H/m={pLH_m:5.3f} | ub={ub_pLH_m:5.3f}")

def main():
    m = 0.02
    print(f"Testing GI/E_2/1 at target m={m}, L=15.0:")
    test_distribution("Exp(1/(1+m))", lambda r, n: r.exponential(1.0+m, n), m)
    test_distribution("Det(1+m)", lambda r, n: np.full(n, 1.0+m), m)
    test_distribution("{0, 20(1+m)} p=0.05", lambda r, n: np.where(r.random(n)<0.05, 20*(1+m), 0.0), m)
    test_distribution("{0, 100(1+m)} p=0.01", lambda r, n: np.where(r.random(n)<0.01, 100*(1+m), 0.0), m)
    # Extreme 3: X = 1 - eps w.p. 1-delta, X = 1 + (eps+m)/delta w.p. delta
    for eps, delta in [(0.1, 0.01), (0.1, 0.001), (0.3, 0.005), (0.05, 0.001)]:
        big = 1.0 + (eps + m)/delta
        test_distribution(f"Ext3 eps={eps},d={delta}",
                          lambda r, n, e=eps, d=delta, b=big: np.where(r.random(n)<d, b, 1.0-e), m)
    # Pareto heavy tail: beta = 1.5, scale s0 so mean = 1 + m: mean = beta/(beta-1)*s0 = 3*s0 => s0 = (1+m)/3
    test_distribution("Pareto(1.5) inf-var",
                      lambda r, n: ((1.0+m)/3.0) * (1.0 + r.pareto(1.5, n)), m)
    test_distribution("Pareto(1.2) very heavy",
                      lambda r, n: ((1.0+m)/6.0) * (1.0 + r.pareto(1.2, n)), m)
    # Trimodal: 0, 2L, K
    def trimodal(r, n):
        u = r.random(n)
        # p1 = 0.005 at 200, p2 = 0.001 at 30 => mean = 1.03? Let's make exact mean 1+m
        p_big = 0.005
        p_mid = 0.001
        mid = 30.0
        big = (1.0 + m - p_mid * mid) / p_big
        out = np.zeros(n)
        out[u < p_big] = big
        out[(u >= p_big) & (u < p_big + p_mid)] = mid
        return out
    test_distribution("Trimodal {0,30,198}", trimodal, m)

if __name__ == "__main__":
    main()
