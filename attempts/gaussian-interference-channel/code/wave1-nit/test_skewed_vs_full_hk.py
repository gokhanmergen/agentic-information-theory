"""Test finite-amplitude skewed binary (alpha=1) / 2-GMM private inputs V1, V2
inside BOTH:
  1) Single-phase symmetric HK (even at alpha=1, pure binary V1, V2 = -V1!)
  2) 2-phase coded-swap HK (comparing directly against InGaussianHKRegion!)
  3) Weighted rate mu*R1 + R2 on weak Z-IC (comparing directly against Costa's Noiseberg!)
"""
import numpy as np
from scipy.special import logsumexp
from scipy.optimize import minimize

def C(x):
    return 0.5 * np.log2(1.0 + x)

def diff_entropy_gmm_bits(weights, means, variances, n_grid=5001):
    w = np.asarray(weights, dtype=float)
    m = np.asarray(means, dtype=float)
    v = np.asarray(variances, dtype=float)
    s = np.sqrt(v)
    lo = np.min(m - 12.0 * s)
    hi = np.max(m + 12.0 * s)
    x = np.linspace(lo, hi, n_grid)
    log_terms = (np.log(w[:, None])
                 - 0.5 * np.log(2.0 * np.pi * v[:, None])
                 - 0.5 * ((x[None, :] - m[:, None]) ** 2) / v[:, None])
    log_p = logsumexp(log_terms, axis=0)
    p = np.exp(log_p)
    return float(np.trapezoid(-p * log_p, x) / np.log(2.0))

def skewed_binary(v, q):
    """Pure 2-point skewed binary (alpha=1) with exact mean 0 and variance v."""
    m1 = np.sqrt((1.0 - q) / q * v)
    m2 = -np.sqrt(q / (1.0 - q) * v)
    return np.array([q, 1.0 - q]), np.array([m1, m2])

def eval_skewed_binary_1ph(a, P, v, q):
    Pu = P - v
    a2 = a * a
    w1, m1 = skewed_binary(v, q)
    w2, m2 = w1, -m1
    h_n1 = diff_entropy_gmm_bits(w2, a * m2, np.ones(2))
    w12 = (w1[:, None] * w2[None, :]).ravel()
    m12 = (m1[:, None] + a * m2[None, :]).ravel()
    h_v1 = diff_entropy_gmm_bits(w12, m12, np.ones(4))
    h_u1 = diff_entropy_gmm_bits(w12, m12, np.full(4, 1.0 + Pu))
    h_c1 = diff_entropy_gmm_bits(w12, m12, np.full(4, 1.0 + a2 * Pu))
    h_y1 = diff_entropy_gmm_bits(w12, m12, np.full(4, 1.0 + (1.0 + a2) * Pu))
    A1 = h_u1 - h_n1
    S1 = (h_y1 - h_n1) + (h_v1 - h_n1)
    S3 = 2.0 * (h_c1 - h_n1)
    return min(2.0 * A1, S1, S3), (2*A1, S1, S3)

print("=== 1. Pure Skewed Binary (alpha=1) at P=10, a=0.80 ===")
for q in [0.02, 0.05, 0.08, 0.10, 0.15, 0.20, 0.50]:
    best = -1.0
    bv = 0.0
    for v in np.linspace(0.2, 2.0, 25):
        r, _ = eval_skewed_binary_1ph(0.80, 10.0, v, q)
        if r > best:
            best, bv = r, v
    print(f"  q={q:.2f}: best={best:.6f} at v={bv:.3f} (vs BasicG_all=2.096132, diff={best-2.096132:+.6f})")

# 2. Test skewed binary V2 (with V1=0, or both V1, V2 skewed binary) in 2-PHASE CODED SWAP!
def eval_skewed_coded_swap(a, P, p1, v1, q1, p2, v2, q2):
    """Phase 1: U1 ~ N(0, p1-v1), V1 ~ skewed_bin(v1, q1);
                U2 ~ N(0, p2-v2), V2 ~ -skewed_bin(v2, q2).
       Phase 2: swapped (user 1 <-> user 2).
       Requires (p1 + p2)/2 = P, 0 <= v1 <= p1, 0 <= v2 <= p2.
    """
    a2 = a * a
    u1, u2 = p1 - v1, p2 - v2
    if v1 > 1e-12:
        w1, m1 = skewed_binary(v1, q1)
    else:
        w1, m1 = np.array([1.0]), np.array([0.0])
    if v2 > 1e-12:
        w2, m2 = skewed_binary(v2, q2)
        m2 = -m2
    else:
        w2, m2 = np.array([1.0]), np.array([0.0])

    # Noise entropies:
    h_n1 = diff_entropy_gmm_bits(w2, a * m2, np.ones(len(w2)))
    h_n2 = diff_entropy_gmm_bits(w1, a * m1, np.ones(len(w1)))

    # V1 + a V2 and V2 + a V1:
    w12 = (w1[:, None] * w2[None, :]).ravel()
    m12_1 = (m1[:, None] + a * m2[None, :]).ravel()
    m12_2 = (a * m1[:, None] + m2[None, :]).ravel()
    K = len(w12)

    A1 = diff_entropy_gmm_bits(w12, m12_1, np.full(K, 1.0 + u1)) - h_n1
    A2 = diff_entropy_gmm_bits(w12, m12_2, np.full(K, 1.0 + u2)) - h_n2
    Y1 = diff_entropy_gmm_bits(w12, m12_1, np.full(K, 1.0 + u1 + a2 * u2)) - h_n1
    Y2 = diff_entropy_gmm_bits(w12, m12_2, np.full(K, 1.0 + u2 + a2 * u1)) - h_n2
    V1 = diff_entropy_gmm_bits(w12, m12_1, np.ones(K)) - h_n1
    V2 = diff_entropy_gmm_bits(w12, m12_2, np.ones(K)) - h_n2
    C1 = diff_entropy_gmm_bits(w12, m12_1, np.full(K, 1.0 + a2 * u2)) - h_n1
    C2 = diff_entropy_gmm_bits(w12, m12_2, np.full(K, 1.0 + a2 * u1)) - h_n2

    S1 = Y1 + V2
    S2 = V1 + Y2
    S3 = C1 + C2
    D1 = Y1 + V1 + C2
    D2 = Y2 + V2 + C1
    return min(A1 + A2, 0.5 * (S1 + S2), S3, (D1 + D2) / 3.0)

def gauss_coded_swap_best(a, P):
    a2 = a * a
    def ev(p1c, p1p, p2c, p2p):
        N1, N2 = 1.0 + a2*p2p, 1.0 + a2*p1p
        A = 0.5*(C((p1c+p1p)/N1) + C((p2c+p2p)/N2))
        S12 = 0.5*(C((p1c+p1p+a2*p2c)/N1)+C(p2p/N2)+C(p1p/N1)+C((p2c+p2p+a2*p1c)/N2))
        S3 = C((p1p+a2*p2c)/N1) + C((p2p+a2*p1c)/N2)
        D = 0.5*(C((p1c+p1p+a2*p2c)/N1)+C(p1p/N1)+C((p2p+a2*p1c)/N2)
                 +C((p2c+p2p+a2*p1c)/N2)+C(p2p/N2)+C((p1p+a2*p2c)/N1))
        return min(2*A, S12, S3, (2.0/3.0)*D)
    best = max(C(2*P), 2*C(P/(1+a2*P)))
    for eta in np.linspace(0, 1, 201):
        best = max(best, ev((1-eta)*P, eta*P, (1-eta)*P, eta*P), ev(P, 0, (1-eta)*P, eta*P))
    rng = np.random.default_rng(5)
    def neg(u):
        ex = np.exp(np.clip(np.append(u, 0.0), -25, 25))
        w = ex / np.sum(ex) * (2.0 * P)
        return -ev(w[0], w[1], w[2], w[3])
    for _ in range(30):
        res = minimize(neg, rng.normal(0, 2, 3), method="Nelder-Mead", options={"maxiter": 600})
        if -res.fun > best:
            best = -res.fun
    return best

print("\n=== 2. Testing Skewed Binary in Coded Swap vs Gaussian Coded Swap (InGaussianHKRegion) ===")
for P, a in [(10.0, 0.6), (30.0, 0.6), (30.0, 0.7), (100.0, 0.5), (100.0, 0.6), (100.0, 0.7), (1000.0, 0.4), (1000.0, 0.5)]:
    g_best = gauss_coded_swap_best(a, P)
    best_ng = -1.0
    best_cfg = None
    # Try symmetric and asymmetric (v1, v2) at full power
    for v1 in [0.0, 0.2, 0.5, 1.0, 2.0, 5.0]:
        for v2 in [0.5, 1.0, 2.0, 5.0, 10.0, 15.0]:
            if v1 > P or v2 > P: continue
            for q in [0.05, 0.1, 0.2, 0.5]:
                r = eval_skewed_coded_swap(a, P, P, v1, q, P, v2, q)
                if r > best_ng:
                    best_ng = r
                    best_cfg = (v1, v2, q)
    print(f"P={P:6.1f} a={a:.2f} | G_HK_TS={g_best:.6f} | SkewBin_Swap={best_ng:.6f} (cfg={best_cfg}) | DIFF={best_ng-g_best:+.6f}")
