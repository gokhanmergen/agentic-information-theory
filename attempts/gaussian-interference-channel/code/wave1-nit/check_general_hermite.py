"""Check Hermite stability of general asymmetric and coded-swap Gaussian HK optima!
Also inspect the 155 Hermite-unstable single-phase symmetric optima (constant-power suboptimality
of Gaussian inputs in symmetric HK — generalizing Liu 2022 from Z-IC to symmetric 2-user GIC!).
"""
import numpy as np
from scipy.optimize import minimize

def C(x):
    return 0.5 * np.log2(1.0 + x)

# 1. General asymmetric single-phase HK: (a, b, P1, P2), splits (p1c, p1p, p2c, p2p)
# Perturb V1 by eps1 (k-th Hermite) and V2 by eps2 (k-th Hermite) (keeping U1, U2 Gaussian).
# For ANY independent sum c1*V1 + c2*V2 + N(0, sig2), the variance is D = c1^2 v1 + c2^2 v2 + sig2,
# and the k-th Hermite change in h(...) is -(1/(2 ln 2)) * (c1^k v1^{k/2} eps1 + c2^k v2^{k/2} eps2)^2 / D^k.
# Wait: check! If V1 = sqrt(v1) * Z1_pert, then c1*V1 has std |c1|*sqrt(v1), and if c1 > 0,
# its k-th Hermite coeff in the sum is (c1*sqrt(v1))^k / D^{k/2} * eps1.
# So delta h(c1*V1 + c2*V2 + N(0, sig2)) * (2 ln 2) = -(c1^k v1^{k/2} eps1 + c2^k v2^{k/2} eps2)^2 / D^k!

def hermite_quad_form(a, b, p1c, p1p, p2c, p2p, k):
    """Returns 2x2 symmetric matrices Q for each of the 7 compact HK bounds
    (A1, A2, S1, S2, S3, D1, D2) such that:
      2*ln(2) * delta(Bound) = [eps1, eps2] @ Q @ [eps1, eps2]^T.
    """
    a2, b2 = a*a, b*b
    v1, v2 = p1p, p2p
    s1 = v1 ** (0.5 * k)
    s2 = v2 ** (0.5 * k)
    ak, bk = a ** k, b ** k

    def outer_M(c1, c2, D):
        # Returns -(w w^T) / D^k where w = [c1, c2]
        w = np.array([c1, c2])
        return -np.outer(w, w) / (D ** k)

    # Noise terms (subtracted in MIs, so POSITIVE matrices!):
    # -h(a V2 + Z1): c1=0, c2=a^k * s2, D = 1 + a^2 v2
    M_n1 = -outer_M(0.0, ak * s2, 1.0 + a2 * v2)
    # -h(b V1 + Z2): c1=b^k * s1, c2=0, D = 1 + b^2 v1
    M_n2 = -outer_M(bk * s1, 0.0, 1.0 + b2 * v1)

    # Positive entropy terms (NEGATIVE matrices):
    # h(U1 + V1 + a V2 + Z1):
    M_a1 = outer_M(s1, ak * s2, 1.0 + p1c + v1 + a2 * v2)
    # h(U2 + V2 + b V1 + Z2):
    M_a2 = outer_M(bk * s1, s2, 1.0 + p2c + v2 + b2 * v1)
    # h(U1 + a U2 + V1 + a V2 + Z1) = h(Y1):
    M_y1 = outer_M(s1, ak * s2, 1.0 + p1c + v1 + a2 * (p2c + v2))
    # h(b U1 + U2 + b V1 + V2 + Z2) = h(Y2):
    M_y2 = outer_M(bk * s1, s2, 1.0 + p2c + v2 + b2 * (p1c + v1))
    # h(V1 + a V2 + Z1):
    M_v1 = outer_M(s1, ak * s2, 1.0 + v1 + a2 * v2)
    # h(b V1 + V2 + Z2):
    M_v2 = outer_M(bk * s1, s2, 1.0 + v2 + b2 * v1)
    # h(a U2 + V1 + a V2 + Z1):
    M_c1 = outer_M(s1, ak * s2, 1.0 + v1 + a2 * (p2c + v2))
    # h(b U1 + b V1 + V2 + Z2):
    M_c2 = outer_M(bk * s1, s2, 1.0 + v2 + b2 * (p1c + v1))

    Q_A1 = M_a1 + M_n1
    Q_A2 = M_a2 + M_n2
    Q_S1 = (M_y1 + M_n1) + (M_v2 + M_n2)
    Q_S2 = (M_v1 + M_n1) + (M_y2 + M_n2)
    Q_S3 = (M_c1 + M_n1) + (M_c2 + M_n2)
    Q_D1 = (M_y1 + M_n1) + (M_v1 + M_n1) + (M_c2 + M_n2)
    Q_D2 = (M_y2 + M_n2) + (M_v2 + M_n2) + (M_c1 + M_n1)
    return {"A1": Q_A1, "A2": Q_A2, "S1": Q_S1, "S2": Q_S2, "S3": Q_S3, "D1": Q_D1, "D2": Q_D2}

# Check if there exists ANY symmetric coded-swap optimal point (in a 2-phase coded swap)
# where perturbations in Phase 1 (eps1, eps2) and Phase 2 (eps2, eps1) strictly increase
# ALL active averaged bounds!
def eval_coded_swap_all(a, p1c, p1p, p2c, p2p):
    a2 = a * a
    N1 = 1.0 + a2 * p2p
    N2 = 1.0 + a2 * p1p
    A = 0.5 * (C((p1c+p1p)/N1) + C((p2c+p2p)/N2))
    S12 = 0.5 * (C((p1c+p1p+a2*p2c)/N1) + C(p2p/N2) + C(p1p/N1) + C((p2c+p2p+a2*p1c)/N2))
    S3 = C((p1p+a2*p2c)/N1) + C((p2p+a2*p1c)/N2)
    D = 0.5 * (C((p1c+p1p+a2*p2c)/N1) + C(p1p/N1) + C((p2p+a2*p1c)/N2)
               + C((p2c+p2p+a2*p1c)/N2) + C(p2p/N2) + C((p1p+a2*p2c)/N1))
    return {"2A": 2*A, "S12": S12, "S3": S3, "2D/3": (2.0/3.0)*D}

print("=== Checking Hermite stability of optimal 2-phase coded-swap Gaussian HK ===")
hits = 0
for P in [10.0, 30.0, 100.0, 300.0, 1000.0, 10000.0]:
    for a in [0.2, 0.25, 0.3, 0.35, 0.4, 0.45, 0.5, 0.6, 0.7, 0.8]:
        # Find best 2-phase coded swap
        best_r = -1.0
        best_w = None
        def neg(u):
            ex = np.exp(np.clip(np.append(u, 0.0), -25, 25))
            w = ex / np.sum(ex) * (2.0 * P)
            d = eval_coded_swap_all(a, w[0], w[1], w[2], w[3])
            return -min(d.values())
        rng = np.random.default_rng(11)
        # Seed with symmetric, TDM, and one-user-all-common
        seeds = []
        for eta in [0.01, 0.1, 0.3, 0.7, 0.99]:
            # symmetric
            w = np.array([(1-eta)*P, eta*P, (1-eta)*P, eta*P]) + 1e-6
            seeds.append(np.log(w[:3] / w[3]))
            # swap p1p=0
            w = np.array([P, 1e-4, (1-eta)*P, eta*P]) + 1e-6
            seeds.append(np.log(w[:3] / w[3]))
        for _ in range(15):
            seeds.append(rng.normal(0, 2.5, 3))
        for s0 in seeds:
            res = minimize(neg, s0, method="Nelder-Mead", options={"maxiter": 1000, "xatol": 1e-10, "fatol": 1e-12})
            if -res.fun > best_r:
                best_r = -res.fun
                ex = np.exp(np.clip(np.append(res.x, 0.0), -25, 25))
                best_w = ex / np.sum(ex) * (2.0 * P)
        p1c, p1p, p2c, p2p = best_w
        d = eval_coded_swap_all(a, p1c, p1p, p2c, p2p)
        rmin = min(d.values())
        active = [k for k, v in d.items() if v <= rmin + 1e-5]
        # Check Hermite stability across k=3,4,5,6,8,12
        best_min_d = -1e9
        best_info = None
        for k in [3, 4, 5, 6, 8, 12]:
            Qs = hermite_quad_form(a, a, p1c, p1p, p2c, p2p, k)
            # Averaged swapped matrices:
            Q_2A = Qs["A1"] + Qs["A2"]
            Q_S12 = 0.5 * (Qs["S1"] + Qs["S2"])
            Q_S3 = Qs["S3"]
            Q_2D3 = (1.0 / 3.0) * (Qs["D1"] + Qs["D2"])
            Qmap = {"2A": Q_2A, "S12": Q_S12, "S3": Q_S3, "2D/3": Q_2D3}
            # Search unit vector [cos t, sin t]
            ts = np.linspace(0, np.pi, 181)
            for t in ts:
                vec = np.array([np.cos(t), np.sin(t)])
                m_act = min(float(vec @ Qmap[name] @ vec) for name in active)
                if m_act > best_min_d:
                    best_min_d = m_act
                    best_info = (k, t, active, {name: float(vec @ Qmap[name] @ vec) for name in active})
        if best_min_d > 1e-12:
            hits += 1
            print(f"HIT! P={P:7.1f} a={a:.2f} | r={best_r:.6f} | w=({p1c:.2f},{p1p:.2f},{p2c:.2f},{p2p:.2f}) | active={active} | gain={best_min_d:.3e} info={best_info}")

print(f"Total Hermite-unstable coded-swap optima found: {hits}")
