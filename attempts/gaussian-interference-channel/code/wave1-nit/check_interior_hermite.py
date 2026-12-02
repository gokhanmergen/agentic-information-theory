"""Inspect:
  1) Which of the 155 Hermite-unstable single-phase symmetric optima are STRICTLY INTERIOR (0 < v* < P)?
  2) Does ANY interior single-phase symmetric optimum beat TDM while being Hermite-unstable (up to P=1e6)?
  3) Test Hermite stability of asymmetric / weighted InGaussianHKRegion (e.g. Z-IC Noiseberg and asymmetric 2-sided GIC)!
"""
import numpy as np
from scipy.optimize import minimize_scalar, minimize

def C(x):
    return 0.5 * np.log2(1.0 + x)

def exact_gauss_hk_1ph(a, P):
    a2 = a * a
    def val(v):
        Pu = P - v
        N = 1.0 + a2 * v
        A1 = C(P / N)
        S1 = C((P + a2 * Pu) / N) + C(v / N)
        S3 = 2.0 * C((v + a2 * Pu) / N)
        return min(2.0 * A1, S1, S3)
    vs = np.unique(np.concatenate([[0.0], np.geomspace(1e-6, P, 1500), np.linspace(0, P, 1500)]))
    vals = [val(v) for v in vs]
    i0 = int(np.argmax(vals))
    lo = vs[max(0, i0 - 2)]
    hi = vs[min(len(vs) - 1, i0 + 2)]
    res = minimize_scalar(lambda v: -val(v), bounds=(lo, hi), method="bounded", options={"xatol": 1e-12})
    return -res.fun, res.x

def hermite_gains_sym(a, P, v, k, s):
    a2 = a * a
    term_noise = (a2 * v / (1.0 + a2 * v)) ** k
    c2 = (1.0 + s * (a ** k)) ** 2
    dA1 = term_noise - c2 * (v / (1.0 + P + a2 * v)) ** k
    dS1 = 2.0 * term_noise - c2 * (v / (1.0 + v + a2 * v)) ** k - c2 * (v / (1.0 + P + a2 * P)) ** k
    dS3 = 2.0 * term_noise - 2.0 * c2 * (v / (1.0 + v + a2 * P)) ** k
    return 2.0 * dA1, dS1, dS3

def hk_1ph_terms(a, P, v):
    a2 = a * a
    Pu = P - v
    N = 1.0 + a2 * v
    A1 = C(P / N)
    S1 = C((P + a2 * Pu) / N) + C(v / N)
    S3 = 2.0 * C((v + a2 * Pu) / N)
    return 2.0 * A1, S1, S3

print("=== 1. Strictly interior (0 < v* < 0.999*P) Hermite-unstable single-phase optima ===")
interior_hits = []
all_beat_tdm = []
for P in [1.0, 2.0, 5.0, 10.0, 20.0, 50.0, 100.0, 300.0, 1000.0, 10000.0, 100000.0, 1e6]:
    for a in np.linspace(0.05, 0.98, 50):
        r1, v_opt = exact_gauss_hk_1ph(a, P)
        if v_opt < 1e-8:
            continue
        t2A, tS1, tS3 = hk_1ph_terms(a, P, v_opt)
        r_min = min(t2A, tS1, tS3)
        active = []
        if t2A <= r_min + 1e-5: active.append("2A1")
        if tS1 <= r_min + 1e-5: active.append("S1")
        if tS3 <= r_min + 1e-5: active.append("S3")
        best_min = -1e9
        best_ks = None
        for k in [3, 4, 5, 6, 8, 12, 20]:
            for s in ([1, -1] if k % 2 == 1 else [1]):
                d2A, dS1, dS3 = hermite_gains_sym(a, P, v_opt, k, s)
                dm = {"2A1": d2A, "S1": dS1, "S3": dS3}
                m_act = min(dm[nm] for nm in active)
                if m_act > best_min:
                    best_min = m_act
                    best_ks = (k, s, d2A, dS1, dS3)
        if best_min > 1e-12:
            tdm = C(2.0 * P)
            if v_opt < 0.999 * P:
                interior_hits.append((P, a, r1, tdm, v_opt, active, best_min, best_ks))
            if r1 >= tdm - 1e-6:
                all_beat_tdm.append((P, a, r1, tdm, v_opt, active, best_min, best_ks))

print(f"Strictly interior Hermite-unstable optima: {len(interior_hits)}")
for item in interior_hits[:20]:
    P, a, r1, tdm, v_opt, active, gain, (k, s, d2A, dS1, dS3) = item
    print(f"  P={P:8.1f} a={a:.3f} | r1={r1:.5f} TDM={tdm:.5f} | v*={v_opt:.4f} (P={P}) thr={(1-a**2)/a**4:.4f} | act={active} | k={k},s={s:+d} gain={gain:.3e}")

print(f"\nANY Hermite-unstable single-phase optimum beating TDM (up to P=1e6): {len(all_beat_tdm)}")
for item in all_beat_tdm[:20]:
    P, a, r1, tdm, v_opt, active, gain, (k, s, d2A, dS1, dS3) = item
    print(f"  BEAT TDM! P={P:8.1f} a={a:.3f} | r1={r1:.5f} > TDM={tdm:.5f} | v*={v_opt:.4f} thr={(1-a**2)/a**4:.4f} | act={active} | k={k},s={s:+d} gain={gain:.3e}")
