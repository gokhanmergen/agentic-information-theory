"""Checks for the exact MI modulus at d = 3 (coupled certificate).

Attempt: attempts/conditional-entropy-sharp-continuity/2026-12-07-claude-opus-5-5-ternary-exact-mi.md

All logs natural (nats).  Seed 20261207.  The theorem itself is kernel-checked in Lean
(lean/InfoTheory/PaperProofs/TernaryMiExact.lean); this script is supporting evidence only.

psi  = per-letter Lagrangian of the square case with k = 2 (multipliers of the 2-block);
psi3 = psi + a*ln 2 (a-multiplier tuned to ONE outside letter carrying all of sum a = eps).

  1. per-letter facts used by the proof, by random search, for eps in (0, 1/7]:
       F1: psi3 <= eps;  F2: psi3 <= eps/2 if c >= eps/4;  F4: psi <= 3 eps/10 if c >= 1 - 3eps/2;
  2. the coupled three-letter problem  max sum_i psi3_i  subject to
       sum c = 1 - eps, sum a = eps, sum rho <= 1  (other constraints dualized),
     by multistart Nelder-Mead, for eps up to 1/3: value 2 eps (= the target) throughout.
     This is evidence that the coupled certificate route could reach the conjectured range
     [0, 1/3]; only the case analysis (proved for eps <= 1/7) is missing.
Usage: python3 mi_ternary_exact.py [--quick]
"""
import sys
import numpy as np
from scipy.optimize import minimize

QUICK = "--quick" in sys.argv
rng = np.random.default_rng(20261207)


def eta(x):
    x = np.asarray(x, float)
    out = np.zeros_like(x)
    m = x > 0
    out[m] = -x[m] * np.log(x[m])
    return out


def psi(c, a, b, r, e):
    kap, lam = 2 * e, 2 - 4 * e
    lc = -2 - 2 * np.log(1 - e)
    la = -1 - np.log(e / 2)
    lb = np.log(1 / (2 * e)) - 1
    t = c + b
    return (eta(c + a) + eta(t) + 2 * t * np.log(np.maximum(r, 1e-300))
            - kap * r * r - lam * r - lc * c - la * a - lb * b)


def per_letter():
    worst = {"F1": -9.0, "F2": -9.0, "F4": -9.0}
    n = 50_000 if QUICK else 400_000
    for e in np.geomspace(1e-4, 1 / 7, 12 if QUICK else 40):
        c = rng.random(n) ** rng.choice([1, 3, 6], n)
        x = rng.random(n) * rng.choice([e, 1.0], n)
        isa = rng.random(n) < 0.5
        a, b = np.where(isa, x, 0), np.where(isa, 0, x)
        r = rng.random(n)
        v3 = psi(c, a, b, r, e) + a * np.log(2)
        worst["F1"] = max(worst["F1"], (v3 / e).max())
        m = c >= e / 4
        worst["F2"] = max(worst["F2"], (v3[m] / e).max())
        c2 = e * (0.25 + 0.75 * rng.random(n))
        a2 = rng.random(n) * e
        r2 = rng.random(n) * 0.3
        worst["F2"] = max(worst["F2"], ((psi(c2, a2, 0 * a2, r2, e) + a2 * np.log(2)) / e).max())
        c4 = 1 - 1.5 * e * rng.random(n)
        x4 = rng.random(n) * 1.5 * e
        isa = rng.random(n) < 0.5
        v4 = psi(c4, np.where(isa, x4, 0), np.where(isa, 0, x4), rng.random(n), e)
        worst["F4"] = max(worst["F4"], (v4 / e).max())
    print("per-letter maxima / eps (need F1 <= 1, F2 <= 0.5, F4 <= 0.3):",
          {k: round(float(v), 6) for k, v in worst.items()})


def coupled(e, trials):
    best = -np.inf
    for _ in range(trials):
        mask = rng.integers(0, 2, 3)  # 1 = a-letter (b = 0), 0 = b-letter (a = 0)
        if mask.sum() == 0:
            continue

        def f(z):
            z = np.clip(z, -30, 30)
            c = (1 - e) * np.exp(z[0:3]) / np.exp(z[0:3]).sum()
            w = np.exp(z[3:6]) * mask
            a = e * w / w.sum()
            b = np.exp(z[6:9]) * (1 - mask)
            s = 1 / (1 + np.exp(-z[9]))
            r = s * np.exp(z[10:13]) / np.exp(z[10:13]).sum()
            return -(psi(c, a, b, r, e) + a * np.log(2)).sum()

        res = minimize(f, rng.normal(size=13) * 2, method="Nelder-Mead",
                       options={"maxiter": 20000, "xatol": 1e-10, "fatol": 1e-13})
        best = max(best, -res.fun)
    return best


if __name__ == "__main__":
    per_letter()
    for e in [0.05, 0.1, 1 / 7, 0.2, 0.25, 0.3, 0.33]:
        v = coupled(e, 40 if QUICK else 200)
        print(f"eps={e:.4f}  max sum psi3 / eps = {v / e:.10f}   (target 2)")
