"""Floating-point spot checks for the Li-Medard conjecture and for L. Yu, arXiv:2611.00868v1.

Evidence only, not proof: double precision, finite grids. Runs in a few seconds (numpy only).

  python3 attempts/li-medard-conjecture/code/check_yu_2611_00868.py

(A) Frozen Statement at small n. For n <= 5, every *monotone* balanced f : {0,1}^n -> {0,1},
    q on a 51-point grid of (1, 2], crossover a on a 200-point grid of (0, 1/2): the maximum of
    2^{-n} sum_y (T f(y))^q - (a^q + (1-a)^q)/2. Coordinate sorting (t -> t^q is convex for
    q > 1; Yu eq. (11)) makes the maximum over all balanced f attained at a monotone one, so
    monotone f suffice at these n.
(B) External input (Yu's Prop. 2 = balanced case of Prop. 3.5 of the OpenAI manuscript
    "Hellinger contraction with arbitrary Boolean output bias"): E G_{lambda_j}(T f) >= s with
    s = sqrt(1 - rho^2), for all monotone balanced f, n <= 5, s on a grid of each band of Yu's
    Table 1. Dictators attain equality, so the minimum is 0 up to rounding.
(C) Yu's scalar lemmas: rho_L > rho_H (eq. (7)); Lemma 1 (eq. (24)); Lemma 3 majorants
    (eq. (34)) and Lemma 4 (Delta > 1/6000, eq. (37)) for the three rows of Table 2; Lemma 5
    (0 < theta < 1) and Proposition 5 (the two-contact minorant (40) is >= 0) for Table 1.
"""
import math

import numpy as np


# ---------------------------------------------------------------- (A), (B): small n
def monotone_functions(n):
    """All monotone Boolean functions on n variables, as 0/1 arrays indexed by x."""
    if n == 0:
        return [np.array([0]), np.array([1])]
    prev = monotone_functions(n - 1)
    return [np.concatenate([f0, f1]) for f0 in prev for f1 in prev if np.all(f0 <= f1)]


def kernel(n, a):
    """K[y, x] = prod_i (1 - a if x_i = y_i else a): the matrix of `noiseOp` in the Lean file."""
    N = 1 << n
    d = np.array([[bin(x ^ y).count("1") for x in range(N)] for y in range(N)])
    return (1 - a) ** (n - d) * a ** d


def balanced_monotone(n):
    return np.array([f for f in monotone_functions(n) if 2 * f.sum() == (1 << n)], dtype=float)


def check_main():
    qs = np.concatenate([np.linspace(1.01, 1.99, 50), [2.0]])
    alphas = np.linspace(0.001, 0.499, 200)
    worst, arg = -np.inf, None
    for n in range(1, 6):
        F = balanced_monotone(n)
        for a in alphas:
            T = np.clip(F @ kernel(n, a).T, 0.0, 1.0)
            for q in qs:
                gap = (T ** q).mean(axis=1) - (a ** q + (1 - a) ** q) / 2
                if gap.max() > worst:
                    worst, arg = gap.max(), (n, float(a), float(q))
        print(f"[A] n={n}: {len(F)} monotone balanced functions")
    print(f"[A] max (moment - dictator moment) over grid = {worst:.2e} at (n, a, q) = {arg}")


TABLE1 = {  # Yu, Table 1 (= OpenAI manuscript Table 1, rows 0-1 / 2 / 3-6): (s band, (L, U, V))
    1: ((0.0, 4 / 25), (47 / 50, -11 / 25, 3 / 10)),
    2: ((4 / 25, 3 / 10), (443 / 500, -199 / 500, 1 / 4)),
    3: ((3 / 10, 21 / 25), (421 / 500, -67 / 200, 9 / 50)),
}


def hel(t):
    return 2 * np.sqrt(np.clip(t * (1 - t), 0, None))


def G(t, lam):
    L, U, V = lam
    h = hel(t)
    return h * (1 + (2 * t - 1) / (1 + h * (L + U * h + V * h * h)))


def check_prop2():
    worst, arg = np.inf, None
    for n in range(1, 6):
        F = balanced_monotone(n)
        for j, ((slo, shi), lam) in TABLE1.items():
            for s in np.linspace(max(slo, 1e-3), shi, 60):
                a = (1 - math.sqrt(1 - s * s)) / 2
                T = np.clip(F @ kernel(n, a).T, 0.0, 1.0)
                v = (G(T, lam).mean(axis=1) - s).min()
                if v < worst:
                    worst, arg = v, (n, j, float(s))
    print(f"[B] min (E G_lambda(T f) - s) over grid = {worst:.2e} at (n, band, s) = {arg}")


# ---------------------------------------------------------------- (C): scalar lemmas
AL = 7 / 8


def check_constants_and_lemma1():
    rho_L, rho_H = 543 / 1000, math.sqrt(184) / 25
    print(f"[C] rho_L - rho_H = {rho_L - rho_H:.3e} (> 0 needed); s(rho_H) = {math.sqrt(1 - rho_H**2):.12f}")
    d, m, ell = 27 / 100, 23 / 50, 355 / 512

    def J(z):
        b = 1 - z * z / 8
        return (2 * d * np.exp(-ell * z * z / 8) + m * (1 + z) ** b) ** (AL / b) - (1 + z) ** AL

    def Fv(v):
        return (J(np.sqrt(v)) + J(-np.sqrt(v))) / 2

    v = np.linspace(0, rho_L ** 2, 200001)
    y = Fv(v)
    h = v[1] - v[0]
    f2 = (y[2:] - 2 * y[1:-1] + y[:-2]) / h ** 2
    const = 2 ** (-AL) * Fv(rho_L ** 2) / rho_L ** 2
    print(f"[C] Lemma 1: ell > log 2: {ell > math.log(2)}; max F'' on grid = {f2.max():.3e} (< 0 needed); "
          f"2^(-7/8) F(rho_L^2)/rho_L^2 = {const:.4e} (> 1/25000 = 4e-05 needed)")


def check_lemmas34():
    w = 3 / 4

    def Phi(u):
        return (1 + AL * u - (1 + u) ** AL) / (AL * (1 - AL))

    def Psi(r):
        return (Phi(r) + Phi(-r)) / 2

    def B(r):
        return 2 ** (3 * r * r / (4 - 6 * r * r)) - 1

    rows = [  # Table 2: rho interval, a, b, nu, eta, C_-1, C_+1
        ((0.10, 0.26), 0.73983025, 0.05001253, 0.04278380, 0.09539333, 0.00194881, 0.00260481),
        ((0.26, 0.45), 0.83543237, 0.16917506, 0.00823695, 0.08958772, 0.01322350, 0.02614918),
        ((0.45, 0.543), 0.86065349, 0.25388734, -0.08986605, 0.07559427, 0.01118237, 0.08157943),
    ]
    u = np.linspace(-1 + 1e-9, 1, 400001)
    for (lo, hi), a, b, nu, eta, cm, cp in rows:
        r = np.linspace(lo, hi, 20001)
        delta = Psi(r) - w * (a * r * r - b * r) - eta * B(r) - (cm + cp) / 2
        side = bool(np.all((a * r * r <= b) & (b <= a * r)))
        res = min((a * u * u + (nu - b * e) * u + eta * ((1 + u) ** -0.5 - 1) + c - Phi(u)).min()
                  for e, c in ((-1, cm), (1, cp)))
        print(f"[C] Table 2 row [{lo}, {hi}]: Lemma 3 min residual = {res:.2e} (>= 0 needed), "
              f"side condition {side}; Lemma 4 min Delta = {delta.min():.4e} (> 1/6000 = 1.6667e-04 needed)")


def check_lemma5_prop5():
    def H(t):
        return ((1 - t) ** AL - (1 - t)) / (1 - AL)

    def dH(t):
        return (1 - AL * (1 - t) ** (AL - 1)) / (1 - AL)

    def dA(t):
        return (1 - 2 * t) / np.sqrt(t * (1 - t))

    thetas, resid = [], []
    t = np.linspace(1e-12, 1 - 1e-12, 200001)
    for (slo, shi), (L, U, V) in TABLE1.values():
        def M(x):
            h = hel(x)
            return h / (1 + h * (L + U * h + V * h * h))

        def K(x):
            return (2 * x - 1) * M(x)

        for s in np.linspace(max(slo, 2e-3), shi, 200):
            rho = math.sqrt(1 - s * s)
            p, pb = (1 - rho) / 2, (1 + rho) / 2
            eps = p * 1e-4
            dM = (M(p + eps) - M(p - eps)) / (2 * eps)
            dK = (K(p + eps) - K(p - eps)) / (2 * eps)
            Hbar = (dH(p) + dH(pb)) / 2
            c = (dH(p) - dH(pb)) / (2 * dA(p))                      # (41)
            dd = (H(pb) - H(p) - rho * Hbar) / (rho ** 2 * dM)      # (42)
            ell = Hbar - dd * dK                                    # (43)
            e = (H(p) + H(pb)) / 2 - c * hel(p) - ell / 2           # (44)
            thetas.append(dd / c)
            resid.append((H(t) - (c * hel(t) + dd * K(t) + ell * t + e)).min())
    print(f"[C] Lemma 5: theta in [{min(thetas):.4f}, {max(thetas):.4f}] (inside (0, 1) needed); "
          f"Prop 5: min minorant residual = {min(resid):.2e} (>= 0 up to rounding needed)")


if __name__ == "__main__":
    check_constants_and_lemma1()
    check_lemmas34()
    check_lemma5_prop5()
    check_prop2()
    check_main()
