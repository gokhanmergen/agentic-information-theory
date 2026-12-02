"""Sanity checks (seeded, not load-bearing) for Claims 3, 7:

(i)  Collision-MAC information identities for random product inputs:
       I(X1;Y|X2) = (1-b) H(X1) + b h(a) <= h(a) + (1-b) a log2 K,
       I(X1,X2;Y) = I(X1;Y|X2) + I(X2;Y|X1).
(ii) Fourier inequality on Z_n: for a,b: Z_n -> [0,1] and Delta uniform on
     {-d..d}:  X := E[a(Q) b(Q+Delta)] >= A B - eta_n sqrt(A(1-A)B(1-B)).
(iv) Worst-case-delay quantity of Claims 7-8 (c = 1 - b):
       V(a,c) := min_{|delta|<=d} min(E[a(Q)c(Q+delta)], E[(1-a(Q))(1-c(Q+delta))])
     checked against the proved bound V <= m*(E_n), and a seeded local search for
     sup V compared with the TDMA value 1/2 - d/n (heuristic support for Claim 11).
(iii) Heuristic exploration (NOT a proof) of
       kappa_n(alpha) := sup_{a,b} min(A,B) - X
     by projected-gradient local search from random and TDMA starts, compared
     with the proved upper bound (1+eta)/4 and the TDMA value (1-alpha)/2 (approx).
"""
import numpy as np

SEED = 20261202
rng = np.random.default_rng(SEED)


def H(p):
    p = p[p > 0]
    return float(-(p * np.log2(p)).sum())


def h(x):
    return H(np.array([x, 1 - x]))


def collision_mac_check(K, trials=300):
    worst_id = 0.0
    worst_ub = -1e9
    for _ in range(trials):
        p1 = rng.dirichlet(np.ones(K + 1) * rng.uniform(0.2, 3))
        p2 = rng.dirichlet(np.ones(K + 1) * rng.uniform(0.2, 3))
        # joint over outputs
        nY = 2 * K + 2
        PY = np.zeros(nY)
        PYgX2 = np.zeros((K + 1, nY))
        PYgX1 = np.zeros((K + 1, nY))
        for x1 in range(K + 1):
            for x2 in range(K + 1):
                if x1 == 0 and x2 == 0:
                    y = 0
                elif x2 == 0:
                    y = x1
                elif x1 == 0:
                    y = K + x2
                else:
                    y = 2 * K + 1
                PY[y] += p1[x1] * p2[x2]
                PYgX2[x2, y] += p1[x1]
                PYgX1[x1, y] += p2[x2]
        I12 = H(PY)                        # deterministic channel
        I1 = sum(p2[x2] * H(PYgX2[x2]) for x2 in range(K + 1))
        I2 = sum(p1[x1] * H(PYgX1[x1]) for x1 in range(K + 1))
        a, b = 1 - p1[0], 1 - p2[0]
        formula = (1 - b) * H(p1) + b * h(a)
        worst_id = max(worst_id, abs(I12 - I1 - I2), abs(I1 - formula))
        worst_ub = max(worst_ub, I1 - (h(a) + (1 - b) * a * np.log2(K)))
    print(f"(i) K={K}: max |I12-I1-I2|, |I1-formula| = {worst_id:.2e}; "
          f"max [I1 - (h(a)+(1-b)a log2K)] = {worst_ub:.3e} (should be <= 0)")


def band_X(a, b, d):
    n = len(a)
    tot = 0.0
    for delta in range(-d, d + 1):
        tot += float(np.dot(a, np.roll(b, -delta)))  # sum_q a(q) b(q+delta)
    return tot / (n * (2 * d + 1))


def eta_n(n, d):
    m = 2 * d + 1
    k = np.arange(1, n)
    return float(np.max(np.abs(np.sin(np.pi * k * m / n) / (m * np.sin(np.pi * k / n)))))


def fourier_check(n, d, trials=300):
    eta = eta_n(n, d)
    worst = 1e9
    for t in range(trials):
        if t % 3 == 0:
            a = rng.uniform(size=n); b = rng.uniform(size=n)
        elif t % 3 == 1:
            a = (rng.uniform(size=n) < 0.5).astype(float); b = 1 - a
        else:
            s = rng.integers(1, n); a = np.zeros(n); a[:s] = 1; b = 1 - np.roll(a, rng.integers(n))
        A, B = a.mean(), b.mean()
        X = band_X(a, b, d)
        slack = X - (A * B - eta * np.sqrt(A * (1 - A) * B * (1 - B)))
        worst = min(worst, slack)
    print(f"(ii) n={n} d={d} eta_n={eta:.4f}: min slack of Fourier inequality = {worst:.3e} (>= 0)")


def kappa_search(n, d, restarts=12, iters=1500, lr=0.05):
    eta = eta_n(n, d)
    best = -1
    q = np.arange(n)
    for r in range(restarts):
        if r == 0:
            a = (q < n // 2).astype(float); b = 1 - a
        else:
            a = rng.uniform(size=n); b = rng.uniform(size=n)
        for it in range(iters):
            if it % 50 == 0:
                best = max(best, min(a.mean(), b.mean()) - band_X(a, b, d))
            A, B = a.mean(), b.mean()
            # gradient of min(A,B) - X; X = (1/(n(2d+1))) sum_delta sum_q a_q b_{q+delta}
            Kb = sum(np.roll(b, -dl) for dl in range(-d, d + 1)) / (n * (2 * d + 1))
            Ka = sum(np.roll(a, dl) for dl in range(-d, d + 1)) / (n * (2 * d + 1))
            ga = -Kb + (1.0 / n if A <= B else 0.0)
            gb = -Ka + (1.0 / n if B <= A else 0.0)
            a = np.clip(a + lr * n * ga, 0, 1)
            b = np.clip(b + lr * n * gb, 0, 1)
        val = min(a.mean(), b.mean()) - band_X(a, b, d)
        best = max(best, val)
    print(f"(iii) n={n} d={d} (alpha~{d/n:.3f}): local-search kappa ~ {best:.4f}; "
          f"TDMA (1/2 - E|Delta|/n) = {0.5 - (d*(d+1))/((2*d+1)*n):.4f}; "
          f"proved UB (1+eta_n)/4 = {(1+eta)/4:.4f}; async value 0.25")


def En(n, d):
    tot = 0
    for u in range(n):
        uu = min(u, n - u)
        tot += max(1, -(-uu // (2 * d)))
    return tot / n


def mstar(E):
    return ((2 * E + 1) - np.sqrt(4 * E * E + 1)) / 2


def V_of(a, c, d):
    n = len(a)
    vals = []
    for delta in range(-d, d + 1):
        cs = np.roll(c, -delta)
        vals.append(min(float(np.dot(a, cs)), float(np.dot(1 - a, 1 - cs))) / n)
    return min(vals)


def V_check_and_search(n, d, trials=400, restarts=10, iters=600, step=0.3):
    bound = mstar(En(n, d))
    worst_gap = 1e9
    for t in range(trials):
        if t % 2 == 0:
            a = rng.uniform(size=n); c = rng.uniform(size=n)
        else:
            s = rng.integers(1, n); a = np.zeros(n); a[:s] = 1
            c = np.roll(a, rng.integers(-d, d + 1)) if rng.uniform() < 0.5 else (rng.uniform(size=n) < 0.5) * 1.0
        worst_gap = min(worst_gap, bound - V_of(a, c, d))
    best = -1
    q = np.arange(n)
    for r in range(restarts):
        if r == 0:
            a = (q < n // 2).astype(float); c = a.copy()
        else:
            a = rng.uniform(size=n); c = rng.uniform(size=n)
        cur = V_of(a, c, d)
        for _ in range(iters):  # seeded random-perturbation hill climbing
            a2 = np.clip(a + step * rng.normal(size=n) * (rng.uniform(size=n) < 0.1), 0, 1)
            c2 = np.clip(c + step * rng.normal(size=n) * (rng.uniform(size=n) < 0.1), 0, 1)
            v2 = V_of(a2, c2, d)
            if v2 >= cur:
                a, c, cur = a2, c2, v2
        best = max(best, cur)
    print(f"(iv) n={n} d={d}: min [m*(E_n) - V] over {trials} profiles = {worst_gap:.4f} (>= 0); "
          f"hill-climb sup V ~ {best:.4f}; TDMA 1/2 - d/n = {0.5 - d / n:.4f}; m*(E_n) = {bound:.4f}")


if __name__ == "__main__":
    collision_mac_check(2); collision_mac_check(3); collision_mac_check(5)
    for (n, d) in [(20, 4), (30, 6), (40, 8), (50, 10), (60, 15)]:
        fourier_check(n, d)
    for (n, d) in [(40, 4), (40, 8), (40, 10), (40, 14)]:
        kappa_search(n, d)
    for (n, d) in [(40, 4), (40, 6), (40, 8), (60, 9)]:
        V_check_and_search(n, d)
