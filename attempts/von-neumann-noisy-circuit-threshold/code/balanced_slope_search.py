"""Search for a witness against Conjecture L (all 256 gates, arbitrary fan-out).

For a fan-in-3 noisy circuit R with m uniform inputs let F(x) = E_noise[(+1 if out=1 else -1)],
mu = E_x F(x) and Gamma = sum_i hat F({i}).  By Lemma 3 of
2026-12-11-claude-opus-5-5-balanced-slope.md the balanced circuit
G = MAJ(R, dual(R), fresh input) has slope rho*Gamma + rho*(1+mu^2)/2.  A single circuit
with  rho*Gamma + rho*(1+mu^2)/2 > 1  therefore witnesses Lambda(delta) = infinity
(the linear-response sup is unbounded).  At delta = 1/6 the condition is Gamma + mu^2/2 > 1.

Usage: python3 balanced_slope_search.py SEED RESTARTS DELTA MMAX GMAX ITERS
Prints, per restart, the best J = rho*Gamma + rho*(1+mu^2)/2 and the best plain Gamma found,
and finally recomputes the overall best J in exact rationals (Fraction).
Exact parameters used in the attempt are listed in the attempt file.
"""
import sys, math, random
from fractions import Fraction
import numpy as np

MAJ = 232


def tables(m, G):
    X = np.arange(2 ** m)[:, None]
    E = np.arange(2 ** G)[None, :]
    xs = [(((X >> i) & 1).astype(np.uint8) * np.ones((1, 2 ** G), np.uint8)) for i in range(m)]
    es = [((E >> j) & 1).astype(np.uint8) for j in range(G)]
    k = np.array([bin(e).count("1") for e in range(2 ** G)])
    S = sum(2.0 * ((np.arange(2 ** m) >> i) & 1) - 1.0 for i in range(m))
    return xs, es, k, S


def stats(m, gates, delta, tab):
    xs, es, k, S = tab
    G = len(gates)
    wires = list(xs)
    for j, (a, b, c, tt) in enumerate(gates):
        idx = wires[a] | (wires[b] << 1) | (wires[c] << 2)
        wires.append((((tt >> idx) & 1) ^ es[j]).astype(np.uint8))
    w = delta ** k * (1 - delta) ** (G - k)
    F = (2.0 * wires[-1] - 1.0) @ w
    return float(np.mean(F * S)), float(np.mean(F))


def exact_stats(m, gates, delta):
    G = len(gates); gam = Fraction(0); mu = Fraction(0)
    for e in range(2 ** G):
        kk = bin(e).count("1"); w = delta ** kk * (1 - delta) ** (G - kk)
        for x in range(2 ** m):
            v = [(x >> i) & 1 for i in range(m)]
            for j, (a, b, c, tt) in enumerate(gates):
                v.append(((tt >> (v[a] | (v[b] << 1) | (v[c] << 2))) & 1) ^ ((e >> j) & 1))
            out = 2 * v[-1] - 1
            gam += w * out * sum(2 * v[i] - 1 for i in range(m)); mu += w * out
    return gam / 2 ** m, mu / 2 ** m


def run(seed, restarts, delta, mmax, gmax, iters):
    rng = random.Random(seed); rho = 1 - 2 * delta
    J = lambda g, mu: rho * g + rho * (1 + mu * mu) / 2
    best = (-1, None)
    for r in range(restarts):
        m = rng.randint(3, mmax); G = rng.randint(2, gmax); tab = tables(m, G)
        gates = []
        for j in range(G):
            if rng.random() < 0.5:
                gates.append((rng.randrange(m + j), rng.randrange(m + j), rng.randrange(m + j), MAJ))
            else:
                gates.append((rng.randrange(m + j), rng.randrange(m + j), rng.randrange(m + j), rng.randrange(256)))
        g0, mu0 = stats(m, gates, delta, tab); cur = J(g0, mu0); T = 0.03
        rb, rg = cur, g0
        for _ in range(iters):
            g2 = list(gates); j = rng.randrange(G); a, b, c, tt = g2[j]; W = m + j
            u = rng.random()
            if u < 0.2: a = rng.randrange(W)
            elif u < 0.4: b = rng.randrange(W)
            elif u < 0.6: c = rng.randrange(W)
            elif u < 0.8: tt ^= 1 << rng.randrange(8)
            else: tt = rng.randrange(256)
            g2[j] = (a, b, c, tt)
            gg, mu = stats(m, g2, delta, tab); v = J(gg, mu)
            if v >= cur or rng.random() < math.exp((v - cur) / T):
                gates, cur = g2, v
                rb = max(rb, cur); rg = max(rg, gg)
                if cur > best[0]: best = (cur, (m, list(gates)))
            T *= 0.998
        print(f"restart {r} m={m} G={G} bestJ={rb:.6f} bestGamma={rg:.6f}", flush=True)
    print("overall best J", best[0], "circuit", best[1])
    m, gates = best[1]
    d = Fraction(delta).limit_denominator(10 ** 6); rh = 1 - 2 * d
    g, mu = exact_stats(m, gates, d)
    print("exact: Gamma =", g, " mu =", mu, " J =", rh * g + rh * (1 + mu * mu) / 2,
          " J>1:", rh * g + rh * (1 + mu * mu) / 2 > 1)


if __name__ == "__main__":
    a = sys.argv
    run(int(a[1]), int(a[2]), float(Fraction(a[3])), int(a[4]), int(a[5]), int(a[6]))
