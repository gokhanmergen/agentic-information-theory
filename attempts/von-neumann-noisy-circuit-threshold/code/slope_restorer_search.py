"""Weak-signal slope f_R'(0) of self-dual noisy 3-input circuits (restorer search).

A circuit has m primary inputs (wires 0..m-1) and gates m, m+1, ...; gate j reads three
earlier wires and applies a 3-input truth table tt (bit u of tt = output on input
u = w0 + 2 w1 + 4 w2), then flips its output with probability delta.  The output is the
last gate.  For i.i.d. inputs with P(x_i = 1) = (1+t)/2 the output contrast is
f_R(t) = E[(-1)^{1-out}]; its slope at t = 0 equals sum_i hat F({i}), where
F(x) = E_noise[(+1 if out=1 else -1)] and x is uniform.

Usage: python3 slope_restorer_search.py SEED RESTARTS DELTA
Prints the best slope found.  `exact_slope` recomputes a slope in exact rationals.
Only the standard library and numpy are used.
"""
import sys, math, random
from fractions import Fraction
import numpy as np

SELF_DUAL = [t for t in range(256)
             if all(((t >> u) & 1) != ((t >> (7 - u)) & 1) for u in range(8))]
MAJ = 232  # majority: outputs 1 on inputs 3,5,6,7

def F_table(m, gates, delta):
    G = len(gates)
    X = np.arange(2 ** m)[:, None]
    E = np.arange(2 ** G)[None, :]
    wires = [((X >> i) & 1).astype(np.uint8) * np.ones((1, 2 ** G), np.uint8)
             for i in range(m)]
    for j, (a, b, c, tt) in enumerate(gates):
        idx = wires[a] | (wires[b] << 1) | (wires[c] << 2)
        wires.append((((tt >> idx) & 1) ^ ((E >> j) & 1)).astype(np.uint8))
    k = np.array([bin(e).count("1") for e in range(2 ** G)])
    w = delta ** k * (1 - delta) ** (G - k)
    return (2.0 * wires[-1] - 1.0) @ w           # F(x) in [-1, 1]

def slope(m, gates, delta):
    F = F_table(m, gates, delta)
    x = np.arange(2 ** m)
    return float(sum(np.mean(F * (2.0 * ((x >> i) & 1) - 1.0)) for i in range(m)))

def exact_slope(m, gates, delta):
    """Exact f_R'(0) = sum_i E[F(x) s_i(x)] with delta a Fraction."""
    G = len(gates); tot = Fraction(0)
    for e in range(2 ** G):
        k = bin(e).count("1"); w = delta ** k * (1 - delta) ** (G - k)
        for x in range(2 ** m):
            v = [(x >> i) & 1 for i in range(m)]
            for j, (a, b, c, tt) in enumerate(gates):
                v.append(((tt >> (v[a] | (v[b] << 1) | (v[c] << 2))) & 1) ^ ((e >> j) & 1))
            out = 2 * v[-1] - 1
            tot += w * out * sum(2 * v[i] - 1 for i in range(m))
    return tot / 2 ** m

def anneal(rng, delta, restarts, iters=1500):
    best, best_c = -1.0, None
    for r in range(restarts):
        m = rng.randint(3, 7); G = rng.randint(2, 8)
        gates = [(rng.randrange(m + j), rng.randrange(m + j), rng.randrange(m + j),
                  rng.choice(SELF_DUAL)) for j in range(G)]
        cur = slope(m, gates, delta); T = 0.05
        for _ in range(iters):
            g2 = list(gates); j = rng.randrange(G); a, b, c, tt = g2[j]; W = m + j
            u = rng.random()
            if u < 0.25: a = rng.randrange(W)
            elif u < 0.5: b = rng.randrange(W)
            elif u < 0.75: c = rng.randrange(W)
            else: tt = rng.choice(SELF_DUAL)
            g2[j] = (a, b, c, tt); v = slope(m, g2, delta)
            if v >= cur or rng.random() < math.exp((v - cur) / T):
                gates, cur = g2, v
                if cur > best: best, best_c = cur, (m, list(gates))
            T *= 0.997
    return best, best_c

if __name__ == "__main__":
    seed, restarts, delta = int(sys.argv[1]), int(sys.argv[2]), float(Fraction(sys.argv[3]))
    rng = random.Random(seed)
    print("single MAJ slope (exact) at delta=1/6:",
          exact_slope(3, [(0, 1, 2, MAJ)], Fraction(1, 6)))
    best, (m, gates) = anneal(rng, delta, restarts)
    print("seed", seed, "delta", delta, "best slope found", best)
    print("circuit m =", m, "gates =", gates)
