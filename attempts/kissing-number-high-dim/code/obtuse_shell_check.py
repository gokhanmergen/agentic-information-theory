"""Sanity checks for 2026-12-08-claude-opus-5-5-obtuse-shell-quadratic.md.

For the normalized root systems D_d (d = 4..12) and E_8 we check:
  * they are [-1,0] u {1/2}-codes (all off-diagonal inner products <= 0 or == 1/2);
  * shell sizes Delta = |{y : <x,y> = 1/2}|;
  * the shell inequality m <= d (2 + (3/4) Delta)        (Lean: card_le_of_kissing_shell);
  * the projected shell of one point is a [-1,-1/3] u {1/3}-code in x^perp
    (Lean: shell_proj_neg / shell_proj_pos), of size 4(d-2) for D_d.
Exact rational arithmetic on the unnormalized vectors (norm^2 = 2), no floating point.
"""
from fractions import Fraction as F
from itertools import combinations, product


def D(d):
    V = []
    for i, j in combinations(range(d), 2):
        for a, b in product((1, -1), repeat=2):
            v = [0] * d; v[i] = a; v[j] = b; V.append(tuple(v))
    return V


def E8():
    V = list(D(8))
    for signs in product((1, -1), repeat=8):
        if signs.count(-1) % 2 == 0:
            V.append(tuple(F(s, 2) for s in signs))
    return V


def ip(x, y):
    return sum(F(a) * F(b) for a, b in zip(x, y))


def check(name, V, d):
    m = len(V)
    # all vectors have norm^2 = 2; normalized inner product = ip/2
    assert all(ip(v, v) == 2 for v in V)
    shell = {}
    for i in range(m):
        shell[i] = []
    for i in range(m):
        for j in range(i + 1, m):
            u = ip(V[i], V[j]) / 2
            assert u <= 0 or u == F(1, 2), (name, u)
            if u == F(1, 2):
                shell[i].append(j); shell[j].append(i)
    Delta = max(len(s) for s in shell.values())
    bound = d * (2 + F(3, 4) * Delta)
    assert m <= bound
    # projected shell of point 0: inner products (u - 1/4)/(3/4)
    S = shell[0]
    vals = set()
    for a, b in combinations(S, 2):
        u = ip(V[a], V[b]) / 2
        vals.add((u - F(1, 4)) / F(3, 4))
    assert all(v <= F(-1, 3) or v == F(1, 3) for v in vals)
    print(f"{name}: d={d} m={m} Delta={Delta} bound d(2+3Delta/4)={bound} "
          f"projected-shell values={sorted(vals)}")


for d in range(4, 13):
    check(f"D_{d}", D(d), d)
    assert len(D(d)) == 2 * d * (d - 1)
check("E_8", E8(), 8)
print("all checks passed")
