"""Sanity checks for the no-free-lunch proof (zero-error-broadcast-channel).

1. Prints the Gram matrix of Lovász's C5 umbrella: 1 on the diagonal, g = 0.618 on edges,
   0 on non-edges.
2. Exhaustive search at n = 2. A broadcast code with M1 = 2 is a set F of words whose induced
   subgraph in C5^{⊠2} has maximum degree <= 1 (all edges inside the pairs). The largest such F
   has 8 vertices, so M2 = 4 <= 5 * (1+g)/2 = 4.045 (Bound A).
Runtime: a few seconds.
"""
import numpy as np, itertools, math
g = (math.sqrt(5) - 1) / 2
h = 5 ** -0.25
s = math.sqrt(1 - 1 / math.sqrt(5))
u = np.array([[s * math.cos(2 * math.pi * a / 5), s * math.sin(2 * math.pi * a / 5), h] for a in range(5)])
G = u @ u.T
print(np.round(G, 6))
adj = lambda a, b: (a - b) % 5 in (1, 4)
n = 2
V = list(itertools.product(range(5), repeat=n))
A = [[x != y and all(x[i] == y[i] or adj(x[i], y[i]) for i in range(n)) for y in V] for x in V]


def deg_ok(F):
    return all(sum(A[i][j] for j in F) <= 1 for i in F)


for k in range(10, 7, -1):
    found = None
    for F in itertools.combinations(range(25), k):
        if deg_ok(F):
            found = F
            break
    print(k, found)
    if found:
        break
print("bound M2 <=", 5 ** (n / 2) * (g + (1 - g) / 2))
