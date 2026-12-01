"""Cross-check kw_m (type formula) against brute-force AH evaluation
(1/m)[I(XY;UV) + 2H(Z|UV)] over all 4^m sequence pairs, U_i=X_i^X_{i+1}, V_i=Y_i^Y_{i+1}."""
import itertools, numpy as np
from collections import defaultdict
from km_bounds import kw_m, H

def brute(T, m):
    P = defaultdict(float); PZ = defaultdict(float)
    tot = defaultdict(float)
    for x in itertools.product((0, 1), repeat=m):
        for y in itertools.product((0, 1), repeat=m):
            p = np.prod([T[a][b] for a, b in zip(x, y)])
            u = tuple(x[i] ^ x[i+1] for i in range(m-1)); v = tuple(y[i] ^ y[i+1] for i in range(m-1))
            z = tuple(a ^ b for a, b in zip(x, y))
            P[(u, v)] += p; PZ[(u, v, z)] += p
    Huv = H(list(P.values()))
    Hz_uv = H(list(PZ.values())) - Huv
    # I(XY;UV) = H(UV) since UV is a function of XY
    return (Huv + 2 * Hz_uv) / m

rng = np.random.default_rng(1)
for _ in range(5):
    T = rng.dirichlet(np.ones(4)).reshape(2, 2)
    for m in (2, 3, 4):
        a, b = kw_m(T, m), brute(T, m)
        assert abs(a - b) < 1e-10, (T, m, a, b)
print("kw_m matches brute force for m=2,3,4 on 5 random sources")
