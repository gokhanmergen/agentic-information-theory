"""Non-uniform regular 2-designs for k = 4 (allowed by the Lean predicate IsSubsetSelection).

Every regular weighting of the 2-subsets of [4] is a combination alpha_1 M_1 + alpha_2 M_2 +
alpha_3 M_3 of the three perfect matchings.  Every vertex meets one edge of each matching, so all
four vertex problems are equivalent and the asymptotic constant is V(Sigma_vertex(alpha)).
We compare V for several alpha with the uniform design alpha = (1/3,1/3,1/3), computed with the
same solver (vgeneral.solve_general, no symmetry imposed) so that discretisation errors cancel.

usage: python3 designs_k4.py E G
"""
import sys
import numpy as np
from channels import design_weights, vertex_cov, check_normalised
from vgeneral import solve_general

E = float(sys.argv[1]); G = int(sys.argv[2])
k = 4
M = [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]]
alphas = [(1/3, 1/3, 1/3), (0.38, 0.31, 0.31), (0.28, 0.36, 0.36), (0.40, 0.35, 0.25),
          (0.5, 0.25, 0.25), (0.2, 0.4, 0.4)]
base = None
for al in alphas:
    subs, mult = [], []
    for a, m in zip(al, M):
        for S in m:
            subs.append(S); mult.append(a)
    mus = design_weights(k, E, 2, subs, mult)
    assert check_normalised(k, E, mus) < 1e-12
    S = vertex_cov(k, E, mus, 0)
    B, Rmax, _ = solve_general(S, G=G)
    if base is None:
        base = B
    print('E=%.3f alpha=%s  V_lower=B=%.7f  Rmax=%.7f  B/B_uniform=%.6f' % (
        E, np.round(al, 3), B, Rmax, B / base), flush=True)
