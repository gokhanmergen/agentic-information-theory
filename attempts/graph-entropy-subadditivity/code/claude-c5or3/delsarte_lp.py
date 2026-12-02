"""Delsarte LP (= Schrijver theta' for this Cayley graph) upper bound on alpha(G^{(x)k}),
G = C5^{v3}, k = 1, 2, with the orbit reduction by the sign/permutation stabiliser.

G^{(x)k} = Cay(Z_5^{3k}, E_k).  A difference d = (d_1..d_k), d_h in Z_5^3, is ALLOWED (non-edge)
iff some half d_h lies in D = {0,+-2}^3 \\ 0.  For an independent set S put f(d) = |S cap (S+d)|/|S|:
f(0)=1, f >= 0, f = 0 on edges, fhat(xi) = sum_d f(d) zeta^{<xi,d>} = |1_S^(xi)|^2/|S| >= 0, and
sum_d f(d) = |S|.  Dual certificate: c_xi >= 0 (c_0 = 1) with h(d) = sum_xi c_xi zeta^{<xi,d>} <= 0
on every allowed d != 0 gives |S| <= h(0) = sum_xi c_xi.

Orbits: each coordinate value class {0}, {+-1}, {+-2}; a half is a multiset of 3 classes (10 types);
for k=2 an unordered pair of half-types (55 orbits).  Characters averaged over an orbit are products
of cos(2*pi*a*b/5); all values lie in Q(sqrt5).

Run: python delsarte_lp.py   -> prints LP optimum for k = 1, 2 (floating point, HiGHS).
The rigorous certificate check is in certify_delsarte.py.
"""
import itertools, math
import numpy as np
from scipy.optimize import linprog

CLS = {0: 0, 1: 1, 4: 1, 2: 2, 3: 2}


def half_type(v):
    return tuple(sorted(CLS[a] for a in v))


HALF = sorted(set(half_type(v) for v in itertools.product(range(5), repeat=3)))  # 10 types


def is_D(v):  # nonzero, all coords in {0,+-2}
    return any(v) and all(a in (0, 2, 3) for a in v)


def setup(k):
    pts = list(itertools.product(range(5), repeat=3 * k))
    def otype(d):
        hs = [half_type(d[3 * h:3 * h + 3]) for h in range(k)]
        return tuple(sorted(hs))
    orbits = sorted(set(otype(d) for d in pts))
    oid = {o: i for i, o in enumerate(orbits)}
    size = np.zeros(len(orbits), dtype=int)
    rep = [None] * len(orbits)
    allowed = np.zeros(len(orbits), dtype=bool)
    for d in pts:
        i = oid[otype(d)]
        size[i] += 1
        if rep[i] is None:
            rep[i] = d
        allowed[i] = (not any(d)) or any(is_D(d[3 * h:3 * h + 3]) for h in range(k))
    # K[i, j] = (1/|O_i|) sum_{d in O_i} cos(2 pi <xi_j, d>/5), xi_j = rep of dual orbit j
    # (dual orbits coincide with primal orbits by symmetry of the pairing)
    cosv = [math.cos(2 * math.pi * t / 5) for t in range(5)]
    K = np.zeros((len(orbits), len(orbits)))
    for d in pts:
        i = oid[otype(d)]
        for j, xi in enumerate(rep):
            K[i, j] += cosv[sum(a * b for a, b in zip(d, xi)) % 5]
    K /= size[:, None]
    return orbits, size, rep, allowed, K


def solve(k):
    orbits, size, rep, allowed, K = setup(k)
    zero = orbits.index(tuple([(0, 0, 0)] * k))
    # variables F_i = sum of f over orbit i (only allowed orbits), F_zero = 1
    var = [i for i in range(len(orbits)) if allowed[i]]
    # fhat(xi_j) = sum_i F_i * K[i, j] >= 0
    A_ub = -K[var, :].T
    b_ub = np.zeros(len(orbits))
    A_eq = np.zeros((1, len(var)))
    A_eq[0, var.index(zero)] = 1
    res = linprog(-np.ones(len(var)), A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1],
                  bounds=[(0, None)] * len(var), method="highs")
    return res, orbits, size, var, K


if __name__ == "__main__":
    for k in (1, 2):
        res, orbits, size, var, K = solve(k)
        print(f"k={k}: orbits={len(orbits)}, allowed={len(var)}, Delsarte/theta' LP value = {-res.fun:.9f}")
