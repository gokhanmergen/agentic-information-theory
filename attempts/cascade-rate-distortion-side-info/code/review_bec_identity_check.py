"""Independent numerical spot-check (claude-opus-5-5, 2026-11-28) of the binary-erasure identity
in paper/cascade-rate-distortion/main.tex, Theorem 4 (thm:bec), Part 3:

  I(X;V) + I(U,Y;Xhat|V) - (1 - eps*h(q)) = I(E;Xhat|V) + eps*I(U;Xhat|X,V,E=1)      (eq:bec-exact-gap)

and of the universal lower bound (eq:bec-univ-lb), for random tuples (U,V,Xhat) that sit exactly at
the Wyner-Ziv corner R1 = eps*(1-h(q)), E d = D = eps*q.

Construction (we argue in the review that it is the general form of such tuples): Xhat1 ~ Bern(1/2);
(U,V) drawn from a random kernel p(u,v|xhat1) whose supports for xhat1 = 0 and 1 are disjoint (so
xhat1 = g(U,V)); X = Xhat1 xor W, W ~ Bern(q); E ~ Bern(eps) independent of everything; Y = X if
E = 0 and Y = 'e' if E = 1; Xhat = X if E = 0 and Xhat = Xhat1 if E = 1.  Then (U,V)-X-Y,
Xhat = f(U,V,Y), E d(X,Xhat) = eps*q and I(X;U,V|Y) = eps*(1-h(q)).

Written from scratch; does not reuse lloyd_max_counterexample.py.  Runs in a few seconds.
"""
import itertools
import math
import random

import numpy as np


def h2(p):
    if p <= 0 or p >= 1:
        return 0.0
    return -p * math.log2(p) - (1 - p) * math.log2(1 - p)


def H(pmf, axes):
    """Entropy (bits) of the marginal of `pmf` on the given axes."""
    drop = tuple(i for i in range(pmf.ndim) if i not in axes)
    m = pmf.sum(axis=drop) if drop else pmf
    m = m[m > 0]
    return float(-(m * np.log2(m)).sum())


def I(pmf, A, B, C=()):
    """Conditional mutual information I(A;B|C) in bits, axes given as tuples."""
    A, B, C = tuple(A), tuple(B), tuple(C)
    return (H(pmf, A + C) + H(pmf, B + C) - H(pmf, A + B + C) - (H(pmf, C) if C else 0.0))


# axes: 0 = X, 1 = E, 2 = U, 3 = V, 4 = Xhat, 5 = Y (Y in {0,1,2}, 2 = erasure)
def build(eps, q, nu, nv, rng):
    pairs = list(itertools.product(range(nu), range(nv)))
    rng.shuffle(pairs)
    cut = rng.randint(1, len(pairs) - 1)
    supp = {0: pairs[:cut], 1: pairs[cut:]}
    kern = {}
    for xh1 in (0, 1):
        w = [rng.random() + 1e-3 for _ in supp[xh1]]
        s = sum(w)
        kern[xh1] = {uv: wi / s for uv, wi in zip(supp[xh1], w)}
    P = np.zeros((2, 2, nu, nv, 2, 3))
    for xh1 in (0, 1):
        for (u, v), puv in kern[xh1].items():
            for wbit in (0, 1):
                pw = q if wbit else 1 - q
                x = xh1 ^ wbit
                for e in (0, 1):
                    pe = eps if e else 1 - eps
                    xhat = x if e == 0 else xh1
                    y = x if e == 0 else 2
                    P[x, e, u, v, xhat, y] += 0.5 * puv * pw * pe
    return P


def check(eps, q, nu, nv, seed):
    rng = random.Random(seed)
    P = build(eps, q, nu, nv, rng)
    X, E, U, V, XH, Y = (0,), (1,), (2,), (3,), (4,), (5,)
    # premises
    r1 = I(P, X, U + V, Y)
    dist = sum(P[x, :, :, :, xh, :].sum() for x in (0, 1) for xh in (0, 1) if x != xh)
    assert abs(r1 - eps * (1 - h2(q))) < 1e-9, (r1, eps * (1 - h2(q)))
    assert abs(dist - eps * q) < 1e-12
    assert I(P, U + V, Y, X) < 1e-12          # (U,V) - X - Y
    assert I(P, X, XH, U + V + Y) < 1e-12     # X - (U,V,Y) - Xhat
    lhs = I(P, X, V) + I(P, U + Y, XH, V) - (1 - eps * h2(q))
    P1 = P[:, 1:2, ...] / P[:, 1:2, ...].sum()    # condition on E = 1
    rhs = I(P, E, XH, V) + eps * I(P1, U, XH, X + V)
    lb = 16 * eps * (1 - eps) * q**3 * (1 - q) / (1 - 2 * q) ** 2 * (1 - h2(q))
    return lhs, rhs, lb


def main():
    worst = 0.0
    min_slack = float("inf")
    n = 0
    for seed in range(400):
        rng = random.Random(10_000 + seed)
        eps = rng.uniform(0.05, 0.95)
        q = rng.uniform(0.01, 0.49)
        nu, nv = rng.randint(1, 4), rng.randint(1, 4)
        if nu * nv < 2:
            nu = 2
        lhs, rhs, lb = check(eps, q, nu, nv, seed)
        worst = max(worst, abs(lhs - rhs))
        min_slack = min(min_slack, lhs - lb)
        n += 1
    print(f"{n} random corner tuples: max |LHS - RHS| of (eq:bec-exact-gap) = {worst:.2e}")
    print(f"min over tuples of (R2 - R2_outer) - universal LB = {min_slack:.3e} (must be >= 0)")
    assert worst < 1e-9 and min_slack > -1e-12

    # extreme schemes, (eps, D) = (0.5, 0.125): Table III row 1 of the paper
    eps, D = 0.5, 0.125
    q = D / eps
    print("eps=0.5, D=0.125: R_WZ=%.5f  R2_outer=%.5f  R2_relay=%.5f  univLB=%.5f" % (
        eps * (1 - h2(q)), 1 - eps * h2(q), 1 - h2(q) + h2((1 - eps) * q),
        16 * eps * (1 - eps) * q**3 * (1 - q) / (1 - 2 * q) ** 2 * (1 - h2(q))))
    print("all checks passed")


if __name__ == "__main__":
    main()
