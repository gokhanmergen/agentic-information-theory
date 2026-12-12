#!/usr/bin/env python3
"""Checks for 2026-12-11-claude-opus-5-5-pentagon-rigidity.md.

Noisy pentagon W_eps(C5): x -> x w.p. 1-eps, x -> x+-1 w.p. eps/2 each.
An output y is compatible with a codeword a iff a in N[y] (closed neighbourhood in
the strong power C5^n), so N_A(y) = |A cap N[y]|.

The script verifies, for every maximum independent set A of C5^2 (all 10), every
Z5-linear maximum independent set of C5^4 (all of them), and a random sample of
"twisted products" in C5^4 (non-linear in general):

  (R1) Fourier vanishing: sum_{a in A} w^{k.a} = 0 for every nonzero k in {-1,0,1}^n;
  (R2) rigidity identity: sum_{a in A cap N[y]} phi^{-d(a,y)} = 1 for every y in Z5^n,
       where d(a,y) = #{i : a_i != y_i};
  (R3) N_A(y) >= 2 for every y not in A;
  (R4) the exact Forney polynomial F_n(A, eps) = log|A| - E log N_A(Y) (BLS formula,
       uniform input on A) and its first two Taylor coefficients per letter.
It also checks the umbrella Gram data of C5 (adjacent inner product 1/phi, the
eigenvalues of the Gram matrix) used in the proof.

Exact parameters: n in {2, 4}; twisted-product sample size TWIST = 3000, seed 20261211.
Runtime: about 1 minute. Prints ALL OK at the end.
"""
import itertools
import math
import random

import numpy as np

PHI = (1 + 5 ** 0.5) / 2
OMEGA = np.exp(2j * np.pi / 5)
TOL = 1e-9
TWIST = 3000
SEED = 20261211


def adj_or_eq(a, b):
    return all((x - y) % 5 in (0, 1, 4) for x, y in zip(a, b))


def is_independent(A):
    A = list(A)
    for i in range(len(A)):
        for j in range(i + 1, len(A)):
            if adj_or_eq(A[i], A[j]):
                return False
    return True


def dist(a, y):
    return sum(1 for x, z in zip(a, y) if x != z)


def check_umbrella():
    # Gram matrix of the Lovasz umbrella of C5: 1 on diagonal, mu on cyclic neighbours, 0 else.
    mu = 1 / PHI
    M = np.array([[1 if i == j else (mu if (i - j) % 5 in (1, 4) else 0) for j in range(5)]
                  for i in range(5)])
    ev = np.sort(np.linalg.eigvalsh(M))
    expected = np.sort([5 ** 0.5, (5 - 5 ** 0.5) / 2, (5 - 5 ** 0.5) / 2, 0, 0])
    assert np.allclose(ev, expected), ev
    # handle: <h,u_x>^2 = 5^{-1/2} is consistent iff M - J/sqrt5 is PSD with M 1 = sqrt5 1.
    assert np.allclose(M @ np.ones(5), 5 ** 0.5 * np.ones(5))
    assert np.linalg.eigvalsh(M - np.ones((5, 5)) / 5 ** 0.5).min() > -TOL
    # explicit unit vectors in R^3 realising M (so the representation exists)
    w, V = np.linalg.eigh(M)
    U = (V[:, w > TOL] * np.sqrt(w[w > TOL]))
    assert U.shape[1] == 3 and np.allclose(U @ U.T, M)
    h = U.sum(axis=0)
    h /= np.linalg.norm(h)
    assert np.allclose((U @ h) ** 2, 5 ** -0.5)
    print("umbrella: mu = 1/phi, Gram eigenvalues", np.round(ev, 6), "OK")


def rigidity_checks(A, n):
    A = [tuple(a) for a in A]
    Aset = set(A)
    assert len(A) == 5 ** (n // 2) and is_independent(A)
    # (R1)
    for k in itertools.product((-1, 0, 1), repeat=n):
        if any(k):
            s = sum(OMEGA ** (sum(ki * ai for ki, ai in zip(k, a)) % 5) for a in A)
            assert abs(s) < TOL, (k, s)
    # (R2), (R3)
    Ncount = {}
    for y in itertools.product(range(5), repeat=n):
        comp = [a for a in A if adj_or_eq(a, y)]
        tot = sum(PHI ** (-dist(a, y)) for a in comp)
        assert abs(tot - 1) < TOL, (y, tot)
        if y not in Aset:
            assert len(comp) >= 2
        Ncount[y] = len(comp)
    return Ncount


def forney_poly(A, n, Ncount):
    """Return T_k, k=0..n with F = log|A| - sum_k eps^k (1-eps)^(n-k) T_k."""
    T = [0.0] * (n + 1)
    for c in A:
        for S in itertools.product((-1, 0, 1), repeat=n):
            k = sum(1 for s in S if s)
            y = tuple((ci + si) % 5 for ci, si in zip(c, S))
            T[k] += (0.5 ** k) * math.log2(Ncount[y])
    return [t / len(A) for t in T]


def taylor(T, n, logA):
    # coefficients of F(eps) as a polynomial
    poly = np.zeros(n + 1)
    poly[0] = logA
    for k in range(n + 1):
        # eps^k (1-eps)^(n-k)
        for j in range(n - k + 1):
            poly[k + j] -= T[k] * math.comb(n - k, j) * (-1) ** j
    return poly / n  # per letter


def endpoint_check(sets):
    # Claim 6: at eps* = 1 - 1/sqrt5 every maximum code of C5^2 gives uniform output and
    # I(X;Y)/2 = log5 - h(eps*) - eps* = C(W_eps*).
    e = 1 - 5 ** -0.5
    h = -e * math.log2(e) - (1 - e) * math.log2(1 - e)
    C = math.log2(5) - h - e
    for A in sets:
        PY = {}
        for c in A:
            for S in itertools.product((-1, 0, 1), repeat=2):
                k = sum(1 for t in S if t)
                y = tuple((ci + si) % 5 for ci, si in zip(c, S))
                PY[y] = PY.get(y, 0) + (1 - e) ** (2 - k) * (e / 2) ** k / len(A)
        assert len(PY) == 25 and all(abs(v - 1 / 25) < TOL for v in PY.values())
        HY = -sum(v * math.log2(v) for v in PY.values())
        I = (HY - 2 * (h + e)) / 2
        assert abs(I - C) < TOL
    F = 0.5 * math.log2(5) - e + e * e / 2
    print(f"endpoint eps*={e:.6f}: uniform output, I/2 = C = {C:.6f}; Forney F/2 = {F:.6f}")


def max_sets_n2():
    V = list(itertools.product(range(5), repeat=2))
    out = []

    def rec(start, cur):
        if len(cur) == 5:
            out.append(list(cur))
            return
        for i in range(start, len(V)):
            if all(not adj_or_eq(V[i], c) for c in cur):
                cur.append(V[i])
                rec(i + 1, cur)
                cur.pop()
    rec(0, [])
    return out


def linear_sets_n4():
    # all 2-dim subspaces of F5^4 that are independent in C5^4
    vecs = [v for v in itertools.product(range(5), repeat=4) if any(v)]
    seen = set()
    out = []
    for u in vecs:
        for v in vecs:
            span = frozenset(tuple((a * x + b * y) % 5 for x, y in zip(u, v))
                             for a in range(5) for b in range(5))
            if len(span) != 25 or span in seen:
                continue
            seen.add(span)
            if is_independent(span):
                out.append(sorted(span))
    return out, len(seen)


def main():
    check_umbrella()
    rng = random.Random(SEED)
    S2 = max_sets_n2()
    assert len(S2) == 10
    print("n=2: maximum independent sets:", len(S2))
    for A in S2:
        Nc = rigidity_checks(A, 2)
        T = forney_poly(A, 2, Nc)
        p = taylor(T, 2, math.log2(len(A)))
        assert abs(p[1] + 1) < TOL and abs(p[2] - 0.5) < TOL
    print("n=2: R1-R3 hold; every set has F/2 = (1/2)log5 - eps + eps^2/2 exactly")
    endpoint_check(S2)

    lin, nsub = linear_sets_n4()
    print(f"n=4: {nsub} two-dim subspaces, {len(lin)} independent (maximum) ones")
    lin_keys = {}
    for A in lin:
        Nc = rigidity_checks(A, 4)
        p = taylor(forney_poly(A, 4, Nc), 4, math.log2(25))
        key = (round(-p[1], 9), round(p[2], 9))
        lin_keys[key] = lin_keys.get(key, 0) + 1
    slopes = {k[0] for k in lin_keys}
    print("n=4 linear: R1-R3 hold; (slope, eps^2 coeff per letter) -> count")
    for key in sorted(lin_keys):
        print("   ", key, lin_keys[key])

    twist_slopes = {}
    for _ in range(TWIST):
        perm = rng.sample(range(4), 4)
        S1 = rng.choice(S2)
        A = []
        for x in S1:
            S = rng.choice(S2)
            for y in S:
                z = (x[0], x[1], y[0], y[1])
                A.append(tuple(z[perm[i]] for i in range(4)))
        Nc = rigidity_checks(A, 4)
        p = taylor(forney_poly(A, 4, Nc), 4, math.log2(25))
        key = (round(-p[1], 9), round(p[2], 9))
        twist_slopes[key] = twist_slopes.get(key, 0) + 1
    print(f"n=4 twisted products ({TWIST} samples): R1-R3 hold; (slope, eps^2 coeff) -> count")
    for key in sorted(twist_slopes):
        print("   ", key, twist_slopes[key])
    assert min(k[0] for k in twist_slopes) >= 1 - TOL
    assert min(slopes) >= 1 - TOL
    print("ALL OK")


if __name__ == "__main__":
    main()
