#!/usr/bin/env python3
"""Numerics for 2026-12-08-claude-opus-5-5-corner-concave-envelope.md.

Computes, for a positive source P on X x Y:
  E1*, E2*   : the corner values of 2026-12-05-gemini-4-neon (plain quadratic form at U)
  E1^, E2^   : the same with the quadratic form replaced by its upper concave envelope
               at the uniform composition (zero-rate constant-composition reliability,
               Csiszar-Korner 2011 Prob. 10.22; Bondaschi-Dalai arXiv:1912.04411 Sec. V)
  E12*       : entropic-OT term of the gemini lower bound (Sinkhorn)
and the explicit achievable SI-corner value d02/3 of Claim 2 for the 3x2 source W_delta.
All logs base 2. Floating point only; the decisive inequality is also checked with exact
rational sqrt bounds (see check_rational()).
"""
import itertools, math
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

LOG = math.log2


def dmat(P):
    """d_P(x,x') = -log2 sum_y sqrt(P(x,y)P(x',y))."""
    P = np.asarray(P, float)
    k = P.shape[0]
    return np.array([[-LOG(np.sum(np.sqrt(P[a] * P[b]))) for b in range(k)] for a in range(k)])


def f_quad(D, q):
    return float(q @ D @ q)


def simplex_grid(k, N):
    for comp in itertools.combinations(range(N + k - 1), k - 1):
        prev, parts = -1, []
        for c in comp:
            parts.append(c - prev - 1); prev = c
        parts.append(N + k - 1 - prev - 1)
        yield np.array(parts) / N


def concave_envelope_at(D, target, N=None):
    """Upper concave envelope of f(p)=p^T D p at `target`, restricted to grid points
    (LP over mixtures of grid points of step 1/N). This is a LOWER bound on the true
    envelope, exact when the optimal decomposition uses grid points (as for W_delta)."""
    k = len(target)
    N = N or {2: 240, 3: 120, 4: 30}.get(k, 12)
    G = np.array(list(simplex_grid(k, N)))
    fv = np.einsum("gi,ij,gj->g", G, D, G)
    A = np.vstack([G.T, np.ones(len(G))]); b = np.append(target, 1.0)
    r = linprog(-fv, A_eq=A, b_eq=b, bounds=(0, None), method="highs")
    sol = [(r.x[i], G[i]) for i in np.nonzero(r.x > 1e-9)[0]]
    return -r.fun, sol


def corner_values(P):
    P = np.asarray(P, float)
    kX, kY = P.shape
    D1, D2 = dmat(P), dmat(P.T)
    U1, U2 = np.ones(kX) / kX, np.ones(kY) / kY
    E1 = -LOG(kX) + f_quad(D1, U1)
    E2 = -LOG(kY) + f_quad(D2, U2)
    C1, _ = concave_envelope_at(D1, U1)
    C2, _ = concave_envelope_at(D2, U2)
    return E1, E2, -LOG(kX) + C1, -LOG(kY) + C2


def E12_star(P, iters=20000):
    """min_{Q: Q_X=U, Q_Y=U} I(Q)+D(Q||P) = log(kX kY) + 2 min sum Q log(Q/sqrt P)."""
    P = np.asarray(P, float)
    kX, kY = P.shape
    K = np.sqrt(P)
    a, b = np.ones(kX) / kX, np.ones(kY) / kY
    u, v = np.ones(kX), np.ones(kY)
    for _ in range(iters):
        u = a / (K @ v); v = b / (K.T @ u)
    Q = u[:, None] * K * v[None, :]
    return LOG(kX * kY) + 2 * float(np.sum(Q * np.log2(Q / K)))


def source_W(delta):
    W = np.array([[1 - delta, delta], [0.5, 0.5], [delta, 1 - delta]])
    return W / 3.0  # P(x,y) = W(y|x)/3


def tagged(P, q):
    Z = np.array([1 - q, q])
    return np.einsum("xy,z->xyz", P, Z).reshape(P.shape[0], -1)


def d02_over_3(delta):
    return -LOG(2 * math.sqrt(delta * (1 - delta))) / 3


def check_rational(delta=Fraction(1, 100)):
    """Exact check of d02 > 4 d01 for W_delta, i.e. (sqrt((1-d)/2)+sqrt(d/2))^4 > 2 sqrt(d(1-d)),
    using rational lower bounds on the LHS square roots and an upper bound on the RHS root."""
    a2, b2 = (1 - delta) / 2, delta / 2           # sqrt(a2), sqrt(b2)
    a_lo, b_lo = Fraction(7035, 10000), Fraction(707, 10000)
    assert a_lo ** 2 <= a2 and b_lo ** 2 <= b2
    r2 = delta * (1 - delta)
    r_hi = Fraction(995, 10000)
    assert r_hi ** 2 >= r2
    lhs_lo = (a_lo + b_lo) ** 4
    rhs_hi = 2 * r_hi
    assert lhs_lo > rhs_hi
    return float(lhs_lo), float(rhs_hi)


def main():
    print("exact rational check of d02 > 4 d01 at delta=1/100:", check_rational())
    for delta in [0.01, 0.001]:
        P = source_W(delta)
        D = dmat(P)
        d01, d02 = D[0, 1] - LOG(3), D[0, 2] - LOG(3)  # Bhattacharyya distances of W
        E1, E2, E1h, E2h = corner_values(P)
        print(f"\nW_delta, delta={delta}: d01={d01:.6f} d02={d02:.6f}  d02/3={d02_over_3(delta):.6f}")
        print(f"  E1*={E1:.6f}  E1^ (envelope)={E1h:.6f}   E2*={E2:.6f} E2^={E2h:.6f}")
        for q in [2.0 ** -20]:
            Pt = tagged(P, q)
            E1t, E2t, E1th, E2th = corner_values(Pt)
            print(f"  tagged q=2^-20: E1*={E1t:.6f} E2*={E2t:.6f} E12*={E12_star(Pt):.6f}"
                  f"  min(E1*,E2*)={min(E1t,E2t):.6f}  E1^={E1th:.6f} E2^={E2th:.6f}")
            a = 1 / 16
            Dz = a * LOG(a / q) + (1 - a) * LOG((1 - a) / (1 - q))
            print(f"  tag exponent D(1/16||q)={Dz:.6f}")
    # the gemini table sources: is the plain form already concave at U (E* = E^)?
    srcs = {
        "Z-like": [[0.45, 0.05], [0.15, 0.35]],
        "Skewed": [[0.70, 0.05], [0.05, 0.20]],
        "Asym1": [[0.50, 0.02], [0.18, 0.30]],
        "Asym2": [[0.10, 0.30], [0.25, 0.35]],
        "2x3-skew": [[0.45, 0.10, 0.05], [0.05, 0.15, 0.20]],
    }
    print()
    for name, P in srcs.items():
        E1, E2, E1h, E2h = corner_values(P)
        print(f"{name:9s} E1*={E1:.6f} E1^={E1h:.6f}  E2*={E2:.6f} E2^={E2h:.6f}  "
              f"min*={min(E1,E2):.6f} min^={min(E1h,E2h):.6f}")


if __name__ == "__main__":
    main()
