"""Core routines for certified lower bounds on the zero-undetected-error
(erasures-only) capacity C_0u of a DMC.

Two families of lower bounds, both valid for EVERY input distribution P on X^k
(no optimisation needs to be certified, only the evaluation at the chosen P):

  (F)  k-letter Forney bound  [Forney 1968; BLS 2014 eq. (10)]
         C_0u >= (1/k) sum_y (P W^k)(y) log 1/P(X^k(y)),
       X^k(y) = {x in X^k : W^k(y|x) > 0}.

  (LM) k-letter Csiszar-Korner-Hui bound for the erasures-only metric
       [CK 1981, Hui 1983, CN 1995; BLS 2014 eq. (9)]
         C_0u >= (1/k) min { I(Q) : Q on supp(W^k), Q_X = P, Q_Y = P W^k }.
       The inner minimum is an entropic transport problem; for ANY real
       dual vectors (alpha, beta),
         min_Q sum Q log Q >= sum_x alpha_x P(x) + sum_y beta_y R(y)
                              - sum_{(x,y) in S} exp(alpha_x + beta_y - 1),
       and I(Q) = sum Q log Q + H(P) + H(R). So a dual point from Sinkhorn
       gives a certified lower bound once evaluated in ball arithmetic.

All certified evaluations use python-flint (arb balls); P and the dual
vectors are converted to exact rationals first.  Logs are natural inside,
results are reported in bits.
"""
import itertools
from fractions import Fraction

import numpy as np
import flint
from flint import arb, fmpq

flint.ctx.prec = 200
LN2 = arb(2).log()


# ---------------------------------------------------------------- channels
def typewriter(q, eps):
    """q-ary typewriter: W(x|x) = 1-eps, W(x+1 mod q|x) = eps (eps a Fraction)."""
    eps = Fraction(eps)
    W = [[Fraction(0)] * q for _ in range(q)]
    for x in range(q):
        W[x][x] += 1 - eps
        W[x][(x + 1) % q] += eps
    return W


def power(W, k):
    """k-fold product channel as (inputs, outputs, dict-of-rows) with exact Fractions.
    Rows only list the positive entries."""
    nx, ny = len(W), len(W[0])
    xs = list(itertools.product(range(nx), repeat=k))
    ys = list(itertools.product(range(ny), repeat=k))
    yidx = {y: i for i, y in enumerate(ys)}
    rows = []
    for x in xs:
        supp = [[(y, W[xi][y]) for y in range(ny) if W[xi][y] > 0] for xi in x]
        row = {}
        for combo in itertools.product(*supp):
            pr = Fraction(1)
            for (_, p) in combo:
                pr *= p
            row[yidx[tuple(y for (y, _) in combo)]] = pr
        rows.append(row)
    return xs, ys, rows


# ---------------------------------------------------------------- helpers
def to_fmpq(fr):
    return fmpq(fr.numerator, fr.denominator)


def float_to_fmpq(v):
    fr = Fraction(float(v))  # exact binary value of the double
    return fmpq(fr.numerator, fr.denominator)


def rationalize_pmf(p, den=10**9):
    """Round a float pmf to an exact rational pmf (Fractions), preserving zeros."""
    p = np.maximum(np.asarray(p, dtype=float), 0)
    p = p / p.sum()
    num = [int(round(v * den)) for v in p]
    # fix the sum on the largest entry
    i = int(np.argmax(num))
    num[i] += den - sum(num)
    assert all(v >= 0 for v in num)
    return [Fraction(v, den) for v in num]


def entropy_arb(pmf):
    s = arb(0)
    for v in pmf:
        if v > 0:
            a = arb(to_fmpq(v))
            s -= a * a.log()
    return s


def output_pmf(P, rows, ny):
    R = [Fraction(0)] * ny
    for x, px in enumerate(P):
        if px > 0:
            for y, w in rows[x].items():
                R[y] += px * w
    return R


# ---------------------------------------------------------------- Forney bound
def forney_float(P, rows, ny):
    P = np.asarray(P, float)
    R = np.zeros(ny)
    PX = np.zeros(ny)
    for x, px in enumerate(P):
        if px > 0:
            for y, w in rows[x].items():
                R[y] += px * float(w)
                PX[y] += px
    m = R > 0
    return float(np.sum(R[m] * np.log(1.0 / PX[m])))


def forney_certified(P, rows, ny):
    """Exact-rational P; returns arb (nats) for sum_y R(y) log 1/P(X(y))."""
    R = [Fraction(0)] * ny
    PX = [Fraction(0)] * ny
    for x, px in enumerate(P):
        if px > 0:
            for y, w in rows[x].items():
                R[y] += px * w
                PX[y] += px
    s = arb(0)
    for y in range(ny):
        if R[y] > 0:
            s -= arb(to_fmpq(R[y])) * arb(to_fmpq(PX[y])).log()
    return s


# ---------------------------------------------------------------- LM bound
def lm_float(P, rows, ny, iters=20000, tol=1e-13):
    """Inner min of the LM bound by Sinkhorn scaling; returns (value_nats, alpha, beta)."""
    P = np.asarray(P, float)
    xs = [x for x in range(len(P)) if P[x] > 0]
    R = np.zeros(ny)
    for x in xs:
        for y, w in rows[x].items():
            R[y] += P[x] * float(w)
    ys = [y for y in range(ny) if R[y] > 0]
    yi = {y: j for j, y in enumerate(ys)}
    K = np.zeros((len(xs), len(ys)))
    for i, x in enumerate(xs):
        for y in rows[x]:
            K[i, yi[y]] = 1.0
    p = P[xs]
    r = R[ys]
    u = np.ones(len(xs))
    v = np.ones(len(ys))
    for it in range(iters):
        u = p / (K @ v)
        v = r / (K.T @ u)
        err = np.abs(u * (K @ v) - p).sum() + np.abs(v * (K.T @ u) - r).sum()
        if err < tol:
            break
    Q = (u[:, None] * K) * v[None, :]
    Qp = Q[Q > 0]
    val = float(np.sum(Qp * np.log(Qp)) - np.sum(p * np.log(p)) - np.sum(r * np.log(r)))
    alpha = np.zeros(len(P))
    beta = np.zeros(ny)
    alpha[xs] = np.log(u) + 1.0
    beta[ys] = np.log(v)
    return val, alpha, beta, xs, ys


def lm_certified(P, rows, ny, alpha, beta):
    """P exact Fractions; alpha/beta arbitrary floats (converted exactly).
    Returns an arb ball that is a rigorous LOWER bound (nats) on
    min{I(Q): supp Q in supp(W), Q_X=P, Q_Y=PW}: the dual objective plus H(P)+H(R)."""
    R = output_pmf(P, rows, ny)
    a = [arb(float_to_fmpq(t)) for t in alpha]
    b = [arb(float_to_fmpq(t)) for t in beta]
    g = arb(0)
    for x, px in enumerate(P):
        if px > 0:
            g += a[x] * arb(to_fmpq(px))
            for y in rows[x]:
                g -= (a[x] + b[y] - 1).exp()
    for y in range(ny):
        if R[y] > 0:
            g += b[y] * arb(to_fmpq(R[y]))
    return g + entropy_arb(P) + entropy_arb(R)


def bits_lower(a, k=1):
    """Rigorous lower endpoint (as a Python float rounded DOWN) of a/(k ln 2)."""
    v = a / (k * LN2)
    lo = v.mid() - v.rad()
    # convert to float conservatively
    f = float(lo)
    # step down one ulp to be safe against the float conversion
    return float(np.nextafter(f, -np.inf)), v
