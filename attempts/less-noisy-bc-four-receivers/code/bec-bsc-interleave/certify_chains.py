"""Exact certificates for the BEC/BEC/BSC/BSC four-receiver less-noisy chains.

Chain notation: (e1, e2, p3, p4) means Y1 = BEC(e1), Y2 = BEC(e2), Y3 = BSC(p3), Y4 = BSC(p4),
all with the same binary input X.  c_j := (1 - 2 p_j)^2,  m := 1 - e2,  kappa3 := c3 / (1 - c3).

Part 1 (interleavable, exact rationals): Option-II construction of the attempt file
  V1 = flagged mixture {perfect w.p. e2... } -- see Claim 4; condition e1 <= 4 p3 (1 - p3/e2).
Part 2 (NOT interleavable, exact rationals): weak-duality certificate of Claim 3:
  if interleavable then 1 - e1 >= L(tau0, lam, kap) - delta, where
  L = m (1 - tau0)^2 + lam c4 - kap kappa3  and  F(d) + delta >= 0 on [0, 1) with
  F(d) = A(d) - lam d^2 + kap d^2/(1 - d^2),  A(d) = d^2 (d < tau0),  2 d tau0 - tau0^2 (d >= tau0).
  F + delta >= 0 is checked exactly: on [0, tau0] it follows from lam <= 1 (checked);
  on [tau0, 1] the polynomial P(d) = (2 d tau0 - tau0^2 - lam d^2 + delta)(1 - d^2) + kap d^2
  is shown positive by exact Bernstein expansion with de Casteljau subdivision.
Part 3 (interleavable, arb ball arithmetic via python-flint): Theorem-S threshold
  e1_cf = e2 - (theta d_h - m)^2 / (theta - m) evaluated rigorously.

Every inequality in Parts 1-2 is decided with fractions.Fraction (no floating point).
Floats are used only to *find* candidate certificate parameters, which are then rounded
to rationals and re-verified exactly.

usage: python3 certify_chains.py        (needs numpy; python-flint for Part 3)
"""
from fractions import Fraction as Fr
from math import comb
import numpy as np


# ---------------------------------------------------------------- exact polynomial tools
def poly_mul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def poly_compose_affine(p, lo, hi):
    """coefficients (in t) of p(lo + (hi - lo) t)."""
    out = [Fr(0)]
    lin = [lo, hi - lo]
    powk = [Fr(1)]
    for k, ck in enumerate(p):
        out = poly_add(out, [ck * x for x in powk])
        powk = poly_mul(powk, lin)
    return out


def bernstein(p):
    n = len(p) - 1
    return [sum(Fr(comb(i, j), comb(n, j)) * p[j] for j in range(i + 1)) for i in range(n + 1)]


def decasteljau_split(b):
    left, right = [b[0]], [b[-1]]
    cur = list(b)
    while len(cur) > 1:
        cur = [(cur[i] + cur[i + 1]) / 2 for i in range(len(cur) - 1)]
        left.append(cur[0])
        right.append(cur[-1])
    return left, right[::-1]


def positive_on(p, lo, hi, maxdepth=40):
    """Exact proof that polynomial p (coeff list, ascending) is > 0 on [lo, hi]."""
    stack = [(bernstein(poly_compose_affine(p, lo, hi)), 0)]
    pieces = 0
    while stack:
        b, dep = stack.pop()
        if min(b) > 0:
            pieces += 1
            continue
        if b[0] <= 0 or b[-1] <= 0 or dep >= maxdepth:
            return False, pieces
        l, r = decasteljau_split(b)
        stack += [(l, dep + 1), (r, dep + 1)]
    return True, pieces


# ---------------------------------------------------------------- Part 1
def option2(e1, e2, p3, p4):
    """V1 = (perfect w.p. 1-e2, BSC(r) w.p. e2, flagged), r = p3/e2; V2 = BSC(p3); V3 = BSC(p4)."""
    assert e2 > 2 * p3
    r = p3 / e2
    E1c = (1 - e2) + e2 * (1 - 2 * r) ** 2          # = 1 - 4 p3 (1 - p3/e2)
    checks = {
        "less-noisy chain: e1<=e2<=4p3(1-p3), p3<=p4<1/2": e1 <= e2 <= 4 * p3 * (1 - p3) and p3 <= p4 < Fr(1, 2),
        "V1 has perfect mass 1-e2 (=> V1 degraded-dominates BEC(e2))": True,
        "BEC(e1) >= V1 (phi test at w=0): E1[c] <= 1-e1": E1c <= 1 - e1,
        "V1 -> BSC(p3) by forgetting the flag: e2*r == p3": e2 * r == p3,
        "BEC(e2) >= BSC(p3): e2 <= 4p3(1-p3)": e2 <= 4 * p3 * (1 - p3),
        "BSC(p3) degraded to BSC(p4): p3 <= p4": p3 <= p4,
    }
    return E1c, checks


# ---------------------------------------------------------------- Part 2
def tangent_params(e1, e2, p3, p4):
    """float candidate (tau0, lam, kap) from complementary slackness at the two-point optimum."""
    e2, p3, p4 = float(e2), float(p3), float(p4)
    c3, c4 = (1 - 2 * p3) ** 2, (1 - 2 * p4) ** 2
    ch = 1 - c4 * (1 - c3) / c3
    dh = np.sqrt(ch)
    th = c4 / ch
    m = 1 - e2
    t0 = (th * dh - m) / (th - m)
    A = np.array([[-ch, ch / (1 - ch)], [-2 * dh, 2 * dh / (1 - ch) ** 2]])
    b = -np.array([2 * dh * t0 - t0 ** 2, 2 * t0])
    lam, kap = np.linalg.solve(A, b)
    return t0, lam, kap, 1 - (m + (th - m) * t0 ** 2)


def certify_not_interleavable(e1, e2, p3, p4, delta=Fr(1, 10 ** 7), den=10 ** 6):
    t0f, lamf, kapf, e1cf = tangent_params(e1, e2, p3, p4)
    tau0 = Fr(t0f).limit_denominator(den)
    lam = Fr(lamf).limit_denominator(den)
    kap = Fr(kapf).limit_denominator(den)
    c3, c4 = (1 - 2 * p3) ** 2, (1 - 2 * p4) ** 2
    kappa3 = c3 / (1 - c3)
    m = 1 - e2
    # piece [tau0, 1]:  P(d) = (2 tau0 d - tau0^2 - lam d^2 + delta)(1 - d^2) + kap d^2
    q = [-tau0 ** 2 + delta, 2 * tau0, -lam]
    P = poly_add(poly_mul(q, [Fr(1), Fr(0), Fr(-1)]), [Fr(0), Fr(0), kap])
    ok_hi, pieces = positive_on(P, tau0, Fr(1))
    ok_lo = (0 <= tau0 <= 1) and lam >= 0 and kap >= 0 and lam <= 1   # piece [0,tau0]: (1-lam)d^2 + kap d^2/(1-d^2) >= 0
    L = m * (1 - tau0) ** 2 + lam * c4 - kap * kappa3 - delta
    return dict(tau0=tau0, lam=lam, kap=kap, delta=delta, ok_lo=ok_lo, ok_hi=ok_hi,
                bernstein_pieces=pieces, L=L, one_minus_e1=1 - e1, margin=L - (1 - e1),
                certified=ok_lo and ok_hi and L > 1 - e1, e1_cf_float=e1cf)


# ---------------------------------------------------------------- Part 3
def theorem_S_arb(e1, e2, p3, p4):
    from flint import arb
    q = lambda x: arb(x.numerator) / arb(x.denominator)
    E1, E2, P3, P4 = map(q, (e1, e2, p3, p4))
    c3, c4 = (1 - 2 * P3) ** 2, (1 - 2 * P4) ** 2
    ch = 1 - c4 * (1 - c3) / c3
    dh = ch.sqrt()
    th = c4 / ch
    m = 1 - E2
    nontrivial = th * dh > m
    e1cf = E2 - (th * dh - m) ** 2 / (th - m)
    return dict(theta_dh=th * dh, m=m, nontrivial=nontrivial, e1_cf=e1cf,
                e1_below=(E1 < e1cf), ch_ge_c3=(ch >= c3), m_gt_c4=(m > c4))


if __name__ == "__main__":
    print("=== Part 1: Option-II certificate (exact) ===")
    for name, ch in [("A  (prior attempt)", (Fr(1, 4), Fr(3, 10), Fr(1, 10), Fr(3, 25)))]:
        E1c, checks = option2(*ch)
        print(name, ch, "E1[c] =", E1c, "= %.6f" % float(E1c))
        for k, v in checks.items():
            print("   [%s] %s" % ("ok" if v else "FAIL", k))
    print()
    print("=== Part 2: non-interleavability certificates (exact) ===")
    for name, ch in [("A' (prior attempt)", (Fr(3, 10), Fr(17, 50), Fr(1, 10), Fr(21, 200))),
                     ("B", (Fr(33, 100), Fr(7, 20), Fr(1, 10), Fr(21, 200)))]:
        e1, e2, p3, p4 = ch
        assert e1 < e2 <= 4 * p3 * (1 - p3) and p3 < p4 < Fr(1, 2)
        r = certify_not_interleavable(*ch)
        print(name, tuple(str(x) for x in ch))
        print("   tau0=%s lam=%s kap=%s delta=%s" % (r["tau0"], r["lam"], r["kap"], r["delta"]))
        print("   piece [0,tau0] ok: %s ; piece [tau0,1] Bernstein-positive: %s (%d leaves)"
              % (r["ok_lo"], r["ok_hi"], r["bernstein_pieces"]))
        print("   L = %.9f  vs 1-e1 = %.9f  margin = %.3e  (float e1_cf = %.6f)"
              % (float(r["L"]), float(r["one_minus_e1"]), float(r["margin"]), r["e1_cf_float"]))
        print("   CERTIFIED NOT INTERLEAVABLE:", r["certified"])
        print("   not degraded pairs: e2>2p3 (Y3 not deg. from Y2): %s, e2>2p4 (Y4 not deg. from Y2): %s, "
              "e1>2p3 (Y3 not deg. from Y1): %s" % (e2 > 2 * p3, e2 > 2 * p4, e1 > 2 * p3))
    print()
    print("=== Part 3: Theorem S threshold (arb balls) ===")
    for name, ch in [("A ", (Fr(1, 4), Fr(3, 10), Fr(1, 10), Fr(3, 25))),
                     ("D ", (Fr(29, 100), Fr(17, 50), Fr(1, 10), Fr(21, 200))),
                     ("A'", (Fr(3, 10), Fr(17, 50), Fr(1, 10), Fr(21, 200))),
                     ("B ", (Fr(33, 100), Fr(7, 20), Fr(1, 10), Fr(21, 200)))]:
        e1, e2, p3, p4 = ch
        r = theorem_S_arb(*ch)
        opt2 = 4 * p3 * (1 - p3 / e2)
        print(name, tuple(str(x) for x in ch), "e1_cf =", r["e1_cf"].str(10),
              "| e1 < e1_cf:", r["e1_below"], "| nontrivial:", r["nontrivial"],
              "| c_h>=c3:", r["ch_ge_c3"], "| OptionII bound %.6f, e1>OptII: %s, e1>2p3: %s, e2>2p4: %s"
              % (float(opt2), e1 > opt2, e1 > 2 * p3, e2 > 2 * p4))
