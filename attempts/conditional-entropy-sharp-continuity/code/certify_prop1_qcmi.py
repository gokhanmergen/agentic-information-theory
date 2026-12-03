#!/usr/bin/env python3
"""Exact certificate for Proposition 1 of paper/mutual-information-sharp-continuity/main.tex
(strict saturation drop for two-qubit classical-C QCMI), plus interval checks of the printed
decimals of Table II and of two printed constants.

Proposition 1 (all arithmetic exact, in Q(sqrt 5); no floating point):
  rho = 6/7 |Phi2><Phi2| (x) |0><0| + 1/7 |Phi2><Phi2| (x) |1><1|
  sigma = 3/7 |00><00| (x) |0><0| + 4/7 (I_4/4) (x) |1><1|
  I(A;B|C)_rho = 2, I(A;B|C)_sigma = 0, T(rho, sigma) = (3 sqrt5 + 3)/14 < 1/sqrt2.
Entropies are -sum m*lam*log2(lam) over the exact eigenvalues (all rational here); the
conditional mutual informations are simplified symbolically (logs of rationals expanded into
log 2, log 3, log 7) and must equal 2 and 0 exactly. The trace distance is half the sum of
the absolute values of the exact eigenvalues of rho - sigma.

Table II and the constants 1.99317 (Thm 5(1), d = 2) and 0.69344 (Prop. 1) are checked with
mpmath interval arithmetic (outward rounding): each printed 5-decimal value v must satisfy
|x - v| <= 5e-6 for the interval enclosure of the exact value x.

Requires: sympy, mpmath.   Run: python3 certify_prop1_qcmi.py   (exit code 0 = certified)
"""
import sys

import mpmath
import sympy as sp

ok = True


def check(cond, msg):
    global ok
    print(("PASS " if cond else "FAIL ") + msg)
    ok = ok and bool(cond)


# ---------------------------------------------------------------- Proposition 1 (exact)
def ket(*bits):
    n = len(bits)
    v = sp.zeros(2 ** n, 1)
    idx = 0
    for b in bits:
        idx = 2 * idx + b
    v[idx] = 1
    return v


def kron(*ms):
    out = ms[0]
    for m in ms[1:]:
        out = sp.kronecker_product(out, m)
    return out


phi2 = (ket(0, 0) + ket(1, 1)) / sp.sqrt(2)
P_phi = phi2 * phi2.T
P00 = ket(0, 0) * ket(0, 0).T
c0 = ket(0) * ket(0).T
c1 = ket(1) * ket(1).T
I4 = sp.eye(4)

rho = sp.Rational(6, 7) * kron(P_phi, c0) + sp.Rational(1, 7) * kron(P_phi, c1)
sigma = sp.Rational(3, 7) * kron(P00, c0) + sp.Rational(4, 7) * kron(I4 / 4, c1)


def ptrace(M, keep):
    """Partial trace of an operator on (C^2)^{(x)3} (order A, B, C), keeping `keep`."""
    keep = sorted(keep)
    dk = 2 ** len(keep)
    out = sp.zeros(dk, dk)
    for i in range(8):
        for j in range(8):
            bi = [(i >> (2 - t)) & 1 for t in range(3)]
            bj = [(j >> (2 - t)) & 1 for t in range(3)]
            if any(bi[t] != bj[t] for t in range(3) if t not in keep):
                continue
            ki = 0
            kj = 0
            for t in keep:
                ki = 2 * ki + bi[t]
                kj = 2 * kj + bj[t]
            out[ki, kj] += M[i, j]
    return out


def entropy(M):
    ev = sp.Matrix(M).eigenvals()
    s = 0
    for lam, mult in ev.items():
        lam = sp.nsimplify(sp.simplify(lam))
        if lam != 0:
            s += -mult * lam * sp.log(lam, 2)
    return s


def qcmi(M):
    A, B, C = 0, 1, 2
    return (entropy(ptrace(M, [A, C])) + entropy(ptrace(M, [B, C]))
            - entropy(ptrace(M, [C])) - entropy(M))


def exact_simplify(expr):
    return sp.simplify(sp.expand_log(sp.expand(expr), force=True))


for name, M in (("rho", rho), ("sigma", sigma)):
    check(sp.simplify(M.trace() - 1) == 0, f"Tr {name} = 1")
    check(all(sp.simplify(l) >= 0 for l in M.eigenvals()), f"{name} >= 0 (exact eigenvalues)")

q_rho = exact_simplify(qcmi(rho))
q_sig = exact_simplify(qcmi(sigma))
check(q_rho == 2, f"I(A;B|C)_rho = {q_rho} (expected 2)")
check(q_sig == 0, f"I(A;B|C)_sigma = {q_sig} (expected 0)")

diff = rho - sigma
evs = diff.eigenvals()
T = sp.simplify(sum(mult * sp.Abs(sp.simplify(l)) for l, mult in evs.items()) / 2)
target = (3 * sp.sqrt(5) + 3) / 14
check(sp.simplify(T - target) == 0, f"T(rho, sigma) = {T} = (3 sqrt5 + 3)/14")
print("     eigenvalues of rho - sigma:", {sp.simplify(k): v for k, v in evs.items()})
# (3 sqrt5 + 3)/14 < 1/sqrt2  <=>  2 (54 + 18 sqrt5) < 196  <=>  36 sqrt5 < 88  <=>  6480 < 7744
check(sp.expand(2 * (3 * sp.sqrt(5) + 3) ** 2) == 108 + 36 * sp.sqrt(5), "2(3 sqrt5 + 3)^2 = 108 + 36 sqrt5")
check(36 ** 2 * 5 < 88 ** 2, "36^2 * 5 = 6480 < 7744 = 88^2, hence T < 1/sqrt2")

# ---------------------------------------------------------------- interval checks
iv = mpmath.iv
iv.dps = 40


def close(x, v, tol=mpmath.mpf("5e-6")):
    """Interval x lies within tol of the printed decimal v."""
    v = mpmath.mpf(v)
    return (x.a >= v - tol) and (x.b <= v + tol)


def eps_cmi(d):
    m = int(mpmath.floor(mpmath.sqrt(d)))
    # exact rational
    return sp.Rational(1) - sp.Rational(d + m * m + m, d * (2 * m + 1)), m


def eps_mi_iv(d, m):
    sd = iv.sqrt(iv.mpf(d))
    return 1 - iv.mpf(m) / d - (1 - iv.mpf(m) / sd) ** 2


table = {  # d: (epsCMI exact as printed, epsCMI decimal, epsMI decimal, 1-1/d, sqrt(1-1/d), 1-1/d^2)
    2: ("1/3", "0.33333", "0.41421", "0.50000", "0.70711", "0.75000"),
    3: ("4/9", "0.44444", "0.48803", "0.66667", "0.81650", "0.88889"),
    4: ("1/2", "0.50000", "0.50000", "0.75000", "0.86603", "0.93750"),
    5: ("14/25", "0.56000", "0.58885", "0.80000", "0.89443", "0.96000"),
    6: ("3/5", "0.60000", "0.63299", "0.83333", "0.91287", "0.97222"),
    7: ("22/35", "0.62857", "0.65472", "0.85714", "0.92582", "0.97959"),
    8: ("13/20", "0.65000", "0.66421", "0.87500", "0.93541", "0.98438"),
    9: ("2/3", "0.66667", "0.66667", "0.88889", "0.94281", "0.98765"),
    10: ("24/35", "0.68571", "0.69737", "0.90000", "0.94868", "0.99000"),
}
for d, (cmi_frac, cmi_dec, mi_dec, a_dec, q_dec, b_dec) in table.items():
    e_cmi, m = eps_cmi(d)
    check(e_cmi == sp.Rational(cmi_frac), f"d={d}: eps*_CMI = {e_cmi} (printed {cmi_frac})")
    check(close(iv.mpf(sp.Rational(e_cmi).p) / sp.Rational(e_cmi).q, cmi_dec), f"d={d}: eps*_CMI ~ {cmi_dec}")
    check(close(eps_mi_iv(d, m), mi_dec), f"d={d}: eps*_MI ~ {mi_dec}")
    check(close(1 - iv.mpf(1) / d, a_dec), f"d={d}: 1-1/d ~ {a_dec}")
    check(close(iv.sqrt(1 - iv.mpf(1) / d), q_dec), f"d={d}: sqrt(1-1/d) ~ {q_dec}")
    check(close(1 - iv.mpf(1) / d ** 2, b_dec), f"d={d}: 1-1/d^2 ~ {b_dec}")

# printed closed forms of eps*_MI in Table II (exact)
mi_forms = {2: sp.sqrt(2) - 1, 3: (2 * sp.sqrt(3) - 2) / 3, 4: sp.Rational(1, 2),
            5: (4 * sp.sqrt(5) - 6) / 5, 6: (4 * sp.sqrt(6) - 6) / 6, 7: (4 * sp.sqrt(7) - 6) / 7,
            8: (4 * sp.sqrt(8) - 6) / 8, 9: sp.Rational(2, 3), 10: (6 * sp.sqrt(10) - 12) / 10}
for d, form in mi_forms.items():
    m = int(sp.floor(sp.sqrt(d)))
    exact = 1 - sp.Rational(m, d) - (1 - m / sp.sqrt(d)) ** 2
    check(sp.simplify(sp.radsimp(exact - form)) == 0, f"d={d}: eps*_MI closed form {form}")


def h_iv(x):
    return -x * iv.log(x) / iv.log(2) - (1 - x) * iv.log(1 - x) / iv.log(2)


e2 = 1 / iv.sqrt(iv.mpf(2))
check(close(h_iv(e2) + e2 * iv.log(3) / iv.log(2), "1.99317"),
      "h(1/sqrt2) + log2(3)/sqrt2 ~ 1.99317 (Thm 5(1), d = 2)")
check(close((3 * iv.sqrt(iv.mpf(5)) + 3) / 14, "0.69344"), "(3 sqrt5 + 3)/14 ~ 0.69344")

print("ALL CERTIFIED" if ok else "CERTIFICATION FAILED")
sys.exit(0 if ok else 1)
