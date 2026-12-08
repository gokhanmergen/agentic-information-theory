"""Exact certificate for the V-sandwich exact cone on W_B = (X, BEC(9/20), BSC(11/100)).

V = EBSC(a, r): noiseless copy of X with prob a, BSC(r) otherwise (flag observed).
a = 27/80, r = 9/50.  Checks (exact integer/rational arithmetic):
  (mc)  a + (1-a)(1-h(r)) <= 11/20  <=>  h(9/50) >= 36/53
  (mc0) h(11/100) >= 9/20   (W_B is a more-capable chain)
  (ln)  Q(x) = a(1-ur x)(1-up x) + (1-a)ur(1-x)(1-up x) - up(1-x)(1-ur x) >= 0 on [0,1]
Then (numerical, not part of the proof) LPs over discretised BMS measures V:
  kappa* = sup{ mu_V({1}) : J_V <= (11/20) h, V ln-dominates BSC(11/100) }
  d*(t)  = min_V [ max_q (t h - J_V) + max_q (J_V - J_2) ]   (penalty of the theorem)
"""
from fractions import Fraction as F

def entropy_sign(m, k, a, b):
    """sign of h2(m/k) - a/b, exact (k^{kb} vs 2^{ka} (m^m (k-m)^{k-m})^b)."""
    lhs = k ** (k * b)
    rhs = 2 ** (k * a) * (m ** m * (k - m) ** (k - m)) ** b
    return (lhs > rhs) - (lhs < rhs)

a, r, p, tau = F(27, 80), F(9, 50), F(11, 100), F(11, 20)
ur, up = (1 - 2 * r) ** 2, (1 - 2 * p) ** 2
# (mc): a + (1-a)(1-h) <= tau  <=>  h >= (1-tau)/(1-a)
thr = (1 - tau) / (1 - a)
assert thr == F(36, 53)
assert entropy_sign(9, 50, 36, 53) > 0          # h(9/50) > 36/53
assert entropy_sign(11, 100, 9, 20) > 0         # h(11/100) > 9/20
# (ln): quadratic coefficients
c0 = a + (1 - a) * ur - up
c1 = -a * (ur + up) - (1 - a) * ur * (1 + up) + up * (1 + ur)
c2 = a * ur * up + (1 - a) * ur * up - up * ur
print("ur, up =", ur, up)
print("Q(x) = %s + %s x + %s x^2" % (c0, c1, c2))
assert c2 == 0  # Q is affine!
assert c0 > 0 and c0 + c1 > 0                   # affine and positive at both ends
print("Q(0) =", c0, float(c0), " Q(1) =", c0 + c1, float(c0 + c1))
print("certified kappa_V = a =", a, float(a))

if __name__ == "__main__":
    import numpy as np
    from scipy.optimize import linprog
    def h(x):
        x = np.clip(x, 1e-300, 1 - 1e-16)
        return -x * np.log2(x) - (1 - x) * np.log2(1 - x)
    tauf, upf = 0.55, float(up)
    ss = np.concatenate([np.linspace(0, 0.999, 800), [1.0]])
    us = ss ** 2
    qs = np.concatenate([np.logspace(-60, -3, 120), np.linspace(1e-3, 0.5, 500)])
    def J(s, q):
        if s == 1.0:
            return h(q)
        d = (1 - s) / 2
        return h(q * (1 - d) + (1 - q) * d) - h(np.full_like(q, d))
    Jm = np.array([J(s, qs) for s in ss]).T
    xs = np.concatenate([np.linspace(0, 0.99, 300), 1 - np.logspace(-2, -7, 50)])
    Aln = np.array([[(u / (1 - u * x) if u < 1 else 1 / (1 - x)) for u in us] for x in xs])
    bln = upf / (1 - upf * xs)
    H = h(qs); J2 = tauf * H
    J3 = h(qs * 0.89 + (1 - qs) * 0.11) - h(np.full_like(qs, 0.11))
    n = len(ss)
    # kappa*
    c = np.zeros(n); c[-1] = -1
    res = linprog(c, A_ub=np.vstack([Jm, -Aln]), b_ub=np.concatenate([J2, -bln]),
                  A_eq=np.ones((1, n)), b_eq=[1], bounds=(0, None), method="highs")
    print("LP kappa* (BMS V, discretised) ~", -res.fun)
    # d*(t): variables mu (n), s1, s2
    for t in [0.30, 0.34, 0.36, 0.40, 0.45, 0.50, 0.55]:
        nq = len(qs)
        A1 = np.hstack([-Jm, -np.ones((nq, 1)), np.zeros((nq, 1))]); b1 = -t * H
        A2 = np.hstack([Jm, np.zeros((nq, 1)), -np.ones((nq, 1))]); b2 = J2
        A3 = np.hstack([-Aln, np.zeros((len(xs), 2))]); b3 = -bln
        cc = np.zeros(n + 2); cc[-2:] = 1
        Aeq = np.zeros((1, n + 2)); Aeq[0, :n] = 1
        res = linprog(cc, A_ub=np.vstack([A1, A2, A3]), b_ub=np.concatenate([b1, b2, b3]),
                      A_eq=Aeq, b_eq=[1], bounds=(0, None), method="highs")
        d3 = np.max(t * H - J3)   # codex-wave penalty with V = Y3
        print(f"t={t:.2f}: d*(t) ~ {res.fun:.3e}   (V=Y3 penalty Delta_3(t) = {d3:.5f})")
