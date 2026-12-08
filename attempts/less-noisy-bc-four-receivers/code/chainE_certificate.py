"""Exact certificates: chains E and E' are four-receiver less-noisy chains outside every known sufficient class.

Family (binary input X, all receivers binary-input symmetric):
  Y1 = EBSC(e, r): with prob 1-e the output is (flag 0, X); with prob e it is (flag 1, X xor Bern(r)).
  Y2 = BEC(e),  Y3 = BSC(p3),  Y4 = BSC(p4).
  E : e = 7/20,  r = 1/3,   p3 = 1/10, p4 = 21/200.
  E': e = 16/25, r = 12/25, p3 = 1/5,  p4 = 119/500.
BSC-mixture measures (u = (1-2*crossover)^2, nu = u * law of u):
  nu1 = (1-e) delta_1 + e c_r delta_{c_r},  nu2 = (1-e) delta_1,  nu3 = c3 delta_{c3},  nu4 = c4 delta_{c4}.

Non-interleavability (attempt 2026-12-08, Claim 3): if V1, V3 interleave, then
  m + 2 int (G3 - m(1-tau))^+ <= E_{V1}[d^2] <= E_{Y1}[d^2] = (1-e) + e c_r,
and the left side is >= L(tau0, lam, kap) = m(1-tau0)^2 + lam c4 - kap kappa3 + inf_d F(d)
(weak duality of the 2026-12-01 interleavability attempt, Claim 2), with
  F(d) = A_{tau0}(d) - lam d^2 + kap d^2/(1-d^2).
We exhibit small rationals with F >= 0 on [0,1) (exact Bernstein check) and L > (1-e) + e c_r.
Everything below is decided in fractions.Fraction.
"""
import sys, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "bec-bsc-interleave"))
from certify_chains import poly_add, poly_mul, positive_on  # exact Bernstein tools

def certify(e, r, p3, p4, tau0, lam, kap):
  c_r, c3, c4 = (1 - 2 * r) ** 2, (1 - 2 * p3) ** 2, (1 - 2 * p4) ** 2
  m, kappa3 = 1 - e, c3 / (1 - c3)

  checks = {}
  # --- less-noisy chain
  checks["Y1 >= Y2: BEC(e) is Y1 with the flag-1 outputs erased (degraded => less noisy)"] = True
  checks["Y2 >= Y3: BEC(e) >= BSC(p3) iff e <= 4 p3 (1-p3)"] = e <= 4 * p3 * (1 - p3)
  checks["Y3 >= Y4: BSC(p3) degraded to BSC(p4) iff p3 <= p4 < 1/2"] = p3 <= p4 < Fr(1, 2)
  # --- nothing trivial
  checks["middle pair not degraded: e > 2 p3"] = e > 2 * p3
  checks["Y3 not degraded from Y1 (G-test at tau=1-2r: G3 > G1)"] = (
      (1 - 2 * p3 - (1 - 2 * r)) > m * (2 * r))
  checks["Y4 not degraded from Y2: e > 2 p4"] = e > 2 * p4
  checks["case (b) fails: e r > p3"] = e * r > p3
  # --- non-interleavability certificate
  P = poly_add(poly_mul([-tau0 ** 2, 2 * tau0, -lam], [Fr(1), Fr(0), Fr(-1)]), [Fr(0), Fr(0), kap])
  ok_hi, leaves = positive_on(P, tau0, Fr(1))
  # P(1) = kap > 0 and P > 0 on [tau0,1] gives F = P/(1-d^2) >= 0 on [tau0,1)
  checks["F >= 0 on [0,tau0]: 0 <= lam <= 1, kap >= 0"] = 0 <= lam <= 1 and kap >= 0
  checks["F >= 0 on [tau0,1): quartic P > 0 on [tau0,1] (exact Bernstein, %d leaves)" % leaves] = ok_hi
  L = m * (1 - tau0) ** 2 + lam * c4 - kap * kappa3
  EY1 = m + e * c_r
  checks["L > E_{Y1}[d^2] = (1-e) + e c_r   (=> NOT interleavable)"] = L > EY1
  # --- exact zero-oscillation certificates fail in the open cone (measure domination, 2026-12-06 Claim 3)
  checks["top: lam1 nu1 - lam2 nu2 has atom (lam1-lam2)(1-e) < 0 at u=1 whenever lam2 > lam1"] = m > 0
  checks["top reversed: lam2 nu2 - lam1 nu1 has atom -lam1 e c_r < 0 at u=c_r < 1"] = e * c_r > 0 and c_r < 1
  checks["middle: nu2, nu3 atoms at distinct points 1 != c3"] = c3 != 1
  checks["bottom: nu3, nu4 atoms at distinct points c3 != c4"] = c3 != c4

  for k, v in checks.items():
      print("[%s] %s" % ("ok" if v else "FAIL", k))
  print("L = %s = %.9f ;  E_Y1[d^2] = %s = %.9f ; margin = %.6f" % (L, float(L), EY1, float(EY1), float(L - EY1)))
  print("ALL CHECKS PASS:", all(checks.values()))
  return all(checks.values())


if __name__ == "__main__":
    print("=== chain E  = (EBSC(7/20,1/3), BEC(7/20), BSC(1/10), BSC(21/200)) ===")
    a = certify(Fr(7, 20), Fr(1, 3), Fr(1, 10), Fr(21, 200), Fr(2, 5), Fr(22, 25), Fr(47, 1000))
    print()
    print("=== chain E' = (EBSC(16/25,12/25), BEC(16/25), BSC(1/5), BSC(119/500)) ===")
    b = certify(Fr(16, 25), Fr(12, 25), Fr(1, 5), Fr(119, 500), Fr(55, 408), Fr(474, 973), Fr(62, 871))
    print("\nBOTH CERTIFIED:", a and b)
