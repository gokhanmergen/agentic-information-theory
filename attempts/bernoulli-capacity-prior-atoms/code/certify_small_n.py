#!/usr/bin/env python3
"""Rigorous (python-flint/Arb ball arithmetic) certificate that no prior supported on
{0, 1/2, 1} achieves C_n, for n = 5..8 (hence k_n >= 4 there, Claim 2 of the attempt).

  U3(n) := max_{x in {0,1/2,1}} D(Bin(n,x) || Qhat)  >=  C_n^{(0,1/2,1)}   (min-max duality for the
           3-input channel; Qhat = output law of any weights on {0,1/2,1}, here the float BA optimum)
  L4(n) := I(pihat_4) = sum_j w_j D(Bin(n,th_j)||Q_pihat)  <=  C_n   (pihat_4: float 4-atom prior,
           its atoms/weights converted EXACTLY to Arb balls, weights renormalised exactly)
If L4 > U3 rigorously, no prior on {0,1/2,1} is capacity-achieving.  All in nats.
"""
import numpy as np
from flint import arb, ctx
import kkt_continuation as kc
ctx.prec = 200

def binom_arb(n, x):
    x = arb(x)
    return [arb(int(__import__("math").comb(n, s))) * x**s * (1 - x)**(n - s) for s in range(n + 1)]

def D(P, Q):
    tot = arb(0)
    for p, q in zip(P, Q):
        if p == 0:          # exact zero (x in {0,1}); 0*log0 = 0
            continue
        tot += p * (p / q).log()
    return tot

def check(n):
    # 3-atom restricted optimum (float), then rigorous dual upper bound
    th3 = np.array([0.0, 0.5, 1.0]); w3 = kc.ba_weights(n, th3, iters=200000, tol=1e-15)
    W3 = [arb(float(v)) for v in w3]; s3 = sum(W3); W3 = [v / s3 for v in W3]
    P3 = [binom_arb(n, t) for t in (0, arb(1) / 2, 1)]
    Q3 = [sum(W3[j] * P3[j][s] for j in range(3)) for s in range(n + 1)]
    U3s = [D(P, Q3) for P in P3]
    # 4-atom continuation optimum (float), rigorous I
    th = np.array([0.0, 1.0]); w = np.array([0.5, 0.5])
    for m in range(1, n + 1):
        th, w, V, res, gap = kc.solve_n(m, th, w)
    assert len(th) == 4 or n > 8
    # use the best 4-atom symmetric configuration found; atoms are exact floats
    if len(th) != 4:
        return None
    W = [arb(float(v)) for v in w]; sW = sum(W); W = [v / sW for v in W]
    P4 = [binom_arb(n, float(t)) for t in th]
    Q4 = [sum(W[j] * P4[j][s] for j in range(4)) for s in range(n + 1)]
    L4 = sum(W[j] * D(P4[j], Q4) for j in range(4))
    ok = all(bool(L4 > u) for u in U3s)       # rigorous ball comparison
    return max(float(u.upper()) for u in U3s), float(L4.lower()), ok

for n in range(5, 9):
    U3, L4lo, ok = check(n)
    print(f"n={n}: upper bound on best {{0,1/2,1}} prior U3 <= {U3:.15f} nats; "
          f"4-atom prior I >= {L4lo:.15f} nats; margin {L4lo - U3:.3e}; certified (ball comparison): {ok}")
