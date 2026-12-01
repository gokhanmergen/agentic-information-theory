"""Forney n-letter bound (BLS 2014 eq. (10)) for P uniform on the middle layer of {1,2}^n,
a Sperner code for the cyclic triangle, compared with C(B_eps) (binary sub-channel).
Float evaluation only (used for the dead-end D4, not as a certificate)."""
import itertools, math
import numpy as np
from c0u_core import typewriter, power, lm_float, forney_float
from lm_opt import dense, optimise
from fractions import Fraction as F

def forney_uniform(A, eps, n):
    # outputs of x: each coordinate stays (1-eps) or moves +1 (eps)
    from collections import defaultdict
    R = defaultdict(float); cnt = defaultdict(int)
    Aset = A
    for a in Aset:
        for mv in itertools.product((0, 1), repeat=n):
            y = tuple((ai + m) % 3 for ai, m in zip(a, mv))
            k = sum(mv)
            R[y] += (eps ** k) * ((1 - eps) ** (n - k)) / len(A)
    for y in R:
        # inputs that reach y: x with y_i - x_i in {0,1}
        c = 0
        for a in Aset:
            if all((yi - ai) % 3 in (0, 1) for yi, ai in zip(y, a)):
                c += 1
        cnt[y] = c
    return sum(R[y] * math.log2(len(A) / cnt[y]) for y in R) / n

for eps in [0.01, 0.05, 0.1]:
    xs, ys, rows = power(typewriter(3, F(eps).limit_denominator(1000)), 1)
    cb = optimise(dense(rows, 3), 1, restarts=10)[0]
    out = []
    for n in range(2, 11):
        A = [a for a in itertools.product((1, 2), repeat=n) if a.count(2) == n // 2]
        out.append((n, round(forney_uniform(A, eps, n), 4)))
    print(f'eps={eps}: C(B_eps)~{cb:.4f}  middle-layer Forney:', out)
