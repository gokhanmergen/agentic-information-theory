#!/usr/bin/env python3
"""Rigorous (mpmath.iv) evaluation of Shannon's n-th derived-channel inner bound for the BMC
at an explicit behavioural policy with rational entries.
Policy file: JSON {"n": n, "den": DEN, "num": [ints]} ; P(X_t = 1 | own local history h) =
num[off[t] + h]/DEN, where h is the base-3 index of the user's local observations
o_s = 0 (x_s = 0), 1 (x_s = 1, y_s = 0), 2 (x_s = 1, y_s = 1), s < t, oldest digit first,
off[t] = (3^t - 1)/2.  Both users use the same table (symmetric scheme).
Output: certified enclosures of
  R1 = (1/n) sum_t E[ X2_t h(P(X1_t = 1 | X2^{t-1}, Y^{t-1})) ]  = (1/n) I(S1; Y^n | S2),
  R2 = (1/n) sum_t E[ X1_t h(P(X2_t = 1 | X1^{t-1}, Y^{t-1})) ]  = (1/n) I(S2; Y^n | S1).
Usage: cert_derived.py policy.json"""
import sys, json, time
from mpmath import iv, mp
iv.prec = 100
L2 = iv.log(2)
def hpt(x):  # x: mpf point in [0,1]
    if x <= 0 or x >= 1: return iv.mpf(0)
    X = iv.mpf(x); return -(X*iv.log(X) + (1-X)*iv.log(1-X))/L2
def lo(x): return mp.mpf(x._mpi_[0])          # exact lower endpoint as an mpf
def hi(x): return mp.mpf(x._mpi_[1])          # exact upper endpoint as an mpf
def h_lower(A):  # rigorous lower bound (exact mpf) of h over the interval A clipped to [0,1]
    l = min(max(lo(A), 0), 1); u = max(min(hi(A), 1), 0)
    return min(lo(hpt(l)), lo(hpt(u)))        # h concave on [0,1] -> min at an endpoint
def main():
    P = json.load(open(sys.argv[1])); n, den, num = P["n"], P["den"], P["num"]
    off = [(3**t - 1)//2 for t in range(n + 1)]
    assert len(num) == off[n] and all(0 <= v <= den for v in num)
    pol = [iv.mpf(v)/den for v in num]
    t0 = time.time()
    # level t: list of (prob interval, h1, h2)
    level = [(iv.mpf(1), 0, 0)]
    Rlo = [iv.mpf(0), iv.mpf(0)]
    for t in range(n):
        # class sums for user-2 view (h2) and user-1 view (h1)
        for side in (0, 1):
            D, N, Q = {}, {}, {}
            for pr, h1, h2 in level:
                a, b = pol[off[t] + h1], pol[off[t] + h2]
                key, mine, other = (h2, a, b) if side == 0 else (h1, b, a)
                D[key] = D.get(key, 0) + pr; N[key] = N.get(key, 0) + pr*mine; Q[key] = Q.get(key, 0) + pr*other
            for key in D:
                A = N[key]/D[key]
                Rlo[side] += iv.mpf(max(lo(Q[key]), 0)) * iv.mpf(h_lower(A))   # both factors >= 0: lower ends
        if t == n - 1: break
        new = []
        for pr, h1, h2 in level:
            a, b = pol[off[t] + h1], pol[off[t] + h2]
            for x1 in (0, 1):
                fa = a if x1 else 1 - a
                if fa.b <= 0: continue
                for x2 in (0, 1):
                    fb = b if x2 else 1 - b
                    if fb.b <= 0: continue
                    o1 = 0 if x1 == 0 else (1 if x2 == 0 else 2); o2 = 0 if x2 == 0 else (1 if x1 == 0 else 2)
                    new.append((pr*fa*fb, 3*h1 + o1, 3*h2 + o2))
        level = new
    R1, R2 = lo(Rlo[0]/n), lo(Rlo[1]/n)
    print(f"n={n}: certified lower bounds  R1 >= {mp.nstr(R1, 12)}  R2 >= {mp.nstr(R2, 12)}  "
          f"symmetric (R1+R2)/2 >= {mp.nstr(lo((iv.mpf(R1)+iv.mpf(R2))/2), 12)}   [{time.time()-t0:.1f}s, {len(level)} paths at last level]")
if __name__ == "__main__":
    main()
