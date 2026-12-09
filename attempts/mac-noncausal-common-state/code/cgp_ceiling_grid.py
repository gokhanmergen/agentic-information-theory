"""Numerical evaluation of sup Phi for the fair binary switch (attempt 2026-12-08, claude-opus-5-5).

Phi(sigma, alpha, beta, e0, e1) = K + (H(Y) - H(S))/2  (the I(V1;V2) term is dropped, which can only
increase Phi), where S ~ Bern(sigma), Y | S=0 ~ Bern(alpha) (= V1), Y | S=1 ~ Bern(beta) (= V2),
pi_{sy} = P(S=s, Y=y), and K = P(V1=V2, S ambiguous) part of H(S | V1, V2, Y):
  K = phi(pi_00 * t0, pi_10 * t1) + phi(pi_01 * (1-t0), pi_11 * (1-t1)),
  t0 = P(V2=0 | S=0), t1 = P(V1=0 | S=1), phi(A,B) = (A+B) h(A/(A+B)).
Grid: sigma, alpha, beta on an N-point grid of [0,1]; (t0,t1) on an M-point grid of [0,1]^2.
This is NOT a rigorous certificate (no interval arithmetic); it is reproducible evidence.
"""
import numpy as np, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 61
M = int(sys.argv[2]) if len(sys.argv) > 2 else 41
def xl(p): return np.where(p > 0, p * np.log2(np.where(p > 0, p, 1.0)), 0.0)
def phi(A, B): return xl(A + B) - xl(A) - xl(B)
def hb(p): return -xl(p) - xl(1 - p)
g = np.linspace(0, 1, N); t = np.linspace(0, 1, M)
T0, T1 = np.meshgrid(t, t, indexing='ij'); T0 = T0.ravel(); T1 = T1.ravel()
best = (-1, None)
for s in g:
    for a in g:
        p00, p01 = (1 - s) * (1 - a), (1 - s) * a
        b = g[:, None]
        p10, p11 = s * (1 - b), s * b
        K = phi(p00 * T0, p10 * T1) + phi(p01 * (1 - T0), p11 * (1 - T1))
        val = K.max(axis=1) + (hb(p01 + p11[:, 0]) - hb(s)) / 2
        i = int(val.argmax())
        if val[i] > best[0]:
            best = (float(val[i]), (float(s), float(a), float(g[i])))
print("grid N=%d M=%d  max Phi = %.9f at (sigma,alpha,beta)=%s" % (N, M, best[0], best[1]))
print("log2(golden ratio)      = %.9f" % np.log2((1 + 5 ** .5) / 2))
