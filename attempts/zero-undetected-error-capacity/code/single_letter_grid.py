"""Float grid check (NOT a certificate) of the single-letter LM rate of T_eps.
For P on {0,1,2}, feasible Q move mass b_y = eps P(y) + c from y to y+1 (one free c),
so LM1(P) = H(PW) - max_c sum_y P(y) h(b_y / P(y)); the inner problem is concave in c."""
import numpy as np
def h(t):
    t = np.clip(t, 1e-300, 1 - 1e-16)
    return -(t*np.log2(t) + (1-t)*np.log2(1-t))
def lm1_grid(eps, N=600):
    a, b = np.meshgrid(np.arange(N+1)/N, np.arange(N+1)/N)
    m = a + b <= 1 + 1e-12
    P = np.stack([a[m], b[m], np.clip(1-a[m]-b[m], 0, 1)], 1)
    R = (1-eps)*P + eps*np.roll(P, 1, axis=1)
    HR = -np.sum(np.where(R > 0, R*np.log2(np.where(R > 0, R, 1)), 0), 1)
    lo = np.max(-eps*P, 1); hi = np.min((1-eps)*P, 1)
    def g(c):
        bb = eps*P + c[:, None]
        with np.errstate(all='ignore'):
            t = np.where(P > 0, bb/np.where(P > 0, P, 1), 0)
        return np.sum(np.where(P > 0, P*h(t), 0), 1)
    for _ in range(80):
        c1 = lo + (hi-lo)*0.382; c2 = lo + (hi-lo)*0.618
        f1, f2 = g(c1), g(c2)
        lo = np.where(f1 < f2, c1, lo); hi = np.where(f1 < f2, hi, c2)
    v = HR - g((lo+hi)/2)
    i = np.argmax(v)
    return v[i], P[i]
for eps in [0.01, 0.1, 0.15, 0.2, 0.25, 0.3, 0.35, 0.4, 0.45]:
    v, P = lm1_grid(eps)
    print(f'eps={eps:.2f}  grid max LM1 = {v:.7f} at P = {np.round(P, 4)}')
