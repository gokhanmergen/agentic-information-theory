"""Independent check of Claim 1 of 2026-12-02-codex-open-quantum.md: for binary warden outputs the law of Z^n
depends only on the number k of ones, so the TV between the uniform-weight-w output and the product output
((1-q)Q0+qQ1)^n, q=w/n, is an exact 1-D sum.  w = c*sqrt(n).  Prints sqrt(n)*TV (should stay bounded)."""
import numpy as np
from scipy.stats import hypergeom, binom
Q0, Q1 = 0.3, 0.7          # P(Z=1 | x=0), P(Z=1 | x=1)
def tv(n, w):
    k = np.arange(n + 1)
    # constant weight: ones among active ~ Bin(w,Q1), among inactive ~ Bin(n-w,Q0); total k (convolution)
    pa = binom.pmf(np.arange(w + 1), w, Q1); pi = binom.pmf(np.arange(n - w + 1), n - w, Q0)
    pc = np.convolve(pa, pi)
    q = w / n; pp = binom.pmf(k, n, (1 - q) * Q0 + q * Q1)
    return 0.5 * np.abs(pc - pp).sum()   # TV of the count = TV of the exchangeable laws
for c in (1.0, 3.0):
    for n in (100, 400, 1600, 6400, 25600, 102400):
        w = int(round(c * np.sqrt(n)))
        t = tv(n, w)
        print(f"c={c} n={n:6d} w={w:4d}: TV={t:.3e}  sqrt(n)*TV={np.sqrt(n)*t:.4f}")
