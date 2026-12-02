"""Why the erasure-agreement step must condition on the TRUE (U3^n, E) sub-block counts.

For a block of n*w positions where U3 ~ uniform on the type class with fraction q of ones,
and a FIXED erasure set with erased fraction e, two independent uniform U3, hatU3 agree on
the non-erased positions with probability sum_v P(v)^2, whose exponent per n is
    w * max_x [ (1-e) h(x) + 2 e h(y) - 2 h(q) ],   (1-e) x + e y = q,
(x = ones-fraction on unerased part, y = on erased part).  The bound used in Claim 1,
Event 3b, is the Shannon exponent  -w (1-e) h(q)  (attained at x = y = q).  The excess
Delta >= 0 is what one would lose if only per-(u1,u2)-block erasure COUNTS were fixed and
U3 were left uniform.  Conditioning instead on the joint type of the TRUE (U3^n, E)
(an event of probability 1 - e^{-Omega(n)} under the true law, independent of hat s3 and
therefore outside the union bound) gives the Shannon exponent with no excess.
"""
from math import log2

import numpy as np

e = 1 / 16
# (u1,u2) blocks of P*: weight, q = P(U3=1 | block)
blocks = [(4 / 20, 1 / 4), (9 / 20, 2 / 3), (6 / 20, 0.0), (1 / 20, 0.0)]


def h(t):
    t = np.clip(t, 1e-300, 1 - 1e-16)
    return -(t * np.log2(t) + (1 - t) * np.log2(1 - t))


tot_shannon = tot_renyi = 0.0
for w, q in blocks:
    if q in (0.0, 1.0):
        continue
    xs = np.linspace(max(0, (q - e) / (1 - e)), min(1, q / (1 - e)), 2_000_001)
    ys = (q - (1 - e) * xs) / e
    f = (1 - e) * h(xs) + 2 * e * h(ys) - 2 * h(q)
    i = int(np.argmax(f))
    sh = -(1 - e) * float(h(q))
    print(f"block w={w:.3f} q={q:.4f}: Shannon exp {w*sh:+.6f}, uniform-collision exp "
          f"{w*f[i]:+.6f} at x={xs[i]:.4f}, y={ys[i]:.4f}; excess {w*(f[i]-sh):.6f}")
    tot_shannon += w * sh
    tot_renyi += w * f[i]
print(f"total: -L2 = {tot_shannon:.6f}, uniform-collision exponent = {tot_renyi:.6f}, "
      f"excess Delta = {tot_renyi - tot_shannon:.6f} bits")
