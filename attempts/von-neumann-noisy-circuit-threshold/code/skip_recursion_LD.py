"""Exact evaluation of the finite recursion L_D in 2026-12-03-codex-scheduled.md (von-neumann-noisy-circuit-threshold):
states (d, e), 1 <= d <= D, 0 <= e < d, starting ratio R = 1 at every state.
  peel:      R <- 1 + R/s_e  (s_0 = 5/6, s_e = 1/3 for e > 0); record R as terminal; continue at (d, e') for e < e' < d;
  blocking:  (d, e) -> (e, e') for 0 <= e' < e, R unchanged.
L_D = max(4, max terminal).  Then eta_0 = (1 - 2*16429/78125)^2, eta_D = 1/3 + min(eta_0 - 1/3, 1/(9 L_D)),
delta_D = (1 - sqrt(eta_D))/2.  Checks the file's L_3 = 784/25, 3 eta_0 - 1 < 9/1250, and delta_D = 16429/78125 for
D <= 3; reports delta_D for larger D (exact rationals for L_D and eta_D; delta_D in 30-digit decimals)."""
from fractions import Fraction as Fr
from functools import lru_cache
import mpmath as mp
mp.mp.dps = 30
s = lambda e: Fr(5, 6) if e == 0 else Fr(1, 3)
def L(D):
    # best terminal reachable from (d,e) with ratio R; monotone increasing in R, so explore exactly
    @lru_cache(maxsize=None)
    def best(d, e, R):
        R2 = 1 + R/s(e); out = R2
        for e2 in range(e+1, d): out = max(out, best(d, e2, R2))
        for e2 in range(0, e): out = max(out, best(e, e2, R))
        return out
    return max(Fr(4), max(best(d, e, Fr(1)) for d in range(1, D+1) for e in range(d)))
eta0 = (1 - 2*Fr(16429, 78125))**2
print(f"eta_0 = {eta0} ; 3 eta_0 - 1 = {float(3*eta0-1):.6e} < 9/1250 = {9/1250}: {3*eta0 - 1 < Fr(9, 1250)}")
dES = (1 - 1/mp.sqrt(3))/2
for D in range(1, 11):
    LD = L(D); etaD = Fr(1, 3) + min(eta0 - Fr(1, 3), 1/(9*LD)); dD = (1 - mp.sqrt(mp.mpf(etaD.numerator)/etaD.denominator))/2
    print(f"D={D:2d}: L_D = {LD} (= {float(LD):.4f});  (3 eta_0 - 1) L_D = {float((3*eta0-1)*LD):.5f};  delta_D = {mp.nstr(dD, 12)};  delta_ES - delta_D = {mp.nstr(dES - dD, 4)}")
print(f"16429/78125 = {16429/78125:.10f};  delta_ES = {mp.nstr(dES, 12)}")
