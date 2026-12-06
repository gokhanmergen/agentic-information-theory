"""Exact minimum average error P*_f(n, M) of fixed-length feedback codes on BSC(p), by dynamic programming
over the histogram of messages by mismatch count (independent implementation of the idea in
2026-12-02-codex-cat-reliability.md, Claim 1).

State after t uses: c = (c_0, c_1, ...) with c_j = number of messages whose intended bits disagree with the
received bits in j positions (relative to the current minimum level, which is shifted to 0).  A step chooses,
per level j, how many of the c_j messages send 0; the received bit y moves the others one level up.
Success (times M) = sum over output sequences of max_m P(y^n|m); a message at level j (absolute) has
likelihood (1-p)^{n-j} p^j.  We track it in log-domain-free form via the ratio a = p/(1-p):
   S(c, r) = max over strategies of sum_{y^r} a^{(min absolute level at the end) - (current min level)}
and P_success = (1-p)^n * S(c0, n) / M with c0 = (M,).  Levels more than r above the minimum are dropped
(they can never be the final maximum; dropping them cannot change the value)."""
import sys, functools, itertools
from fractions import Fraction
def make(p):
    """E(c, r): minimal error mass (relative units: match x1, mismatch x a) over the remaining r uses,
    for messages at relative levels c (leader level 0).  All terms are positive: no cancellation."""
    a = p / (1 - p)
    @functools.lru_cache(maxsize=None)
    def E(c, r):
        if r == 0: return (c[0] - 1) + sum(cj * a ** j for j, cj in enumerate(c) if j >= 1)
        best = float("inf")
        for z in itertools.product(*[range(cj + 1) for cj in c]):
            if sum(z) * 2 > sum(c): continue          # swap symmetry of the output labels
            tot = 0.0
            for y in (0, 1):
                stay = z if y == 0 else tuple(cj - zj for cj, zj in zip(c, z))
                new = [0] * (len(c) + 1)
                for j in range(len(c)): new[j] += stay[j]; new[j + 1] += c[j] - stay[j]
                shift = 0
                while new[shift] == 0: shift += 1
                new = new[shift:]
                keep, drop = new[:r], new[r:]          # levels >= r above the leader can never win
                dropped = sum(cnt * a ** (r + i) for i, cnt in enumerate(drop)) * (1 + a) ** (r - 1)
                while keep and keep[-1] == 0: keep.pop()
                tot += (a ** shift) * (E(tuple(keep), r - 1) + dropped)
            best = min(best, tot)
        return best
    return E
def perr(p, n, M):
    return (1 - p) ** n * make(p)((M,), n) / M
if __name__ == "__main__":
    import math
    p = float(Fraction(sys.argv[1])) if len(sys.argv) > 1 else 0.1
    F3 = -math.log2(p ** (1/3) * (1-p) ** (2/3) + p ** (2/3) * (1-p) ** (1/3))
    a3 = (p / (1-p)) ** (1/3)
    print(f"p={p}: E_f(0+) = F3 = {F3:.6f}; MLM prefactor (1+a+1/a)/9 = {(1+a3+1/a3)/9:.6f}")
    for M in (3, 4, 5):
        for n in (6, 12, 18, 24, 30, 36, 42, 48):
            if M >= 5 and n > 30: break
            pe = perr(p, n, M)
            print(f"  M={M} n={n:3d}  P*={pe:.6e}  -log2(P*)/n={-math.log2(pe)/n:.5f}  P*/2^(-n F3)={pe / 2**(-n*F3):.5f}", flush=True)
