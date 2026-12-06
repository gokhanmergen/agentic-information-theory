"""Zero-rate behaviour of the BSC undetected-error exponent (bits).

Evaluates, for BSC(p):
  ach(R)  = delta*D(p+eta||1-p) - R, delta = h^{-1}(1-R) (GV), eta solving
            delta*D(p+eta||p) = R  (Claim 1 of the 2026-12-06 claude-opus-5-5 attempt;
            the theorem uses delta, eta strictly inside, the value is the limit);
  explicit(R) = J/2 - C_p*sqrt(R) - R, C_p = J*sqrt(ln2/2) + L*sqrt(2 ln2)
            (explicit form of Claim 1, valid when p + 1.01*sqrt(2R ln2) < 1/2, R<=0.2);
  lp(R)   = J*(1/2 - sqrt(u(1-u))), u = h^{-1}(R)  (first-LP converse,
            2026-12-02-codex-scheduled.md Claim 3);
  sl(R)   = (J/2)(1 - R/C)  (straight-line converse).
Checks ach <= min(lp, sl) on a grid and prints deficits from J/2 with
log-log slopes.  Pure Python, deterministic; bisection to 1e-15.
"""
from math import log, log2, sqrt

def h(x):
    return 0.0 if x in (0.0, 1.0) else -x*log2(x) - (1-x)*log2(1-x)

def D(a, b):
    t = 0.0
    if a > 0: t += a*log2(a/b)
    if a < 1: t += (1-a)*log2((1-a)/(1-b))
    return t

def hinv(y):  # lower branch inverse of h on [0,1/2]
    lo, hi = 0.0, 0.5
    for _ in range(200):
        mid = (lo+hi)/2
        if h(mid) < y: lo = mid
        else: hi = mid
    return (lo+hi)/2

def ach(p, R):
    d = hinv(1-R)
    lo, hi = 0.0, 0.5-p          # D(p+eta||p) increasing in eta
    if d*D(0.5, p) <= R:
        return None
    for _ in range(200):
        mid = (lo+hi)/2
        if d*D(p+mid, p) < R: lo = mid
        else: hi = mid
    eta = hi
    return d*D(p+eta, 1-p) - R

def main(p=0.1):
    L = log2((1-p)/p); J = (1-2*p)*L; C = 1-h(p)
    Cp = J*sqrt(log(2)/2) + L*sqrt(2*log(2))
    print(f"p={p}  J/2={J/2:.6f} bits  C={C:.6f}  C_p={Cp:.6f}")
    print(f"{'R':>9} {'ach':>9} {'explicit':>9} {'lp':>9} {'sl':>9} "
          f"{'J/2-ach':>9} {'J/2-lp':>9}")
    rows = []
    for k in range(2, 13):
        R = 10.0**(-k/2)
        a = ach(p, R); u = hinv(R)
        lp = J*(0.5 - sqrt(u*(1-u))); sl = J/2*(1-R/C)
        ex = J/2 - Cp*sqrt(R) - R
        assert a is not None and a <= min(lp, sl) + 1e-12
        assert ex <= a + 1e-12
        rows.append((R, J/2-a, J/2-lp))
        print(f"{R:9.2e} {a:9.6f} {ex:9.6f} {lp:9.6f} {sl:9.6f} "
              f"{J/2-a:9.2e} {J/2-lp:9.2e}")
    print("local log-log slopes of the deficits (ach, lp):")
    for (R1, a1, l1), (R2, a2, l2) in zip(rows, rows[1:]):
        print(f"  R in [{R2:.1e},{R1:.1e}]: {log(a1/a2)/log(R1/R2):.4f} "
              f"{log(l1/l2)/log(R1/R2):.4f}")
    # consistency of ach with both converses on a coarse grid of all rates
    bad = 0
    for i in range(1, 400):
        R = C*i/400
        a = ach(p, R)
        if a is None or a <= 0: continue
        u = hinv(R)
        if a > min(J*(0.5-sqrt(u*(1-u))), J/2*(1-R/C)) + 1e-12: bad += 1
    print("grid violations of ach <= converses:", bad)

if __name__ == "__main__":
    main(0.1)
