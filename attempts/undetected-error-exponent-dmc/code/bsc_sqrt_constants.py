"""Constants of the zero-rate sqrt(R) term for E_u(BSC_p, R) (bits).

Compares, for p in a grid:
  note_lo = c_p of the 2026-12-06 Note/attempt (explicit converse constant),
            c_p = L_e p(1-p) sqrt(ln2/2) / (768 ln2);
  note_hi = C_p of the Note, C_p = 1 + (3-2p) L_e sqrt(ln2)/ln2;
  new_lo  = L sqrt(2 p(1-p) ln2)   (liminf constant, Theorem A converse, 2026-12-07 attempt);
  new_hi  = L sqrt(ln2/2)          (limsup constant, Theorem A achievability / Telatar);
and checks numerically that the exact achievable deficit
  L (1/2 - delta_GV(R)) + R,  delta_GV(R) = h^{-1}(1-R),
divided by sqrt(R) tends to new_hi and stays below new_hi + sqrt(R) for all R on a grid.
Pure Python, deterministic; bisection to machine precision.
"""
from math import log, log2, sqrt

def h(x):
    return 0.0 if x in (0.0, 1.0) else -x*log2(x) - (1-x)*log2(1-x)

def hinv(y):
    lo, hi = 0.0, 0.5
    for _ in range(200):
        mid = (lo+hi)/2
        if h(mid) < y: lo = mid
        else: hi = mid
    return (lo+hi)/2

def consts(p):
    L = log2((1-p)/p); Le = log((1-p)/p)
    note_lo = Le*p*(1-p)*sqrt(log(2)/2)/(768*log(2))
    note_hi = 1 + (3-2*p)*Le*sqrt(log(2))/log(2)
    new_lo = L*sqrt(2*p*(1-p)*log(2))
    new_hi = L*sqrt(log(2)/2)
    return L, note_lo, note_hi, new_lo, new_hi

def main():
    print(f"{'p':>6} {'note c_p':>10} {'note C_p':>9} {'new lo':>8} {'new hi':>8} "
          f"{'note ratio':>10} {'new ratio':>9}")
    for p in (0.01, 0.05, 0.1, 0.2, 0.3, 0.4, 0.45, 0.49):
        L, a, b, c, d = consts(p)
        assert c < d and abs(d/c - 1/(2*sqrt(p*(1-p)))) < 1e-12
        print(f"{p:6.2f} {a:10.3e} {b:9.3f} {c:8.4f} {d:8.4f} {b/a:10.3e} {d/c:9.4f}")
    p = 0.1
    L, _, _, _, d = consts(p)
    print(f"\nBSC({p}): exact achievable deficit / sqrt(R) vs limit {d:.6f}")
    for k in range(2, 17):
        R = 10.0**(-k/2)
        dgv = hinv(1-R)
        if dgv <= p:
            continue
        defi = L*(0.5-dgv) + R
        assert defi <= d*sqrt(R) + R + 1e-12      # non-asymptotic Pinsker form
        print(f"  R={R:9.2e}  deficit/sqrt(R)={defi/sqrt(R):.6f}")

if __name__ == "__main__":
    main()
