"""Rigorous comparison of the multi-pass single-outer-code radius P(R) with the
Blokh-Zyablov (BZ) trade-off.  Attempt file:
attempts/explicit-list-decodable-binary/2026-12-08-claude-opus-5-5-multipass-vs-bz.md

  P(R)      = int_0^{u(R)} (1 - R/c(t)) dt,  c(t) = 1 - h(t),  u = c^{-1}
  R_BZ(rho) = c(rho) - rho * int_0^{c(rho)} dx / h^{-1}(1-x)     (GR 2009, eq. (3))
  R_P(rho)  = sup{R in (0,1) : P(R) > rho}

All quantities are bounded with monotone Riemann sums; every evaluation of h
uses Decimal at 60 significant digits (Decimal.ln is correctly rounded) and is
widened by SLACK = 1e-40, which dominates all accumulated rounding (< 1e-50).
Monotonicity used:
  * 1 - R/c(t) is decreasing in t on [0,1/2)   -> right sums are lower bounds
  * 1/h^{-1}(1-x) is increasing in x on [0,1)   -> left sums are lower bounds,
                                                  right sums upper bounds
  * P is strictly decreasing in R, R_BZ strictly decreasing in rho,
    R_P is non-increasing in rho.
Certified statements (cell = [rho_i, rho_{i+1}]):
  (A) R_P(rho) > R_BZ(rho) on every cell of GRID_A: exhibit r with
      P(r) > rho_{i+1} (so R_P >= r on the cell) and R_BZ(rho_i) < r.
  (B) R_P(rho) < R_BZ(rho) on every cell of GRID_B: exhibit r with
      P(r) <= rho_i (so R_P(rho) <= r on the cell) and R_BZ(rho_{i+1}) > r.
Run: python3 multipass_vs_bz_certify.py   (about 5-10 minutes)
"""
from decimal import Decimal as D, getcontext
getcontext().prec = 60
SLACK = D("1e-40")
ONE, HALF = D(1), D("0.5")
LN2 = D(2).ln()

def h(t):
    if t <= 0:
        return D(0)
    if t >= HALF:
        return ONE
    return -(t * t.ln() + (ONE - t) * (ONE - t).ln()) / LN2

def h_up(t): return h(t) + SLACK
def h_lo(t): return h(t) - SLACK

def hinv_up(y, it=64):
    """t with h^{-1}(y) <= t (t in [0,1/2])."""
    if y >= ONE: return HALF
    lo, hi = D(0), HALF
    for _ in range(it):
        mid = (lo + hi) / 2
        if h_lo(mid) >= y: hi = mid
        else: lo = mid
    return hi

def hinv_lo(y, it=64):
    """t with h^{-1}(y) >= t."""
    if y <= 0: return D(0)
    lo, hi = D(0), HALF
    for _ in range(it):
        mid = (lo + hi) / 2
        if h_up(mid) <= y: lo = mid
        else: hi = mid
    return lo

def P_lower(R, M):
    T = hinv_lo(ONE - R)                    # c(T) >= R, so T <= u(R)
    s = D(0)
    for j in range(1, M + 1):
        t = T * j / M
        s += ONE - R / (ONE - h_up(t))      # <= true integrand at right end
    return s * T / M

def P_upper(R, M):
    T = hinv_up(ONE - R)                    # T >= u(R); integrand < 0 beyond u(R)
    s = D(0)
    for j in range(M):
        t = T * j / M
        v = ONE - R / (ONE - h_lo(t))       # >= true integrand at left end
        if v > 0: s += v
    return s * T / M

def RBZ_upper(rho, M):
    a_up, a_lo = ONE - h_lo(rho), ONE - h_up(rho)
    I = D(0)
    for j in range(M):
        x = a_lo * j / M
        I += ONE / hinv_up(ONE - x)
    return a_up - rho * I * a_lo / M

def RBZ_lower(rho, M):
    a_up, a_lo = ONE - h_lo(rho), ONE - h_up(rho)
    I = D(0)
    for j in range(1, M + 1):
        x = a_up * j / M
        I += ONE / hinv_lo(ONE - x)
    return a_lo - rho * I * a_up / M

def frange(a, b, step):
    out, x = [], D(a)
    while x < D(b):
        out.append(x); x += D(step)
    out.append(D(b)); return out

def P_float(R, M=4000):
    return float(P_lower(D(R), M))

def RP_float(rho):
    lo, hi = 1e-9, 1 - 1e-9
    for _ in range(40):
        mid = (lo + hi) / 2
        if P_float(mid, 300) > rho: lo = mid
        else: hi = mid
    return (lo + hi) / 2

MS = (400, 1600, 6400)
GRID_A = (frange("0.11", "0.1175", "0.0005")[:-1] + frange("0.1175", "0.15", "0.0025")[:-1]
          + frange("0.15", "0.40", "0.0125"))
GRID_B = (frange("0.01", "0.03", "0.005")[:-1] + frange("0.03", "0.0925", "0.0025")[:-1]
          + frange("0.0925", "0.10", "0.0005"))

def cell_A(a, b):
    """R_P > R_BZ on [a,b]: r with RBZ_upper(a) < r and P_lower(r) > b."""
    rp = RP_float(float(b))
    for M in MS:
        bz = RBZ_upper(a, M)
        r = (bz + D(repr(rp))) / 2
        if r > bz and P_lower(r, M) > b:
            return M, bz, r
    return None

def cell_B(a, b):
    """R_P < R_BZ on [a,b]: r with P_upper(r) <= a and RBZ_lower(b) > r."""
    rp = RP_float(float(a))
    for M in MS:
        bz = RBZ_lower(b, M)
        r = (bz + D(repr(rp))) / 2
        if r < bz and P_upper(r, M) <= a:
            return M, bz, r
    return None

if __name__ == "__main__":
    ok = True
    for name, grid, fn in (("(A) R_P > R_BZ", GRID_A, cell_A), ("(B) R_P < R_BZ", GRID_B, cell_B)):
        print(name, "on", grid[0], "..", grid[-1])
        for a, b in zip(grid, grid[1:]):
            res = fn(a, b)
            ok &= res is not None
            if res:
                M, bz, r = res
                print(f"  [{a},{b}] M={M} BZ-bound={float(bz):.6f} r={float(r):.6f} OK", flush=True)
            else:
                print(f"  [{a},{b}] FAIL", flush=True)
    print("ALL CERTIFIED" if ok else "SOME CELL FAILED")
