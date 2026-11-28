"""Independent re-implementation (claude-opus-5-5) of a certified LOWER bound on
Phi_M^{(m,r)}(g) = g * mmse(X_{m,r}, g), X_{m,r} = sum_{j<m} (M-1) M^j A_j + sum_{l<=r} (M-1) M^{-l} B_l + M^{-r}/2.

Method: mmse = int f, f = p_Y * Var(X|Y) >= 0.  Integrate over [lo, hi] = [s*xmin - L, s*xmax + L]
(no symmetry trick), cells of width h; on each cell int f >= h f(mid) + (h^3/24) inf_cell f'',
with f'' = p [ (Zb^2 + g k2 - 1) k2 + 2 s Zb k3 + g k4 ], Zb = s mu - y (posterior cumulants k_i),
evaluated in mpmath.iv over the whole cell.  Cells with negative lower bound are dropped (f >= 0),
tails dropped.  Weights are exp(-(y - s x_i)^2/2 + c) with c = the cell's float shift; no truncation.

Soundness: Phi_M(g) >= Phi_M^{(m,r)}(g) by the genie bounds (reveal coarse digits and the fine
tail), and overline{D}(C_M) >= Phi_M^{(m,r)}(g) for every g > 0 directly from the genie bound
applied at g * M^{2k}, k >= m.  Non-existence of D(C_M) needs only overline{D}(C_M) > d_R(C_M):
if underline{D} = overline{D}, Wu-Verdu (2011) Thm 8 forces both to equal d_R.

usage: claude_iv_lower_bound.py M m r g_num g_den h_den L dps

Recorded output (claude-opus-5-5, 2026-11-28, mpmath 1.4.1, single core):
  4 1 2 1 1 20 8 20      -> Phi_4^{(1,2)}(1) >= 0.53619431986088   (> 1/2 = d_R(C_4); 0.2 s)
  4 2 2 1 1 40 8 20      -> Phi_4^{(2,2)}(1) >= 0.53656999350050   (1.4 s)
  3 2 5 11412365 10000000 70 6 18 -> Phi_3^{(2,5)}(1.1412365) >= 0.64085812808602  (12 s;
      the paper's own certificate gives 0.640861973342 for the same quantity; float value
      0.6408686754)
"""
import math, sys, time
from fractions import Fraction
from mpmath import iv

def lower_bound(M, m, r, g_num, g_den, h_den, L, dps):
    iv.dps = dps
    den = 2 * M ** r
    up = [0]
    for j in range(m):
        up = up + [u + (M - 1) * M ** j * den for u in up]
    dn = [1]
    for l in range(1, r + 1):
        dn = dn + [d + 2 * (M - 1) * M ** (r - l) for d in dn]
    nums = sorted(u + d for u in up for d in dn)
    N = len(nums)
    a = [iv.mpf(k) / den for k in nums]
    g = iv.mpf(g_num) / g_den
    s = iv.sqrt(g)
    xs = [s * ai for ai in a]
    xf = [float(x.mid) for x in xs]
    h = iv.mpf(1) / h_den
    y0 = math.floor((xf[0] - L) * h_den)          # start on the h-grid (exact rationals)
    y1 = math.ceil((xf[-1] + L) * h_den)
    c0 = 1 / (iv.sqrt(2 * iv.pi) * N)
    tot = iv.mpf(0)
    for k in range(y0, y1):
        ylo = iv.mpf(k) / h_den
        yhi = iv.mpf(k + 1) / h_den
        yc = (iv.mpf(2 * k + 1)) / (2 * h_den)
        yI = iv.mpf([ylo.a, yhi.b])
        ycf = (k + 0.5) / h_den
        shift = iv.mpf(min(0.5 * (ycf - x) ** 2 for x in xf))
        def moments(y):
            w = [iv.exp(shift - (y - x) ** 2 / 2) for x in xs]
            S = sum(w)
            mu = sum(wi * ai for wi, ai in zip(w, a)) / S
            d = [ai - mu for ai in a]
            k2 = sum(wi * di ** 2 for wi, di in zip(w, d)) / S
            return w, S, mu, d, k2
        _, Sc, _, _, k2c = moments(yc)
        fc = c0 * iv.exp(-shift) * Sc * k2c
        w, S, mu, d, k2 = moments(yI)
        k3 = sum(wi * di ** 3 for wi, di in zip(w, d)) / S
        k4 = sum(wi * di ** 4 for wi, di in zip(w, d)) / S - 3 * k2 ** 2
        p = c0 * iv.exp(-shift) * S
        Zb = s * mu - yI
        fpp = p * ((Zb ** 2 + g * k2 - 1) * k2 + 2 * s * Zb * k3 + g * k4)
        cell = h * fc + h ** 3 / 24 * fpp
        if cell.a > 0:
            tot += iv.mpf(cell.a)
    return (g * tot).a

if __name__ == "__main__":
    M, m, r, gn, gd, hd, L, dps = (int(v) for v in sys.argv[1:9])
    t = time.time()
    lb = lower_bound(M, m, r, gn, gd, hd, L, dps)
    print(f"M={M} m={m} r={r} g={gn}/{gd} h=1/{hd} L={L}: certified Phi^(m,r) >= {lb}  ({time.time()-t:.1f}s)", flush=True)
