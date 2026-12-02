"""A nonlinear 'erasure-style XOR' feedback scheme for the symmetric Gaussian BC with feedback,
and its sum information per unit energy V/E (nats per unit energy).  Floating-point quadrature;
this is NUMERICAL EVIDENCE about one explicit family, not a proof of anything.

Scheme XOR(a, c, tk, tn), n = 3 channel uses, messages s1, s2 uniform on {-1,+1}:
    X1 = a s1,  X2 = a s2,
    X3 = c s1 s2 * 1{trigger},
    trigger = [s1 Y11 < tn] [s2 Y12 > tk] [s1 Y21 > tk] [s2 Y22 < tn]
  i.e. the transmitter (which sees both outputs and knows both messages) sends the XOR s1*s2
  exactly when receiver 1 is unsure of s1 but leans the right way on s2, and receiver 2 is unsure
  of s2 but leans the right way on s1 -- the Gaussian analogue of the erasure-BC XOR trick.
  tk = -inf / tn = +inf switch the corresponding condition off.
Energy  E = 2a^2 + c^2 * P(trigger),  P(trigger) = [Phi(tn - a) Q(tk - a)]^2.
Value   V = I(s1; Y11 Y12 Y13) + I(s2; Y21 Y22 Y23) = 2 I(s1; Y1^3)  (symmetry).
By Claim 2 of the attempt, a scheme with V/E > 1/2 would refute the Lean Statement.

I(s1; Y1^3) is computed by a midpoint rule on a 3-D grid (spacing h) using the symmetry
(s1, y) -> (-s1, -y11, y12, -y13).  Accuracy is checked by halving h (h = 0.1 vs 0.05 agree to ~1e-5 in V/E).
a is held fixed on a grid a >= 0.1 (as a -> 0 both V and E vanish and the quadrature ratio is
meaningless; the c = 0 value tends to 1/2 from below like 1/2 - O(a^2)).
Run: python xor_toy.py   (about 30-40 minutes)
"""
import numpy as np
from scipy.optimize import minimize
from scipy.stats import norm

INF = 50.0


def phi(x):
    return np.exp(-0.5 * x * x) / np.sqrt(2 * np.pi)


def mi_rx1(a, c, tk, tn, h=0.1, L=7.0):
    rho = norm.cdf(tn - a) * norm.sf(tk - a)       # P(rx2-side conditions | s), independent of y1
    u = np.arange(-a - L, a + L, h) + h / 2
    v = np.arange(-a - L, a + L, h) + h / 2
    w = np.arange(-c - L, c + L, h) + h / 2
    V, W = np.meshgrid(v, w, indexing="ij")
    total = 0.0
    for uu in u:
        dens = {}
        for s1 in (1, -1):
            acc = 0.0
            for s2 in (1, -1):
                pi = rho * (s2 * V > tk) * (s1 * uu < tn)
                acc = acc + 0.5 * phi(uu - a * s1) * phi(V - a * s2) * (pi * phi(W - c * s1 * s2) + (1 - pi) * phi(W))
            dens[s1] = acc
        p, m = dens[1], dens[-1]
        with np.errstate(divide="ignore", invalid="ignore"):
            term = np.where(p > 0, p * np.log(2 * p / (p + m)), 0.0)
        total += term.sum()
    return total * h ** 3


def ratio(params, h=0.1):
    a, c, tk, tn = params
    if a <= 0 or c < 0:
        return 0.0
    E = 2 * a * a + c * c * (norm.cdf(tn - a) * norm.sf(tk - a)) ** 2
    return 2 * mi_rx1(a, c, tk, tn, h) / E


def bpsk_ratio(a, h=0.05):
    # c = 0: V/E = I_BPSK(a^2)/a^2
    return ratio((a, 0.0, 0.0, INF), h=h)


def eta(a, c, tk, tn, h=0.1):
    """Incremental efficiency of the XOR slot: (V - V0)/(E - E0), V0, E0 = values at c = 0."""
    dE = c * c * (norm.cdf(tn - a) * norm.sf(tk - a)) ** 2
    if dE < 1e-6 * a * a:
        return None
    V = 2 * mi_rx1(a, c, tk, tn, h)
    return (V - V0_cached(a, h)) / dE


_V0 = {}


def V0_cached(a, h):
    if (a, h) not in _V0:
        _V0[(a, h)] = 2 * mi_rx1(a, 0.0, 0.0, INF, h)
    return _V0[(a, h)]


A_GRID = [0.1, 0.2, 0.3, 0.5, 0.75, 1.0, 1.5, 2.0]
STARTS = [(0.5, 0.0, INF), (1.0, 0.5, 0.5), (2.5, 1.0, 0.5), (4.0, 2.0, 0.0)]


def main():
    print("Baseline c=0 (two plain BPSK symbols): V0/E0 = I_BPSK(a^2)/a^2  (h=0.05)")
    for a in A_GRID:
        print(f"  a={a:5}: V0/E0 = {bpsk_ratio(a):.6f}")
    print("\nFor each fixed a: maximise over (c, tk, tn) [Nelder-Mead, 4 starts, <=100 iterations each, h=0.1]")
    print("  (i)  the incremental efficiency eta of the XOR slot,  (ii) the total V/E;")
    print("  maximisers re-evaluated at h=0.05.  A scheme in this family beats 1/2 only if eta > 1/2")
    print("  somewhere (since V0/E0 < 1/2 for every a > 0).")
    glob_eta, glob_ratio = 0.0, 0.0
    for a in A_GRID:
        best_e, best_r = (-1, None), (-1, None)
        for st in STARTS:
            def f_eta(x):
                c, tk, tn = x
                if c < 0.05 or c > 6:
                    return 1.0
                e = eta(a, c, tk, tn)
                return 1.0 if e is None else -e
            r1 = minimize(f_eta, st, method="Nelder-Mead", options=dict(xatol=1e-3, fatol=1e-6, maxiter=100))
            if -r1.fun > best_e[0]:
                best_e = (-r1.fun, r1.x)
            def f_r(x):
                c, tk, tn = x
                if c < 0 or c > 6:
                    return 1.0
                return -ratio((a, c, tk, tn))
            r2 = minimize(f_r, st, method="Nelder-Mead", options=dict(xatol=1e-3, fatol=1e-7, maxiter=100))
            if -r2.fun > best_r[0]:
                best_r = (-r2.fun, r2.x)
        xe, xr = best_e[1], best_r[1]
        e05 = eta(a, *xe, h=0.05)
        r05 = ratio((a, *xr), h=0.05)
        glob_eta = max(glob_eta, e05); glob_ratio = max(glob_ratio, r05)
        print(f"  a={a:5}: max eta = {e05:.5f} at (c,tk,tn)=({xe[0]:.3f},{xe[1]:.3f},{xe[2]:.3f});"
              f"  max V/E = {r05:.6f} at (c,tk,tn)=({xr[0]:.3f},{xr[1]:.3f},{xr[2]:.3f});  V0/E0 = {bpsk_ratio(a):.6f}")
    print(f"\nOver the grid: max eta = {glob_eta:.5f},  max V/E = {glob_ratio:.6f}  (both < 1/2: {glob_eta < 0.5 and glob_ratio < 0.5})")


if __name__ == "__main__":
    main()
