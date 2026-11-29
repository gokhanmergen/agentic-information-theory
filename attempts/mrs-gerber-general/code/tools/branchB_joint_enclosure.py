#!/usr/bin/env python3
"""Branch C4-B (second attempt) — Validated 2-D enclosure for the joint form.

Goal [narrowed]: prove there is NO interior critical point of
J(thP,thQ) = h(rP*rQ, thP+thQ) in the triangle thP+thQ < pi/3 at the
three corner points (u1=1.4920, ubar=1.55690432, u2=1.5848; v=1.1514).

Logic chain (all cited, not redone):
  - C4-A Prop 2 [proved]: sign(dJ/dthP)=sign(mu(R,Phi)-mu_P),
    sign(dJ/dthQ)=sign(mu(R,Phi)-mu_Q); interior critical iff
    mu_P = mu_Q = mu(R,Phi).
  - C4-A Prop 4 [proved]: every interior critical point lies in the
    triangle thP+thQ < pi/3.
  - C4-A Sec 8.1 [proved]: writing |mu(r,th)| = (r/2) sin3th * kappa(r,th),
    any interior critical point in the triangle satisfies the NECESSARY
    condition rtilde_P + rtilde_Q >= 1, where
    rtilde_P = rP * kappa(R,Phi)/kappa(rQ,thQ),
    rtilde_Q = rQ * kappa(R,Phi)/kappa(rP,thP).
  - Hence it SUFFICES to rigorously enclose S := rtilde_P + rtilde_Q
    over the closed triangle and show S < 1 in every cell.
  - Combined with C4-A Prop 3 [proved] (no stationary point on any edge
    interior; (0,0) unique boundary minimiser), this PROVES (0,0) is the
    unique global minimiser of J on [0,pi/3]^2, i.e. the joint form at
    the corner. (The Hessian at (0,0) is then corroboration only: the
    kappa enclosure covers the closed triangle INCLUDING (0,0), because
    kappa(r,th) extends continuously to th=0, pi/3 with finite positive
    values, so no separate disc argument is needed.)

kappa evaluation routes:
  - Series route (C3-C machinery, Atilde/Btilde): kappa = 2|Atilde|/(r*Btilde),
    valid for 2r<1. Used for kappa(R,Phi) (R <= 0.15) and kappa(rP,thP)
    (rP <= 0.262). Rigorous tails as in C3-C (N_SERIES=60).
  - Log-mean route (new, valid for ALL r with p_j>0): with
    A=1+2r c2 < B=1+2r c1 < C=1+2r c0 (c_j = cos(th-2pi j/3)),
    L(X,Y) the logarithmic mean,
    kappa = sqrt(3)*[1/L(A,B) - 1/L(B,C)] / (Btilde*sin(pi/3+th)),
    Btilde = 2r*sqrt(3)*[c0*sin(pi/3-th)/L(B,C) - c2*sin(th)/L(A,B)].
    Derivation: U = s0*L1 - s2*L2 (C3-A Lemma 2) with L1=(C-B)/L(B,C),
    L2=(B-A)/L(A,B), C-B=2r*sqrt(3)*sin(pi/3-th), B-A=2r*sqrt(3)*sin(th),
    s0=sin(th), s2=sin(pi/3-th); so
    U = 2r*sqrt(3)*sin(th)*sin(pi/3-th)*[1/L(B,C)-1/L(A,B)], and
    sin(3th)=4*sin(th)*sin(pi/3-th)*sin(pi/3+th). Hence
    Atilde = U/sin(3th) = (r*sqrt(3)/(2*sin(pi/3+th)))*[1/L(B,C)-1/L(A,B)],
    and kappa = 2|Atilde|/(r*Btilde) gives the formula above.
    Used for kappa(rQ,thQ) (rQ in [0.46,0.57], where the log series
    diverges). Validated against direct mu to ~1e-14 (exploration).
    The log-mean is enclosed by intersecting three valid bounds:
    (a) direct interval formula (B-A)/(ln B - ln A) when A.hi < B.lo;
    (b) [min(A.lo,B.lo), max(A.hi,B.hi)] (log-mean lies between args);
    (c) [sqrt(A.lo*B.lo), (A.hi+B.hi)/2] (geometric/arithmetic bounds).
    No cancellation: 1/L(A,B)-1/L(B,C) is O(1) (e.g. 4.4-0.7 at r=0.57,
    th=30deg) and both Btilde terms are positive.

r(theta) enclosures: for each of u1, ubar, u2, v, r is enclosed at
grid points th_k = k*delta (delta=(pi/3)/N) by mpmath bisection at
dps=80 with verified 1e-60 straddle (h strictly decreasing in r:
C3-B Sec 1.6; bracket [1e-9, r_max(th)], h(r_max)<=1<u,v). r is
non-increasing in th (r'=-h2/h1<0 on (0,pi/3): C4-A Sec 2), so over
a cell [th_lo,th_hi], r in [r(th_hi).lo, r(th_lo).hi]. Saved to JSON
before the cell loop, so a truncation loses nothing.

Error accounting: see report; every interval op rounds outward
(>=1 ulp, C3-C's I class); trig/log intervals via mpmath.iv;
series tails rigorous (C3-C); r-grid straddles verified at dps=80;
cell coverage is the full closed triangle (cells with i+j<N).
"""
import json, math, os, sys, time
from math import nextafter, inf

import numpy as np
from mpmath import mp, mpf, iv

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__))))
from branchC_validated import I, Atilde_I, Btilde_I, check_tail_bounds, h_mp

mp.dps = 80
PI3 = math.pi / 3.0
SQ3 = math.sqrt(3.0)
US = [1.4920, 1.55690432, 1.5848]
V = 1.1514
N_CELLS = 52                      # cells per side; delta = (pi/3)/52 ~ 0.0201
DELTA = PI3 / N_CELLS
OUT_DIR = "results/cycle4"
RGRID_FILE = f"{OUT_DIR}/branchB_rgrids.json"
ENC_FILE = f"{OUT_DIR}/branchB_joint_enclosure.json"


# ------------------------------------------------------------- interval helpers
def iv_to_I(lo, hi):
    """mpmath.iv interval [lo,hi] -> float64 I, widened outward 2 ulp."""
    a, b = float(lo), float(hi)
    return I(nextafter(nextafter(a, -inf), -inf),
             nextafter(nextafter(b, inf), inf))

def cos_I(lo, hi):
    z = iv.cos(iv.mpf([mpf(lo), mpf(hi)]))
    return iv_to_I(z.a, z.b)

def sin_I(lo, hi):
    z = iv.sin(iv.mpf([mpf(lo), mpf(hi)]))
    return iv_to_I(z.a, z.b)

def log_I(x):
    """log of a positive float64 interval, widened 2 ulp (float64 log is
    correctly rounded to <=1 ulp)."""
    assert x.lo > 0
    a = nextafter(nextafter(math.log(x.lo), -inf), -inf)
    b = nextafter(nextafter(math.log(x.hi), inf), inf)
    return I(a, b)

def sqrt_I(x):
    assert x.lo >= 0
    a = nextafter(nextafter(math.sqrt(x.lo), -inf), -inf)
    b = nextafter(nextafter(math.sqrt(x.hi), inf), inf)
    return I(a, b)

def logmean_I(X, Y):
    """Rigorous enclosure of L(X,Y)=(Y-X)/(ln Y - ln X), X<Y positive
    intervals. Intersects: (a) direct interval formula when separated,
    (b) [min,max] of the arguments, (c) [geometric, arithmetic] bounds."""
    lo = max(min(X.lo, Y.lo), sqrt_I(X * Y).lo)
    hi = min(max(X.hi, Y.hi), (X.hi + Y.hi) / 2.0)
    out = I(lo, hi)
    if X.hi < Y.lo:
        direct = (Y - X) / (log_I(Y) - log_I(X))
        out = I(max(out.lo, direct.lo), min(out.hi, direct.hi))
    assert out.lo <= out.hi and out.lo > 0, f"logmean failed: {X} {Y} -> {out}"
    return out


# ------------------------------------------------------------- r(theta) grids
def r_max(th):
    cmin = min(math.cos(th - 2 * math.pi * j / 3) for j in range(3))
    return -1.0 / (2.0 * cmin)

def bisect_r_point(u, th):
    """Rigorous enclosure of r solving h(r,th)=u at fixed th (mpmath
    dps=80, error <1e-70; bisection gap >> that). Bracket [1e-9, r_max(th)]:
    h(1e-9,th)~log2(3)>u and h(r_max,th)<=1<u (one coordinate is 0)."""
    target = mp.mpf(u)
    # hi slightly BELOW r_max (relative 1e-12): float64 rounding of r_max
    # can put a p_j a hair below 0, making mpmath's log complex (the same
    # trap C3-C logged). h(r_max)<=1<target, so the shrink keeps the bracket.
    lo, hi = mp.mpf("1e-9"), mp.mpf(r_max(th)) * (1 - mp.mpf("1e-12"))
    assert h_mp(lo, th) > target and h_mp(hi, th) < target, \
        f"no bracket u={u} th={th}"
    for _ in range(100):
        mid = (lo + hi) / 2
        if h_mp(mid, th) > target:
            lo = mid
        else:
            hi = mid
    assert h_mp(lo, th) - target > mp.mpf("1e-60")
    assert target - h_mp(hi, th) > mp.mpf("1e-60")
    return float(lo), float(hi)

def build_rgrids():
    """Enclose r(th_k) at every grid point for u1, ubar, u2, v. Saved to
    JSON immediately (incremental: a truncation here loses nothing)."""
    grids = {}
    for key, u in [("u1", US[0]), ("ubar", US[1]), ("u2", US[2]), ("v", V)]:
        pts = []
        for k in range(N_CELLS + 1):
            th = k * DELTA
            lo, hi = bisect_r_point(u, th)
            pts.append([lo, hi])
        grids[key] = dict(u=u, points=pts)
        print(f"r-grid {key} (u={u}): r(0) in [{pts[0][0]:.9f},{pts[0][1]:.9f}], "
              f"r(pi/3) in [{pts[-1][0]:.9f},{pts[-1][1]:.9f}]", flush=True)
    os.makedirs(OUT_DIR, exist_ok=True)
    with open(RGRID_FILE, "w") as f:
        json.dump({"N": N_CELLS, "delta": DELTA, "grids": grids}, f, indent=1)
    print("wrote", RGRID_FILE, flush=True)
    return grids


# ------------------------------------------------------------- kappa routes
def kappa_series(rI, xI):
    """kappa = 2|Atilde|/(r*Btilde) via C3-C series (needs 2*r.hi < 1)."""
    q = 2 * rI.hi
    assert q < 1, f"series route invalid: 2r_hi={q}"
    At = Atilde_I(rI, xI, q)
    Bt = Btilde_I(rI, xI, q)
    assert At.hi < 0, f"Atilde not negative: {At}"
    assert Bt.lo > 0, f"Btilde not positive: {Bt}"
    absA = I(-At.hi, -At.lo)
    return (I(2.0) * absA) / (rI * Bt)

def kappa_logmean(rI, th_lo, th_hi):
    """kappa via the factored log-mean formulas (valid for all r)."""
    # c_j = cos(th-2pi j/3), s_j = sin(th-2pi j/3) over the th-cell
    c = [cos_I(th_lo - 2 * math.pi * j / 3, th_hi - 2 * math.pi * j / 3)
         for j in range(3)]
    A = I(1.0) + I(2.0) * rI * c[2]
    B = I(1.0) + I(2.0) * rI * c[1]
    C = I(1.0) + I(2.0) * rI * c[0]
    assert A.lo > 0 and B.lo > 0 and C.lo > 0, f"non-positive p factor: {A} {B} {C}"
    LAB = logmean_I(A, B)
    LBC = logmean_I(B, C)
    sin_mid = sin_I(PI3 - th_hi, PI3 - th_lo)      # sin(pi/3 - th)
    sin_th = sin_I(th_lo, th_hi)                    # sin(th)
    sin_p3 = sin_I(PI3 + th_lo, PI3 + th_hi)        # sin(pi/3 + th)
    # Btilde = 2r*sqrt3*[c0*sin(pi/3-th)/L(B,C) - c2*sin(th)/L(A,B)]
    term1 = c[0] * sin_mid / LBC
    term2 = c[2] * sin_th / LAB
    Bt = I(2.0) * rI * I(SQ3) * (term1 - term2)
    assert Bt.lo > 0, f"Btilde not positive (logmean route): {Bt}"
    # kappa = sqrt3*[1/L(A,B) - 1/L(B,C)] / (Btilde*sin(pi/3+th))
    num = I(1.0) / LAB - I(1.0) / LBC
    assert num.lo > 0, f"kappa numerator not positive: {num}"
    return (I(SQ3) * num) / (Bt * sin_p3)


# ------------------------------------------------------------- cell enclosure
def enclose_S(u_key, u, grids):
    """Enclose S = rtilde_P + rtilde_Q over the closed triangle for one
    corner u. Returns dict with max S_hi, worst cell, per-cell data."""
    gu = grids[u_key]["points"]
    gv = grids["v"]["points"]
    cells = []
    max_S_hi = -inf
    worst = None
    t0 = time.time()
    for i in range(N_CELLS):
        thP_lo, thP_hi = i * DELTA, (i + 1) * DELTA
        # rP over the cell: r decreasing => [r(th_hi).lo, r(th_lo).hi]
        rP = I(nextafter(gu[i + 1][0], -inf), nextafter(gu[i][1], inf))
        xP = cos_I(3 * thP_lo, 3 * thP_hi)
        kP = kappa_series(rP, xP)
        assert kP.lo > 0
        for j in range(N_CELLS - i):
            thQ_lo, thQ_hi = j * DELTA, (j + 1) * DELTA
            rQ = I(nextafter(gv[j + 1][0], -inf), nextafter(gv[j][1], inf))
            R = rP * rQ
            # Phi in [(i+j)*delta, (i+j+2)*delta]; x_Phi = cos(3*Phi)
            xPhi = cos_I(3 * (i + j) * DELTA, 3 * (i + j + 2) * DELTA)
            kR = kappa_series(R, xPhi)
            assert kR.lo > 0
            kQ = kappa_logmean(rQ, thQ_lo, thQ_hi)
            assert kQ.lo > 0
            S = rP * (kR / kQ) + rQ * (kR / kP)
            assert S.lo > 0
            if S.hi > max_S_hi:
                max_S_hi = S.hi
                worst = (i, j, S.lo, S.hi)
            cells.append(dict(i=i, j=j, S_lo=S.lo, S_hi=S.hi,
                              kR=[kR.lo, kR.hi], kP=[kP.lo, kP.hi],
                              kQ=[kQ.lo, kQ.hi]))
    dt = time.time() - t0
    print(f"u={u}: {len(cells)} cells, max S_hi={max_S_hi:.6f} "
          f"(margin {1 - max_S_hi:.4f}), worst cell (i,j)={worst[0]},{worst[1]} "
          f"S in [{worst[2]:.6f},{worst[3]:.6f}], {dt:.1f}s", flush=True)
    return dict(u=u, N=N_CELLS, delta=DELTA, n_cells=len(cells),
                max_S_hi=max_S_hi, margin=1 - max_S_hi, worst=worst,
                cells=cells)

def main():
    assert check_tail_bounds()
    only = sys.argv[1] if len(sys.argv) > 1 else "all"
    if os.path.exists(RGRID_FILE):
        with open(RGRID_FILE) as f:
            grids = json.load(f)["grids"]
        print("loaded r-grids from", RGRID_FILE, flush=True)
    else:
        grids = build_rgrids()
    keys = {"u1": US[0], "ubar": US[1], "u2": US[2]}
    todo = [only] if only in keys else list(keys)
    out = {"N": N_CELLS, "delta": DELTA, "v": V, "points": []}
    if os.path.exists(ENC_FILE) and only == "all":
        pass  # overwrite below; partial runs write their own file
    for key in todo:
        res = enclose_S(key, keys[key], grids)
        out["points"].append(res)
        assert res["max_S_hi"] < 1.0, f"S_hi >= 1 at u={keys[key]}!"
    tag = only if only in keys else "all"
    fn = ENC_FILE if tag == "all" else f"{OUT_DIR}/branchB_joint_enclosure_{tag}.json"
    with open(fn, "w") as f:
        json.dump(out, f, indent=1)
    print("wrote", fn, flush=True)

if __name__ == "__main__":
    main()
