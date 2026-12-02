#!/usr/bin/env python3
"""Rigorous upper bound on the Hekstra-Willems parallel-channel bound C_HW for the BMC
(the catalog constant bmcHWParallelChannelBound) via a Lagrangian dual certificate.

Weak duality (proved in the attempt file): for lam in [0,1], t0 in (0,1),
  min{r1, O1, r2, O2} <= lam/2 (r1+r2) + (1-lam)/2 (O1+O2)
                      <= sum_u w_u g(alpha_u, beta_u) <= max_{[0,1]^2} g,
  g(a,b) = lam/2 (rho1+rho2)(a,b) + (1-lam)/2 [c1 (a+b) + 2 c2 a b],
  c1 = -log2(1-t0), c2 = log2((1-t0)/t0)   (tangent plane of the concave 1-homogeneous P h(c/P)).
This script proves max g <= DCERT by branch and bound with interval arithmetic:
  phase 1 (search): fast float intervals, outward rounded with math.nextafter (log padded);
  phase 2 (proof):  every leaf box of phase 1 is re-checked with mpmath.iv (rigorous).
Per box the bound is min(natural interval extension, mean-value form g(c)+grad(box).(x-c)),
with grad(box) from forward-mode automatic differentiation over intervals; on boxes where
(1-a)b+a(1-b) may vanish (near the corners (0,0),(1,1)) the crude bound rho_i <= h(alpha), h(beta)
is used, which is valid for every crossover p in [0,1] (so also for Lean's junk value p = 0).
Usage: cert_hw_upper.py LAM_NUM/LAM_DEN T0_NUM/T0_DEN DCERT_NUM/DCERT_DEN
"""
import sys, math, time
from fractions import Fraction as F
from mpmath import iv, mp
mp.prec = 80; iv.prec = 80

# ---------------- generic interval backends ----------------
class FB:  # float backend, outward rounding
    @staticmethod
    def dn(x): return math.nextafter(x, -math.inf)
    @staticmethod
    def up(x): return math.nextafter(x, math.inf)
    @staticmethod
    def make(lo, hi): return (float(lo), float(hi))
    @staticmethod
    def frac(q):
        x = float(q); return (FB.dn(x), FB.up(x)) if F(x) != q else (x, x)
    @staticmethod
    def add(x, y): return (FB.dn(x[0]+y[0]), FB.up(x[1]+y[1]))
    @staticmethod
    def sub(x, y): return (FB.dn(x[0]-y[1]), FB.up(x[1]-y[0]))
    @staticmethod
    def mul(x, y):
        c = (x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1])
        if any(math.isnan(t) for t in c): return (-math.inf, math.inf)
        return (FB.dn(min(c)), FB.up(max(c)))
    @staticmethod
    def div(x, y):
        if y[0] <= 0 <= y[1]: return (-math.inf, math.inf)
        return FB.mul(x, (FB.dn(1/y[1]), FB.up(1/y[0])))
    @staticmethod
    def lo(x): return x[0]
    @staticmethod
    def hi(x): return x[1]
    @staticmethod
    def log2pt(x):  # enclosure of log2 at a float point x>0; padded 4 ulps each side
        v = math.log2(x); e = 4*math.ulp(v) + 1e-300
        return (v - e, v + e)
    @staticmethod
    def hull(*xs): return (min(t[0] for t in xs), max(t[1] for t in xs))
    @staticmethod
    def clip01(x): return (max(x[0], 0.0), min(x[1], 1.0))

class MB:  # mpmath.iv backend (rigorous)
    @staticmethod
    def frac(q): return iv.mpf(q.numerator)/q.denominator
    @staticmethod
    def make(lo, hi): return iv.mpf([lo, hi])
    add = staticmethod(lambda x, y: x+y)
    sub = staticmethod(lambda x, y: x-y)
    mul = staticmethod(lambda x, y: x*y)
    @staticmethod
    def div(x, y):
        if y.a <= 0 <= y.b: return iv.mpf([-iv.inf, iv.inf])
        return x/y
    lo = staticmethod(lambda x: x.a)
    hi = staticmethod(lambda x: x.b)
    @staticmethod
    def log2pt(x): return iv.log(iv.mpf(x))/iv.log(2)
    @staticmethod
    def hull(*xs): return iv.mpf([min(t.a for t in xs), max(t.b for t in xs)])
    @staticmethod
    def clip01(x):
        lo = x.a if x.a > 0 else 0; hi = x.b if x.b < 1 else 1
        return iv.mpf([lo, hi])

def hpt(B, x):  # h at a point x (float or mpf endpoint), returned as an enclosing interval
    if x <= 0 or x >= 1: return B.make(0, 0)
    if B is FB:
        X = (x, x); omX = (FB.dn(1-x), FB.up(1-x))
        t = FB.add(FB.mul(X, FB.log2pt(x)), FB.mul(omX, _fl_log2_1m(x)))
        return (-t[1], -t[0])
    X = iv.mpf(x); L2 = iv.log(2)
    return -(X*iv.log(X)/L2 + (1-X)*iv.log(1-X)/L2)

def h_int(B, x):  # tight enclosure of binary entropy on interval x within [0,1] (monotone pieces)
    x = B.clip01(x); lo, hi = B.lo(x), B.hi(x)
    a, b = hpt(B, lo), hpt(B, hi)
    if lo <= 0.5 <= hi:
        return B.hull(a, b, B.make(1, 1))
    return B.hull(a, b)

def dh_int(B, x):  # h'(x) = log2((1-x)/x), decreasing; infinite if x touches 0 or 1
    x = B.clip01(x); lo, hi = B.lo(x), B.hi(x)
    if lo <= 0 or hi >= 1:
        return B.make(-math.inf, math.inf)
    def d(t):
        if B is FB: return FB.sub(_fl_log2_1m(t), FB.log2pt(t))
        L2 = iv.log(2); T = iv.mpf(t)
        return iv.log(1-T)/L2 - iv.log(T)/L2
    return B.hull(d(lo), d(hi))

def _fl_log2_1m(t):  # enclosure of log2(1-t) for float t (1-t computed with outward rounding)
    lo1, hi1 = FB.dn(1-t), FB.up(1-t)
    a = FB.log2pt(lo1); b = FB.log2pt(hi1)
    return (a[0], b[1])

# forward-mode AD over intervals: (value, d/da, d/db)
class Dl:
    __slots__ = ("v", "da", "db", "B")
    def __init__(s, B, v, da, db): s.B, s.v, s.da, s.db = B, v, da, db
    def __add__(s, o): B = s.B; return Dl(B, B.add(s.v, o.v), B.add(s.da, o.da), B.add(s.db, o.db))
    def __sub__(s, o): B = s.B; return Dl(B, B.sub(s.v, o.v), B.sub(s.da, o.da), B.sub(s.db, o.db))
    def __mul__(s, o):
        B = s.B
        return Dl(B, B.mul(s.v, o.v), B.add(B.mul(s.da, o.v), B.mul(s.v, o.da)),
                  B.add(B.mul(s.db, o.v), B.mul(s.v, o.db)))
    def __truediv__(s, o):
        B = s.B; q = B.div(s.v, o.v)
        # (s/o)' = (s' - q o')/o
        return Dl(B, q, B.div(B.sub(s.da, B.mul(q, o.da)), o.v), B.div(B.sub(s.db, B.mul(q, o.db)), o.v))

def const(B, c):
    z = B.make(0, 0)
    return Dl(B, c, z, z)

def hD(x, clipv=None):
    B = x.B; v = x.v if clipv is None else clipv
    d = dh_int(B, v)
    return Dl(B, h_int(B, v), B.mul(d, x.da), B.mul(d, x.db))

def g_box(B, A, Bb, K, need_grad=True):
    """Upper bound of g on box A x Bb (intervals).  K = dict of interval constants."""
    one, zero = B.make(1, 1), B.make(0, 0)
    a = Dl(B, A, one, zero); b = Dl(B, Bb, zero, one); I1 = const(B, one)
    D = (I1 - a)*b + a*(I1 - b)
    lam2, mlam2, c1, c2 = K["lam2"], K["mlam2"], K["c1"], K["c2"]
    lin = B.add(B.mul(c1, B.add(A, Bb)), B.mul(B.mul(B.make(2, 2), c2), B.mul(A, Bb)))
    if B.lo(D.v) <= 0:   # corner boxes: crude bound rho1<=h(a), rho2<=h(b)
        val = B.add(B.mul(lam2, B.add(h_int(B, A), h_int(B, Bb))), B.mul(mlam2, lin))
        return B.hi(val), None
    p = (a*(I1 - b))/D
    # monotone enclosure of p (increasing in a, decreasing in b), intersected with natural extension
    pv = B.clip01(p.v)
    u1 = (I1 - a)*(I1 - p); u2 = (I1 - b)*p
    hp = hD(p, pv)
    r1 = b*hD(a) + (I1 - b)*(hD(u1, B.clip01(u1.v)) - (I1 - a)*hp)
    r2 = a*hD(b) + (I1 - a)*(hD(u2, B.clip01(u2.v)) - (I1 - b)*hp)
    lamD = const(B, lam2); mlamD = const(B, mlam2)
    linD = const(B, c1)*(a + b) + const(B, B.mul(B.make(2, 2), c2))*(a*b)
    G = lamD*(r1 + r2) + mlamD*linD
    return B.hi(G.v), G

def bound_box(B, al, ah, bl, bh, K):
    A, Bb = B.make(al, ah), B.make(bl, bh)
    nat, G = g_box(B, A, Bb, K)
    if G is None: return nat
    ca, cb = (al+ah)/2, (bl+bh)/2
    if B is MB: ca, cb = mp.mpf(al)/2+mp.mpf(ah)/2, mp.mpf(bl)/2+mp.mpf(bh)/2
    gc, _ = g_box(B, B.make(ca, ca), B.make(cb, cb), K)
    if math.isinf(float(B.hi(G.da))) or math.isinf(float(B.lo(G.da))) or math.isinf(float(B.hi(G.db))) or math.isinf(float(B.lo(G.db))):
        return nat
    da = B.mul(G.da, B.sub(A, B.make(ca, ca))); db = B.mul(G.db, B.sub(Bb, B.make(cb, cb)))
    mvf = B.add(B.add(B.make(gc, gc) if B is FB else iv.mpf(gc), da), db)
    return min(nat, B.hi(mvf))

def consts(lam, t0):
    L2 = iv.log(2)
    KM = {"c1": -iv.log(MB.frac(1-t0))/L2,
          "c2": (iv.log(MB.frac(1-t0)) - iv.log(MB.frac(t0)))/L2,
          "lam2": MB.frac(lam/2), "mlam2": MB.frac((1-lam)/2)}
    KF = {k: (FB.dn(float(v.a)), FB.up(float(v.b))) for k, v in KM.items()}
    return KF, KM

def main():
    lam, t0, Dc = F(sys.argv[1]), F(sys.argv[2]), F(sys.argv[3])
    print(f"lam={lam} t0={t0} DCERT={Dc} = {float(Dc):.10f}")
    KF, KM = consts(lam, t0)
    DcF = float(Dc) if F(float(Dc)) <= Dc else math.nextafter(float(Dc), -math.inf)
    t = time.time()
    stack = [(0.0, 1.0, 0.0, 1.0)]; leaves = []; nbox = 0; minw = 1.0
    while stack:
        al, ah, bl, bh = stack.pop(); nbox += 1
        u = bound_box(FB, al, ah, bl, bh, KF)
        if u <= DcF: leaves.append((al, ah, bl, bh)); continue
        if ah - al < 1e-9: raise SystemExit(f"FAIL: cannot certify box {(al,ah,bl,bh)} bound {u}")
        am, bm = (al+ah)/2, (bl+bh)/2; minw = min(minw, ah-al)
        stack += [(al, am, bl, bm), (am, ah, bl, bm), (al, am, bm, bh), (am, ah, bm, bh)]
    print(f"phase 1 (float search): {nbox} boxes, {len(leaves)} leaves, min width {minw:.3g}, {time.time()-t:.1f}s", flush=True)
    t = time.time(); worst = -1
    DcM = MB.frac(Dc)
    for i, (al, ah, bl, bh) in enumerate(leaves):
        u = bound_box(MB, mp.mpf(al), mp.mpf(ah), mp.mpf(bl), mp.mpf(bh), KM)
        if not (u <= DcM.a):
            raise SystemExit(f"FAIL (mpmath.iv) on leaf {(al,ah,bl,bh)}: {u}")
        worst = max(worst, float(u))
    area = sum((ah-al)*(bh-bl) for al, ah, bl, bh in leaves)
    print(f"phase 2 (mpmath.iv, prec {iv.prec}): all {len(leaves)} leaves certified, covered area {area}, "
          f"max leaf bound {worst:.12f}, {time.time()-t:.1f}s")
    print(f"CERTIFIED: max over [0,1]^2 of g <= {Dc} ~ {float(Dc):.10f}; hence C_HW <= {float(Dc):.10f}")

if __name__ == "__main__":
    main()
