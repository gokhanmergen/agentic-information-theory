"""Certified (ball-arithmetic) branch-and-bound on the 2-simplex.

A point of the simplex is (s0, s1, s2) with s1 = 1 - s0 - s2, parametrised by (s0, s2) in [0,1]^2.
F(s) = sum_k c_k * phi(arg_k(s)) + l0*s0 + l2*s2 + const, phi(t) = -t log2 t,
arg_k in {'s0','s1','s2','1-s0','1-s2'}; coefficients are exact rationals (fmpq).
certify_max(F, T) proves max_simplex F <= T by recursive dyadic subdivision.
All arithmetic is python-flint arb ball arithmetic (rigorous enclosures); box endpoints are dyadic.
"""
from flint import arb, fmpq
LN2 = arb(2).log()
PEAK = 1/(arb.const_e()*LN2)          # max of phi, attained at 1/e
E_LO, E_HI = fmpq(3678, 10000), fmpq(3679, 10000)   # 0.3678 < 1/e < 0.3679

def phi_pt(t):
    if t == 0: return arb(0)
    a = arb(t); return -a*a.log()/LN2

def phi_rng(lo, hi):
    """ball containing {phi(t): t in [lo,hi]}, 0<=lo<=hi<=1 (phi concave, peak at 1/e)"""
    b = phi_pt(lo).union(phi_pt(hi))
    if not (hi < E_LO or lo > E_HI):
        b = b.union(PEAK)
    return b

def lin_rng(c, lo, hi):
    return (arb(c)*arb(lo)).union(arb(c)*arb(hi))

def box_enclosure(F, x0, x1, y0, y1):
    """F = (terms, l0, l2, const). Returns ball enclosing F over box intersected with simplex, or None if empty."""
    terms, l0, l2, const = F
    s1lo = max(fmpq(0), 1 - x1 - y1); s1hi = 1 - x0 - y0
    if s1hi < 0: return None
    if s1hi > 1: s1hi = fmpq(1)
    rng = {'s0': (x0, x1), 's2': (y0, y1), 's1': (s1lo, s1hi),
           '1-s0': (1 - x1, 1 - x0), '1-s2': (1 - y1, 1 - y0)}
    tot = arb(const) + lin_rng(l0, x0, x1) + lin_rng(l2, y0, y1)
    for c, a in terms:
        lo, hi = rng[a]
        tot = tot + arb(c)*phi_rng(lo, hi)
    return tot

def certify_max(F, T, maxdepth=22):
    """Return (True, nboxes) if max over simplex of F <= T is certified."""
    T = arb(T)
    stack = [(fmpq(0), fmpq(1), fmpq(0), fmpq(1), 0)]
    n = 0
    while stack:
        x0, x1, y0, y1, d = stack.pop(); n += 1
        b = box_enclosure(F, x0, x1, y0, y1)
        if b is None: continue
        if b < T: continue          # arb comparison: certainly less
        if d >= maxdepth:
            return False, n, (x0, x1, y0, y1, b)
        xm = (x0 + x1)/2; ym = (y0 + y1)/2
        stack += [(x0, xm, y0, ym, d+1), (xm, x1, y0, ym, d+1), (x0, xm, ym, y1, d+1), (xm, x1, ym, y1, d+1)]
    return True, n, None

def neg(F):
    terms, l0, l2, c = F
    return ([(-a, b) for a, b in terms], -l0, -l2, -c)

def certify_min(F, T, maxdepth=22):
    """certify min over simplex of F >= T"""
    return certify_max(neg(F), -T, maxdepth)
