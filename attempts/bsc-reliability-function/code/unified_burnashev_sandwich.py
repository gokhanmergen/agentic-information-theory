"""Checks for attempts/bsc-reliability-function/2026-12-07-claude-opus-5-5-unified-sandwich.md.

1. L(w) == h2(w) (Burnashev 2015, eq. (21)) on a grid, in double precision.
2. Burnashev's LP distance omega_R (eq. (6)), R_2(p) (eq. (13)-(14)), and the
   reproduction of his p = 0.01 values (R_crit 0.5591, R_1 0.5518, R_2 0.5370, R_min 0.3516).
3. The unified sandwich  G_z(max(q, d_GV(R))) - R <= E(R) <= G_z(max(q, omega_R)) - R
   tabulated, and the identity R_2(p) = R_LP(q_x(p)), R_min(p) = R_GV(q_x(p)).
4. Crossover thresholds b(p) beyond which b*delta_UB(R) beats G_z(omega_R) - R,
   for the delta_D(R) values quoted in 2026-12-06-gemini-4-neon-krawtchouk-energy-converse.md.
Run: python3 unified_burnashev_sandwich.py   (standard library only, double precision)
"""
import math


class _MP:  # minimal float shim with the mpmath names used below
    mpf = float
    sqrt = staticmethod(math.sqrt)
    log10 = staticmethod(math.log10)

    @staticmethod
    def nstr(x, k):
        return f"{x:.{k}g}"

    @staticmethod
    def findroot(f, bracket, solver="bisect", tol=1e-15):
        lo, hi = bracket
        flo = f(lo)
        for _ in range(200):
            mid = (lo + hi) / 2
            fm = f(mid)
            if (fm > 0) == (flo > 0):
                lo, flo = mid, fm
            else:
                hi = mid
            if hi - lo < tol:
                break
        return (lo + hi) / 2


mp = _MP()
log2 = math.log2


def h(x):
    x = mp.mpf(x)
    if x <= 0 or x >= 1:
        return mp.mpf(0)
    return -x * log2(x) - (1 - x) * log2(1 - x)


def hinv(y):  # inverse on [0, 1/2]
    y = mp.mpf(y)
    if y <= 0:
        return mp.mpf(0)
    if y >= 1:
        return mp.mpf(1) / 2
    return mp.findroot(lambda x: h(x) - y, (1e-300, mp.mpf(1) / 2), solver="bisect")


def L(w):  # Burnashev eq. (21)
    t1 = (1 - mp.sqrt(1 - 2 * w)) / 2
    return 2 * h(t1) - w - (1 - w) * h((2 * t1 - w) / (2 * (1 - w)))


def Gfun(a, t):  # Burnashev eq. (2)
    s = mp.sqrt(t * (1 - t))
    return 2 * (a * (1 - a) - s * s) / (1 + 2 * s)


def omega_R(R, grid=400):
    """LP distance bound omega_R of Burnashev eq. (6): min over alpha in [d_GV(R), 1/2]."""
    R = mp.mpf(R)
    lo = hinv(1 - R)
    f = lambda a: Gfun(a, hinv(h(a) - 1 + R))
    best_a = max((lo + (mp.mpf(1) / 2 - lo) * k / grid for k in range(grid + 1)), key=lambda a: -f(a))
    step = (mp.mpf(1) / 2 - lo) / grid
    a_lo, a_hi = max(lo, best_a - step), min(mp.mpf(1) / 2, best_a + step)
    for _ in range(80):  # golden-section refinement (f is unimodal near the minimum)
        m1 = a_lo + (a_hi - a_lo) * (3 - mp.sqrt(5)) / 2
        m2 = a_hi - (a_hi - a_lo) * (3 - mp.sqrt(5)) / 2
        if f(m1) < f(m2):
            a_hi = m2
        else:
            a_lo = m1
    return min(f(a_lo), f(lo), f(mp.mpf(1) / 2))


def R_LP(d):  # inverse of omega_R (decreasing in R)
    return mp.findroot(lambda R: omega_R(R, 80) - d, (1e-6, 1 - 1e-6), solver="bisect", tol=1e-25)


def params(p):
    p = mp.mpf(p)
    z = 2 * mp.sqrt(p * (1 - p))
    b = -log2(z)
    q = z / (1 + z)
    a = 1 - log2(1 + z)
    return z, b, q, a


def Gz(b, d):
    return b * d + 1 - h(d)


# 1. L == h
worst = max(abs(L(mp.mpf(k) / 1000) - h(mp.mpf(k) / 1000)) for k in range(1, 500))
print(f"max |L(w) - h(w)| on w in (0,1/2): {mp.nstr(worst, 5)}")
assert worst < 1e-12

# 2. reproduce Burnashev's p = 0.01 numbers
p = mp.mpf("0.01")
z, b, q, a = params(p)
Rc = 1 - h(mp.sqrt(p) / (mp.sqrt(p) + mp.sqrt(1 - p)))
tau1 = (1 - (4 * p * (1 - p)) ** 0.25) ** 2 / (2 * (1 + mp.sqrt(4 * p * (1 - p))))
R1 = h(tau1)
R2 = R_LP(q)
Rmin = 1 - h(q)
print("p=0.01: Rcrit=%s R1=%s R2=%s Rmin=%s" % tuple(mp.nstr(x, 5) for x in (Rc, R1, R2, Rmin)))
assert abs(Rc - mp.mpf("0.5591")) < 1e-4 and abs(R1 - mp.mpf("0.5518")) < 1e-4
assert abs(R2 - mp.mpf("0.5370")) < 1e-4 and abs(Rmin - mp.mpf("0.3516")) < 1e-4

# 3. table of the open linear segment [R_GV(q), R_LP(q)) and the sandwich width
print("\n p       q_x      R_x=R_GV(q)  R_2=R_LP(q)  R_crit    open-linear-length")
for ps in ["0.001", "0.01", "0.0366", "0.05", "0.1", "0.2", "0.3", "0.4"]:
    p = mp.mpf(ps)
    z, b, q, a = params(p)
    Rc = 1 - h(mp.sqrt(p) / (mp.sqrt(p) + mp.sqrt(1 - p)))
    Rx, R2 = 1 - h(q), R_LP(q)
    assert Rx < R2 < Rc
    print(f" {ps:7s} {mp.nstr(q,6):8s} {mp.nstr(Rx,6):12s} {mp.nstr(R2,6):12s} {mp.nstr(Rc,6):9s} {mp.nstr(R2-Rx,6)}")

print("\n p      R      lower=Gz(max(q,dGV))-R   upper=Gz(max(q,omega_R))-R   gap")
for ps, Rs in [("0.01", ["0.05", "0.15", "0.3", "0.45"]), ("0.05", ["0.05", "0.13", "0.25"]), ("0.1", ["0.05", "0.08", "0.15"])]:
    p = mp.mpf(ps)
    z, b, q, a = params(p)
    for r in Rs:
        R = mp.mpf(r)
        lo = Gz(b, max(q, hinv(1 - R))) - R
        up = Gz(b, max(q, omega_R(R))) - R
        assert up >= lo
        print(f" {ps:6s} {r:6s} {mp.nstr(lo,6):24s} {mp.nstr(up,6):28s} {mp.nstr(up-lo,4)}")

# 4. thresholds vs the correct state of the art G_z(omega_R) - R
print("\n R     omega_R    delta_D(quoted)  b_crit = (R+h(omega_R)-1)/(omega_R-delta_D)   log10 p_crit")
for r, dD in [("0.40", "0.22655"), ("0.60", "0.13827"), ("0.80", "0.05892")]:
    R, dD = mp.mpf(r), mp.mpf(dD)
    w = omega_R(R)
    bc = (R + h(w) - 1) / (w - dD)
    # b = -log2(2 sqrt(p(1-p))) ~ -1 - log2(p)/2  =>  p_crit ~ 2^(-2(b+1))
    print(f" {r}  {mp.nstr(w,6)}   {mp.nstr(dD,6)}          {mp.nstr(bc,6):10s}                           {mp.nstr(-2*(bc+1)*mp.log10(2),5)}")
