"""Interval-arithmetic certificate   max_{(R1,R2) in HK^(1)(W)} (lam*R1 + R2) <= TARGET   (lam >= 1)
for a binary clean-Z-interference channel W (Y2 = X2) given by the NXY 2x2 matrix
        [[ P(Y1=0|0,0), P(Y1=0|0,1) ],        rows: x1 = 0, 1
         [ P(Y1=0|1,0), P(Y1=0|1,1) ]]  =  [[al, be], [ga, de]]        columns: x2 = 0, 1.
(W_eps of the attempt is [[1, eps], [1, 0]];  NXY's certified example is [[1, 1/2], [1, 0]].)

Reduction (attempt file, Claim 4): every point of HK^(1)(W) satisfies, for lam >= 1,
    lam R1 + R2 <= (lam-1) a1 + (b1 + c2) <= sup_{p,q} [ g(p,q) + Cf(p,.)(q) ],
    p = P(X1=0), q = P(X2=0),   g = I(X1X2;Y1),
    f = H(X2) - I(X2;Y1|X1) + (lam-1) I(X1;Y1)  (product input),   Cf = upper concave envelope in q.
Envelope: for ANY real s,  Cf(p,.)(q) <= s q + sup_{q'} [f(p,q') - s q'].  For a p-interval P and a
numerically chosen slope s_P,
    sup_{p in P, q} [g + Cf] <= sup_{p in P, q} [g + s_P q] + sup_{p in P, q'} [f - s_P q'],
each bounded by 1-D interval branch-and-bound in q with p kept as the interval P; P is bisected
until the sum is < TARGET.  mpmath.iv (outward rounding) throughout; h on an interval is enclosed
via its monotone pieces; P(Y1=0) = p A(q) + (1-p) B(q) is bilinear, so its range on a box is the
range of its four corner values.

Usage:  python certify_hk1_binary_czi.py AL BE GA DE LAM TARGET
        e.g. python certify_hk1_binary_czi.py 1 3/4 1 0 2 1.3120
Matrix entries / LAM / TARGET may be decimals or fractions; they are read exactly (Fraction).
"""
import sys, time, heapq
from fractions import Fraction
import numpy as np
from mpmath import iv

iv.dps = 20
args = sys.argv[1:] if len(sys.argv) >= 7 else ["1", "3/4", "1", "0", "2", "1.3120"]
FR = [Fraction(a) for a in args[:5]]
AL, BE, GA, DE, LAM = (iv.mpf(x.numerator) / x.denominator for x in FR)
TARGET = iv.mpf(Fraction(args[5]).numerator) / Fraction(args[5]).denominator
LN2 = iv.log(iv.mpf(2))
ONE, ZERO, HALF = iv.mpf(1), iv.mpf(0), iv.mpf(1) / 2


def h_pt(x):
    if x.b <= 0 or x.a >= 1:
        return iv.mpf(0)
    return -(x * iv.log(x) + (ONE - x) * iv.log(ONE - x)) / LN2


def h_int(X):
    lo = X.a if X.a > 0 else ZERO
    hi = X.b if X.b < 1 else ONE
    a, b = h_pt(lo), h_pt(hi)
    if hi <= HALF:
        return iv.mpf([a.a, b.b])
    if lo >= HALF:
        return iv.mpf([b.a, a.b])
    return iv.mpf([min(a.a, b.a), ONE])


hAL, hBE, hGA, hDE = (h_pt(v) for v in (AL, BE, GA, DE))


def hull(vals):
    lo = min((v.a for v in vals), key=lambda t: t)
    hi = max((v.b for v in vals), key=lambda t: t)
    return iv.mpf([lo, hi])


def pieces(P, Q):
    """enclosures of g and f on the box P x Q (P, Q intervals; degenerate allowed)."""
    A = Q * AL + (ONE - Q) * BE                  # P(Y1=0 | x1=0), linear in q (Q appears ... monotone)
    A = hull([Q.a * AL + (ONE - Q.a) * BE, Q.b * AL + (ONE - Q.b) * BE])
    B = hull([Q.a * GA + (ONE - Q.a) * DE, Q.b * GA + (ONE - Q.b) * DE])
    corners = []
    for pc in (P.a, P.b):
        for qc in (Q.a, Q.b):
            corners.append(pc * (qc * AL + (ONE - qc) * BE) + (ONE - pc) * (qc * GA + (ONE - qc) * DE))
    Hy = h_int(hull(corners))
    Hq = h_int(Q)
    hA, hB = h_int(A), h_int(B)
    c1 = hull([Q.a * hGA + (ONE - Q.a) * hDE, Q.b * hGA + (ONE - Q.b) * hDE])          # H(Y|X1=1,X2)
    d1 = hull([Q.a * (hAL - hGA) + (ONE - Q.a) * (hBE - hDE),
               Q.b * (hAL - hGA) + (ONE - Q.b) * (hBE - hDE)])                          # difference x1=0 vs 1
    HYgX1X2 = c1 + P * d1
    HYgX1 = hB + P * (hA - hB)
    g = Hy - HYgX1X2
    f = Hq - LAM * HYgX1 + HYgX1X2 + (LAM - ONE) * Hy
    return g, f


def sup_1d(P, which, s, tol):
    """rigorous upper bound on sup_{p in P, q in [0,1]} of (g + s q) [which=0] or (f - s q) [which=1].
    Best-first bisection in q; stops when (max UB) - (best point value) < tol, or when the top box is
    narrower than qmin = max(1e-7, |P|/4) (finer q-splitting cannot remove the overestimation caused by
    the width of P).  Returns the max UB over the live boxes, which is a valid upper bound."""
    qmin = max(iv.mpf("1e-7"), (P.b - P.a) / 4)
    S = iv.mpf(s)
    def ev(Pp, Q):
        g, f = pieces(Pp, Q)
        return (g + S * Q) if which == 0 else (f - S * Q)
    pm = (P.a + P.b) / 2
    pm = iv.mpf([pm.a, pm.a])
    N = 64
    heap = []; LB = None; cnt = 0
    for i in range(N):
        Q = iv.mpf([iv.mpf(i) / N, iv.mpf(i + 1) / N])
        ub = ev(P, Q).b; cnt += 1
        heapq.heappush(heap, (-float(ub), cnt, Q, ub))
        qm = (Q.a + Q.b) / 2
        lb = ev(pm, iv.mpf([qm.a, qm.a])).a
        LB = lb if LB is None or lb > LB else LB
    while True:
        _, _, Q, ub = heap[0]
        if ub - LB < tol or Q.b - Q.a < qmin:
            return ub, cnt
        heapq.heappop(heap)
        mid = (Q.a + Q.b) / 2
        for C in (iv.mpf([Q.a, mid.a]), iv.mpf([mid.a, Q.b])):
            u = ev(P, C).b; cnt += 1
            qm = (C.a + C.b) / 2
            l = ev(pm, iv.mpf([qm.a, qm.a])).a
            if l > LB:
                LB = l
            if u >= LB:
                heapq.heappush(heap, (-float(u), cnt, C, u))


# ---------- numerical slope choice (float; any value is valid) ----------
GQ = np.linspace(0, 1, 4001)
al, be, ga, de, lam = (float(x) for x in FR)
def hf(x):
    x = np.clip(np.asarray(x, float), 0, 1); out = np.zeros_like(x); m = (x > 0) & (x < 1)
    out[m] = -(x[m] * np.log2(x[m]) + (1 - x[m]) * np.log2(1 - x[m])); return out
def gf_float(p, q):
    A = q * al + (1 - q) * be; B = q * ga + (1 - q) * de
    Hy = hf(p * A + (1 - p) * B)
    HYgX1 = p * hf(A) + (1 - p) * hf(B)
    HYgX1X2 = p * (q * hf(al) + (1 - q) * hf(be)) + (1 - p) * (q * hf(ga) + (1 - q) * hf(de))
    return Hy - HYgX1X2, hf(q) - lam * HYgX1 + HYgX1X2 + (lam - 1) * Hy
def envelope(f):
    hl = []
    for i in range(len(GQ)):
        while len(hl) >= 2:
            i1, i2 = hl[-2], hl[-1]
            if (f[i2] - f[i1]) * (GQ[i] - GQ[i1]) <= (f[i] - f[i1]) * (GQ[i2] - GQ[i1]):
                hl.pop()
            else:
                break
        hl.append(i)
    return np.interp(GQ, GQ[hl], f[hl])
def slope_for(p):
    g, f = gf_float(p, GQ)
    env = envelope(f)
    j = min(max(int(np.argmax(g + env)), 1), len(GQ) - 2)
    return float((env[j + 1] - env[j - 1]) / (GQ[j + 1] - GQ[j - 1]))
def float_max():
    best = (-9, None)
    for p in np.linspace(0, 1, 2001):
        g, f = gf_float(p, GQ); v = (g + envelope(f)).max()
        if v > best[0]:
            best = (v, p)
    return best


def box_bound(P, tol):
    s = slope_for(float((P.a + P.b) / 2))
    a, c1 = sup_1d(P, 0, s, tol)
    m, c2 = sup_1d(P, 1, s, tol)
    return a + m, c1 + c2


if __name__ == "__main__":
    t0 = time.time()
    fm = float_max()
    print(f"W = [[{args[0]}, {args[1]}], [{args[2]}, {args[3]}]], lam = {args[4]}, TARGET = {args[5]}")
    print(f"float estimate of max_HK1 (grid 2001 x 4001): {fm[0]:.7f} at p = {fm[1]:.4f}")
    if lam < 1:
        sys.exit("lam must be >= 1")
    NP = 64
    work = [iv.mpf([iv.mpf(i) / NP, iv.mpf(i + 1) / NP]) for i in range(NP)]
    done = 0; evals = 0; worst = None; finest = 1.0
    while work:
        P = work.pop()
        width = P.b - P.a
        ub, c = box_bound(P, max(iv.mpf("1e-5"), 2 * width))
        evals += c
        if ub < TARGET:
            done += 1
            worst = ub if worst is None or ub > worst else worst
        else:
            if width < iv.mpf("1e-9"):
                sys.exit(f"FAILED: box {P} has upper bound {ub} >= TARGET at minimal width")
            mid = (P.a + P.b) / 2
            work += [iv.mpf([P.a, mid.a]), iv.mpf([mid.a, P.b])]
            finest = min(finest, float(width) / 2)
    print(f"CERTIFIED: sup_(p,q)[g + Cf] <= {worst.b} < TARGET = {args[5]}")
    print(f"accepted p-boxes: {done}; interval evaluations: {evals}; finest p-width: {finest:.3g}; "
          f"time {time.time() - t0:.0f}s")
