"""Certified window for the feedback sum-capacity of the symmetric two-receiver
BSC broadcast channel with independent noises (and a BEC sanity check).

Upper bound (feedback-valid): Ozarow--Leung-type enhancement + El Gamal (1978).
  O1 = capacity region of the physically degraded BC  X -> (Y1,Y2) -> Y2
     = { R2 <= I(U;Y2), R1 <= I(X;Y1Y2|U) },   O2 = swap(O1)  (by symmetry).
  C_FB,sum <= max{R1+R2 : (R1,R2) in O1 cap O2} = 2 max{R : (R,R) in O1}
           <= 2 T(mu)/(1+mu)  for every mu >= 0,
  T(mu) = max_{p(u,x)} mu I(X;Y'|U) + I(U;Y2)
        = max_qbar [ H_{Y2}(qbar) + env g (qbar) ],  g(q) = mu F'(q) - H_{Y2}(q),
  F'(q) = I(X;Y') for X~Bern(q), env = upper concave envelope on [0,1].
All bounds use python-flint arb ball arithmetic; hull and maxima in exact rationals.

Lower comparisons: the no-feedback sum capacity (stochastically degraded =>
max I(X;Y1)), and the cooperative (cut-set) bound C_coop = max I(X;Y1,Y2).
Usage: python cert_ol_window.py      (no arguments; all parameters below)
"""
from fractions import Fraction as F
from flint import arb, fmpq, ctx
import sys
ctx.prec = 256
N_CELLS = 4000
LN2 = arb(2).log()

def A(fr): return arb(fmpq(fr.numerator, fr.denominator))
def ub(x):
    m, e = x.mid().man_exp(); rm, re = x.rad().man_exp()
    return F(int(m)) * F(2) ** int(e) + F(int(rm)) * F(2) ** int(re)
def lb(x):
    m, e = x.mid().man_exp(); rm, re = x.rad().man_exp()
    return F(int(m)) * F(2) ** int(e) - F(int(rm)) * F(2) ** int(re)

def outdist(W, q): return [(1 - q) * w0 + q * w1 for w0, w1 in zip(W[0], W[1])]
def Hent(W, q):          # output entropy (bits), arb ball, q rational
    s = arb(0)
    for t in outdist(W, q):
        if t != 0: s -= A(t) * A(t).log()
    return s / LN2
def dHent(W, q):         # derivative in q of output entropy; None if infinite
    s = arb(0)
    for t, w0, w1 in zip(outdist(W, q), W[0], W[1]):
        d = w1 - w0
        if d == 0: continue
        if t == 0: return None
        s -= A(d) * (A(t).log() + 1)
    return s / LN2
def condH(W):            # H(Y|X=0) (= H(Y|X=1) for the symmetric channels used)
    s = arb(0)
    for t in W[0]:
        if t != 0: s -= A(t) * A(t).log()
    return s / LN2

def concave_ub(W, a, b):
    """rigorous upper bound (rational) on max_{[a,b]} H_W(q); H_W concave in q."""
    cands = []
    da = dHent(W, a)
    if da is not None: cands.append(ub(Hent(W, a)) + max(ub(da), F(0)) * (b - a))
    db = dHent(W, b)
    if db is not None: cands.append(ub(Hent(W, b)) + max(-lb(db), F(0)) * (b - a))
    assert cands
    return min(cands)

def upper_hull(pts):
    hull = []
    for p in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (p[0] - x1) <= (p[1] - y1) * (x2 - x1): hull.pop()
            else: break
        hull.append(p)
    return hull
def hull_eval(hull, x):
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        if x1 <= x <= x2: return y1 + (y2 - y1) * (x - x1) / (x2 - x1)
    raise ValueError

def T_upper(Wp, W2, mu, N=N_CELLS):
    xs = [F(j, N) for j in range(N + 1)]
    cH2 = condH(Wp)                       # H(Y'|X)
    const_ub = ub(-A(mu) * cH2)           # upper bound of -mu H(Y'|X)
    H2_at = [Hent(W2, x) for x in xs]
    G = []
    for k in range(N):
        a, b = xs[k], xs[k + 1]
        up_Hp = concave_ub(Wp, a, b)
        min_H2_lb = min(lb(H2_at[k]), lb(H2_at[k + 1]))   # concave => min at endpoints
        G.append(mu * up_Hp + const_ub - min_H2_lb)
    V = [max(G[max(j - 1, 0)], G[min(j, N - 1)]) for j in range(N + 1)]
    hull = upper_hull(list(zip(xs, V)))
    E = [hull_eval(hull, x) for x in xs]
    best = None
    for k in range(N):
        val = concave_ub(W2, xs[k], xs[k + 1]) + max(E[k], E[k + 1])
        best = val if best is None or val > best else best
    return best

def bsc_pair(p):
    q = 1 - p
    Wp = [[q * q, q * p, p * q, p * p], [p * p, p * q, q * p, q * q]]   # Y'=(Y1,Y2)
    W2 = [[q, p], [p, q]]
    return Wp, W2
def bec_pair(e):  # Y' collapses to (x, or 'both erased'); erasures independent
    Wp = [[1 - e * e, 0, e * e], [0, 1 - e * e, e * e]]
    W2 = [[1 - e, 0, e], [0, 1 - e, e]]
    return Wp, W2

def h2(p): return (-A(p) * A(p).log() - A(1 - p) * A(1 - p).log()) / LN2

# lower value of the symmetric point of O1 via U~Bern(1/2), X = U xor Bern(alpha)
def O1_sym_lower(Wp, W2, alpha):
    # I(U;Y2) = H_{Y2}(1/2) - H_{Y2}(alpha);  I(X;Y'|U) = H_{Y'}(alpha) - H(Y'|X)
    r2 = Hent(W2, F(1, 2)) - Hent(W2, alpha)
    r1 = Hent(Wp, alpha) - condH(Wp)
    return min(lb(r2), lb(r1))

CASES = [  # (family, parameter, mu, alpha) ; mu, alpha from float search (ol_float.py)
    ("bsc", F(1, 100), F(963, 1000), None),
    ("bsc", F(1, 20), F(837, 1000), None),
    ("bsc", F(1, 10), F(722, 1000), None),
    ("bsc", F(1, 5), F(591, 1000), None),
    ("bsc", F(3, 10), F(532, 1000), None),
    ("bec", F(1, 2), F(2, 3), None),
]

def best_alpha(Wp, W2):
    lo, hi = F(0), F(1, 2)    # bisection on float proxy, then certified evaluation
    import math
    def fl(x): return float(x)
    def H(W, q): return -sum(t * math.log2(t) for t in ((1 - q) * a + q * b for a, b in zip(W[0], W[1])) if t > 0)
    cH = -sum(t * math.log2(t) for t in Wp[0] if t > 0)
    f = lambda al: (H(W2, .5) - H(W2, al)) - (H(Wp, al) - cH)
    a, b = 0.0, 0.5
    for _ in range(60):
        m = (a + b) / 2
        if f(m) > 0: a = m
        else: b = m
    return F(a).limit_denominator(10 ** 6)

if __name__ == "__main__":
    print("N_CELLS =", N_CELLS, " prec =", ctx.prec)
    for fam, p, mu, _ in CASES:
        Wp, W2 = (bsc_pair if fam == "bsc" else bec_pair)(p)
        Wp = [[F(t) for t in r] for r in Wp]; W2 = [[F(t) for t in r] for r in W2]
        T = T_upper(Wp, W2, mu)
        U_sum = 2 * T / (1 + mu)
        coop = Hent(Wp, F(1, 2)) - condH(Wp)       # max at q=1/2 (concave, symmetric)
        nf = (1 - h2(p)) if fam == "bsc" else (1 - A(p))
        al = best_alpha(Wp, W2)
        Lsym = 2 * O1_sym_lower(Wp, W2, al)
        print(f"{fam} p={p} mu={mu}")
        print(f"   certified C_FB,sum <= {float(U_sum):.6f}   (2*T_up/(1+mu), exact rational upper bound)")
        print(f"   OL-intersection sum >= {float(Lsym):.6f}   (binary-U point, alpha={al}; shows bound is nearly tight)")
        print(f"   cooperative bound C_coop in [{float(lb(coop)):.6f}, {float(ub(coop)):.6f}]")
        print(f"   no-feedback sum capacity in [{float(lb(nf)):.6f}, {float(ub(nf)):.6f}]")
        if fam == "bec":
            gt = 2 * (1 - p * p) / (2 + p)
            print(f"   Georgiadis-Tassiulas sum (exact) = {float(gt):.6f}; check U_sum >= GT: {U_sum >= gt}")
        print(f"   STRICT: U_sum < C_coop.lower : {U_sum < lb(coop)};  gap >= {float(lb(coop) - U_sum):.6f}")
        sys.stdout.flush()
