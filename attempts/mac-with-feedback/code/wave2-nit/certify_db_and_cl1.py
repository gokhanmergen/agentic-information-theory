"""Rigorous mpmath.iv 2D interval branch-and-bound certificates for:
1) Tandon-Ulukus (Z = X1) Dependence-Balance Outer Bound on Kramer's channel Y = X1 + X2 + N:
     C_FB,sym(W_Kr) <= 0.45330...   (sum <= 0.90660...)  [NO cardinality assumption on T!]
2) Tandon-Ulukus (Z = X1) Dependence-Balance Outer Bound on W_{1/2} (Y = X_J):
     C_FB,sym(W_{1/2}) <= 0.31581... (sum <= 0.63162...) [NO cardinality assumption on T!]
3) Cover-Leung (k = 1) Sum-Rate Upper Bound on Kramer's channel Y = X1 + X2 + N:
     max_{R_CL^(1)}(R1 + R2) <= 0.87243...               [NO cardinality assumption on U!]
4) Exact analytical/interval comparison on W_{NUE} (non-Willems Block-Rank-1 channel):
     C_noFB,sum(W_NUE) < C_FB,sum(W_NUE) = max_{R_CL^(1)}(R1 + R2).

Soundness:
- Every real constant is constructed from exact integers/rationals inside mpmath.iv (50 digits).
- Binary entropy h(t) on [t0, t1] is enclosed using unimodality (increasing on [0, 1/2],
  decreasing on [1/2, 1]) with exact endpoint evaluation in mpmath.iv.
- Concave 1D functions g(b) = h(b/2) - b on [b0, b1] are enclosed using exact concavity:
  lower bound = min(g(b0), g(b1)), upper bound = intersection of tangent lines at b0, b1
  (or exact maximum at b* where g'(b*) = 0, i.e., (1 - b/2)/(b/2) = 4 => b* = 2/5 = 0.4!
  Even simpler: g(b) = h(b/2) - b is UNIMODAL on [0, 1] with unique maximum at b* = 2/5!).
- Wait: CHECK g'(b) = (1/2) log2((1 - b/2)/(b/2)) - 1 = 0 <=> (2 - b)/b = 4 <=> b = 2/5!
  YES!! g(b) is strictly increasing on [0, 2/5] and strictly decreasing on [2/5, 1]!!
  So g(b) on [b0, b1] ALSO has an EXACT unimodal enclosure (NO derivatives needed!!)!
"""
import time
import heapq
import numpy as np
from scipy.optimize import minimize, linprog
import mpmath as mp
from mpmath import iv


mp.mp.dps = 50
iv.dps = 50


def iv_lo(x):
    return mp.make_mpf(x._mpi_[0])


def iv_hi(x):
    return mp.make_mpf(x._mpi_[1])


def iv_h_pt(t):
    """Exact interval enclosure of binary entropy h(t) at an iv point t in [0, 1]."""
    if iv_lo(t) == 0 and iv_hi(t) == 0:
        return iv.mpf(0)
    if iv_lo(t) == 1 and iv_hi(t) == 1:
        return iv.mpf(0)
    ln2 = iv.log(iv.mpf(2))
    return -(t * iv.log(t) + (iv.mpf(1) - t) * iv.log(iv.mpf(1) - t)) / ln2


def iv_h_range(t0, t1):
    """Exact interval enclosure of {h(t) : t in [t0, t1]} using unimodality at 1/2."""
    half = mp.mpf("0.5")
    v0 = iv_h_pt(iv.mpf(t0))
    v1 = iv_h_pt(iv.mpf(t1))
    lo = min(iv_lo(v0), iv_lo(v1))
    if t0 <= half <= t1:
        hi = mp.mpf(1)
    else:
        hi = max(iv_hi(v0), iv_hi(v1))
    return iv.mpf([lo, hi])


def iv_g_pt(b):
    """g(b) = h(b/2) - b at an iv point b in [0, 1]."""
    return iv_h_pt(b / iv.mpf(2)) - b


def iv_g_range(b0, b1):
    """Exact interval enclosure of {g(b) = h(b/2) - b : b in [b0, b1]} using unimodality at 2/5.
    Proof: g'(b) = (1/2) log2((2 - b)/b) - 1.
    g'(b) > 0 iff (2 - b)/b > 4 iff b < 2/5; g'(b) < 0 iff b > 2/5.
    At b = 2/5: g(2/5) = h(1/5) - 2/5.
    """
    bstar = mp.mpf(2) / mp.mpf(5)
    v0 = iv_g_pt(iv.mpf(b0))
    v1 = iv_g_pt(iv.mpf(b1))
    lo = min(iv_lo(v0), iv_lo(v1))
    if b0 <= bstar <= b1:
        vs = iv_g_pt(iv.mpf(bstar))
        hi = max(iv_hi(v0), iv_hi(v1), iv_hi(vs))
    else:
        hi = max(iv_hi(v0), iv_hi(v1))
    return iv.mpf([lo, hi])


def iv_h_tangent(tm):
    """For concave h(t), return iv coefficients (alpha, beta) such that
    h(t) <= alpha + beta * t  for ALL t in [0, 1], tight at tm in (0, 1).
    Proof: h'(tm) = log2((1 - tm) / tm), so h(t) <= h(tm) + h'(tm)*(t - tm).
    """
    t = iv.mpf(tm)
    ln2 = iv.log(iv.mpf(2))
    slope = iv.log((iv.mpf(1) - t) / t) / ln2
    intercept = iv_h_pt(t) - slope * t
    return intercept, slope


def iv_g_tangent(bm):
    """For concave g(b) = h(b/2) - b, return iv coefficients (alpha, beta) such that
    g(b) <= alpha + beta * b  for ALL b in [0, 1], tight at bm in (0, 1).
    Proof: g'(bm) = (1/2) log2((2 - bm) / bm) - 1, g''(b) < 0 on (0, 1).
    """
    b = iv.mpf(bm)
    ln2 = iv.log(iv.mpf(2))
    slope = (iv.mpf(1) / iv.mpf(2)) * iv.log((iv.mpf(2) - b) / b) / ln2 - iv.mpf(1)
    intercept = iv_g_pt(b) - slope * b
    return intercept, slope


def iv_g1_tangent(bm):
    """For concave g1(b) = g(1 - b) = h((1 - b)/2) - (1 - b), return (alpha, beta) such that
    g(1 - b) <= alpha + beta * b for ALL b in [0, 1], tight at bm in (0, 1).
    """
    a_t, b_t = iv_g_tangent(mp.mpf(1) - bm)
    # g(1 - b) <= a_t + b_t * (1 - b) = (a_t + b_t) + (-b_t) * b
    return a_t + b_t, -b_t


def iv_bilinear_ub(c0, c1, c2, c3, a0, a1, b0, b1):
    """Exact upper bound of bilinear function c0 + c1*a + c2*b + c3*a*b on [a0,a1]x[b0,b1].
    A bilinear function on a rectangle attains its maximum at one of the four corners!
    """
    corners = [
        c0 + c1 * iv.mpf(a) + c2 * iv.mpf(b) + c3 * iv.mpf(a) * iv.mpf(b)
        for a in (a0, a1) for b in (b0, b1)
    ]
    return max(iv_hi(c) for c in corners)


def bnb_2d_upper_bound(box_ub_fn, eval_pt_fn, target_gap=1e-6, max_boxes=80000):
    """Best-first 2D interval branch-and-bound on [0, 1]^2.
    Returns certified upper bound `hi`, best point lower bound `lo`, and number of boxes processed.
    """
    zero, one = mp.mpf(0), mp.mpf(1)
    half = mp.mpf("0.5")
    ub0 = box_ub_fn(zero, one, zero, one)
    lo = eval_pt_fn(half, half)
    # Max-heap via negative float(ub), tie-broken by counter
    cnt = 0
    heap = [(-float(ub0), cnt, ub0, zero, one, zero, one)]
    boxes = 1

    while heap and boxes < max_boxes:
        neg_f, _, ub, a0, a1, b0, b1 = heapq.heappop(heap)
        if ub - lo <= target_gap:
            return ub, lo, boxes
        am = (a0 + a1) * half
        bm = (b0 + b1) * half
        val_m = eval_pt_fn(am, bm)
        if val_m > lo:
            lo = val_m
        if (a1 - a0) >= (b1 - b0):
            children = [(a0, am, b0, b1), (am, a1, b0, b1)]
        else:
            children = [(a0, a1, b0, bm), (a0, a1, bm, b1)]
        for ca0, ca1, cb0, cb1 in children:
            cub = box_ub_fn(ca0, ca1, cb0, cb1)
            boxes += 1
            cnt += 1
            heapq.heappush(heap, (-float(cub), cnt, cub, ca0, ca1, cb0, cb1))

    top_ub = max(item[2] for item in heap) if heap else lo
    return top_ub, lo, boxes


def certify_kramer_tu():
    """Certify Tandon-Ulukus (Z = X1) symmetric-rate outer bound on Kramer's channel Y = X1 + X2 + N.
    Phi_{w, al}(a, b) = w1*h(a) + (w2/2)*h(b) + (w3/2)*[ d0*(1 - a - b + 2ab) + d1*(a + b - 2ab) ]
                      = w1*h(a) + (w2/2)*h(b) + (w3/2)*[ d0 + (d1 - d0)*(a + b - 2ab) ]
    where d0 = 1 - (1/2) log2(1 - al^2), d1 = 1 - log2(1 + al).
    First find sharp rational (w1, w2, w3, al) numerically, then certify in mpmath.iv!
    """
    t0 = time.time()
    # Find sharp dual parameters on a fine grid first
    gs = np.linspace(0.0, 1.0, 201)
    A, B = np.meshgrid(gs, gs, indexing="ij")
    a_g, b_g = A.ravel(), B.ravel()
    with np.errstate(divide="ignore", invalid="ignore"):
        ha = np.where((a_g > 0) & (a_g < 1), -a_g * np.log2(a_g) - (1 - a_g) * np.log2(1 - a_g), 0.0)
        hb = np.where((b_g > 0) & (b_g < 1), -b_g * np.log2(b_g) - (1 - b_g) * np.log2(1 - b_g), 0.0)
    s_g = a_g + b_g - 2.0 * a_g * b_g  # P(X1 != X2)
    M = len(a_g)

    def lp_at_al(al):
        d0 = 1.0 - 0.5 * np.log2(1.0 - al * al)
        d1 = 1.0 - np.log2(1.0 + al)
        D_col = 0.5 * (d0 + (d1 - d0) * s_g)
        c_obj = [1.0, 0.0, 0.0, 0.0]
        A_ub = np.column_stack([-np.ones(M), ha, 0.5 * hb, D_col])
        A_eq = [[0.0, 1.0, 1.0, 1.0]]
        bounds = [(None, None), (0, 1), (0, 1), (0, 1)]
        res = linprog(c_obj, A_ub=A_ub, b_ub=np.zeros(M), A_eq=A_eq, b_eq=[1.0], bounds=bounds, method="highs")
        return res.fun, res.x[1:]

    best = (10.0, None, None)
    for al in np.linspace(0.354, 0.358, 41):
        v, w = lp_at_al(al)
        if v < best[0]:
            best = (v, al, w)
    _, al_f, w_f = best
    # Convert to exact rationals summing to 1!
    D = 100000
    n1 = int(round(w_f[0] * D))
    n2 = int(round(w_f[1] * D))
    n3 = D - n1 - n2
    al_num = int(round(al_f * D))

    w1 = iv.mpf(n1) / iv.mpf(D)
    w2 = iv.mpf(n2) / iv.mpf(D)
    w3 = iv.mpf(n3) / iv.mpf(D)
    al = iv.mpf(al_num) / iv.mpf(D)
    ln2 = iv.log(iv.mpf(2))
    d0 = iv.mpf(1) - (iv.mpf(1) / iv.mpf(2)) * iv.log(iv.mpf(1) - al * al) / ln2
    d1 = iv.mpf(1) - iv.log(iv.mpf(1) + al) / ln2
    # Bilinear part: (w3/2) * (d0 + (d1 - d0)*(a + b - 2ab))
    c0 = (w3 / iv.mpf(2)) * d0
    c1 = (w3 / iv.mpf(2)) * (d1 - d0)
    c2 = c1
    c3 = iv.mpf(-2) * c1

    def box_ub(a0, a1, b0, b1):
        am = (a0 + a1) * mp.mpf("0.5")
        bm = (b0 + b1) * mp.mpf("0.5")
        ia, sa = iv_h_tangent(am)
        ib, sb = iv_h_tangent(bm)
        # w1*(ia + sa*a) + (w2/2)*(ib + sb*b) + c0 + c1*a + c2*b + c3*a*b
        k0 = c0 + w1 * ia + (w2 / iv.mpf(2)) * ib
        k1 = c1 + w1 * sa
        k2 = c2 + (w2 / iv.mpf(2)) * sb
        return iv_bilinear_ub(k0, k1, k2, c3, a0, a1, b0, b1)

    def pt_lb(a, b):
        val = (w1 * iv_h_pt(iv.mpf(a)) + (w2 / iv.mpf(2)) * iv_h_pt(iv.mpf(b))
               + c0 + c1 * iv.mpf(a) + c2 * iv.mpf(b) + c3 * iv.mpf(a) * iv.mpf(b))
        return iv_lo(val)

    ub, lo, boxes = bnb_2d_upper_bound(box_ub, pt_lb, target_gap=mp.mpf("1e-9"), max_boxes=40000)
    print(f"[CERT 1: Kramer TU (Z=X1)] w=({n1}/{D}, {n2}/{D}, {n3}/{D}), al={al_num}/{D}")
    print(f"  CERTIFIED C_FB,sym(W_Kr) <= {mp.nstr(ub, 12)}  (sum <= {mp.nstr(2*ub, 12)})  "
          f"[lo={mp.nstr(lo, 10)}, boxes={boxes}, {time.time()-t0:.2f}s]", flush=True)
    return ub


def certify_kramer_cl1():
    """Certify Cover-Leung (k=1) sum-rate upper bound on Kramer's channel Y = X1 + X2 + N.
    In CL (k=1), A1 + A2 = (1/2) h(a) + (1/2) h(b), B <= E[D(W || r_al)].
    So max_{R_CL^(1)} (R1+R2) <= sup_{(a,b)} [ w*(h(a)+h(b))/2 + (1-w)*(d0 + (d1-d0)*(a+b-2ab)) ].
    """
    t0 = time.time()
    gs = np.linspace(0.0, 1.0, 201)
    A, B = np.meshgrid(gs, gs, indexing="ij")
    a_g, b_g = A.ravel(), B.ravel()
    with np.errstate(divide="ignore", invalid="ignore"):
        ha = np.where((a_g > 0) & (a_g < 1), -a_g * np.log2(a_g) - (1 - a_g) * np.log2(1 - a_g), 0.0)
        hb = np.where((b_g > 0) & (b_g < 1), -b_g * np.log2(b_g) - (1 - b_g) * np.log2(1 - b_g), 0.0)
    s_g = a_g + b_g - 2.0 * a_g * b_g
    M = len(a_g)

    def lp_at_al(al):
        d0 = 1.0 - 0.5 * np.log2(1.0 - al * al)
        d1 = 1.0 - np.log2(1.0 + al)
        D_col = d0 + (d1 - d0) * s_g
        c_obj = [1.0, 0.0, 0.0]
        A_ub = np.column_stack([-np.ones(M), 0.5 * (ha + hb), D_col])
        A_eq = [[0.0, 1.0, 1.0]]
        bounds = [(None, None), (0, 1), (0, 1)]
        res = linprog(c_obj, A_ub=A_ub, b_ub=np.zeros(M), A_eq=A_eq, b_eq=[1.0], bounds=bounds, method="highs")
        return res.fun, res.x[1]

    best = (10.0, None, None)
    for al in np.linspace(0.38, 0.44, 61):
        v, w = lp_at_al(al)
        if v < best[0]:
            best = (v, al, w)
    _, al_f, w_f = best
    D = 100000
    nw = int(round(w_f * D))
    al_num = int(round(al_f * D))
    w = iv.mpf(nw) / iv.mpf(D)
    w_comp = iv.mpf(D - nw) / iv.mpf(D)
    al = iv.mpf(al_num) / iv.mpf(D)
    ln2 = iv.log(iv.mpf(2))
    d0 = iv.mpf(1) - (iv.mpf(1) / iv.mpf(2)) * iv.log(iv.mpf(1) - al * al) / ln2
    d1 = iv.mpf(1) - iv.log(iv.mpf(1) + al) / ln2

    c0 = w_comp * d0
    c1 = w_comp * (d1 - d0)
    c2 = c1
    c3 = iv.mpf(-2) * c1

    def box_ub(a0, a1, b0, b1):
        am = (a0 + a1) * mp.mpf("0.5")
        bm = (b0 + b1) * mp.mpf("0.5")
        ia, sa = iv_h_tangent(am)
        ib, sb = iv_h_tangent(bm)
        wh = w / iv.mpf(2)
        k0 = c0 + wh * (ia + ib)
        k1 = c1 + wh * sa
        k2 = c2 + wh * sb
        return iv_bilinear_ub(k0, k1, k2, c3, a0, a1, b0, b1)

    def pt_lb(a, b):
        val = ((w / iv.mpf(2)) * (iv_h_pt(iv.mpf(a)) + iv_h_pt(iv.mpf(b)))
               + c0 + c1 * iv.mpf(a) + c2 * iv.mpf(b) + c3 * iv.mpf(a) * iv.mpf(b))
        return iv_lo(val)

    ub, lo, boxes = bnb_2d_upper_bound(box_ub, pt_lb, target_gap=mp.mpf("1e-9"), max_boxes=40000)
    print(f"[CERT 2: Kramer CL (k=1)] w={nw}/{D}, al={al_num}/{D}")
    print(f"  CERTIFIED max_{{R_CL^(1)}}(R1+R2) <= {mp.nstr(ub, 12)}  (sym <= {mp.nstr(ub/2, 12)})  "
          f"[lo={mp.nstr(lo, 10)}, boxes={boxes}, {time.time()-t0:.2f}s]", flush=True)
    return ub


def certify_whalf_tu():
    """Certify Tandon-Ulukus (Z = X1) symmetric-rate outer bound on W_{1/2} (Y = X_J).
    With r = (1/2, 1/2): D(W(.|00)||r) = D(W(.|11)||r) = 1, D(W(.|01)||r) = D(W(.|10)||r) = 0.
    So Phi_w(a, b) = w1*h(a) + w2*[(1-a)*g(b) + a*g(1-b)] + (w3/2)*[1 - a - b + 2ab],
    where g(b) = h(b/2) - b.
    Notice: for fixed b, (1-a)*g(b) + a*g(1-b) = g(b) + a*(g(1-b) - g(b)).
    On a box [a0, a1] x [b0, b1], we enclose g(b) in [gl, gu] and g(1-b) in [gl2, gu2],
    and use iv interval arithmetic for (1 - a_iv)*g_iv + a_iv*g2_iv (Wait: even sharper,
    write it as (1 - a)*g(b) + a*g(1-b) <= max((1-a0)*gu + a0*gu2, (1-a1)*gu + a1*gu2) since
    linear in a, and combine with bilinear term!).
    """
    t0 = time.time()
    gs = np.linspace(0.0, 1.0, 201)
    A, B = np.meshgrid(gs, gs, indexing="ij")
    a_g, b_g = A.ravel(), B.ravel()
    def h_safe(t):
        t = np.asarray(t, dtype=float)
        m = (t > 0) & (t < 1)
        s = np.where(m, t, 0.5)
        return np.where(m, -s * np.log2(s) - (1 - s) * np.log2(1 - s), 0.0)
    ha = h_safe(a_g)
    gb = h_safe(0.5 * b_g) - b_g
    g1b = h_safe(0.5 * (1 - b_g)) - (1 - b_g)
    A2 = (1 - a_g) * gb + a_g * g1b
    B_half = 0.5 * (1 - a_g - b_g + 2 * a_g * b_g)
    M = len(a_g)
    res = linprog([1.0, 0.0, 0.0, 0.0],
                  A_ub=np.column_stack([-np.ones(M), ha, A2, B_half]),
                  b_ub=np.zeros(M),
                  A_eq=[[0.0, 1.0, 1.0, 1.0]], b_eq=[1.0],
                  bounds=[(None, None), (0, 1), (0, 1), (0, 1)], method="highs")
    w_f = res.x[1:]
    D = 100000
    n1 = int(round(w_f[0] * D))
    n2 = int(round(w_f[1] * D))
    n3 = D - n1 - n2

    w1 = iv.mpf(n1) / iv.mpf(D)
    w2 = iv.mpf(n2) / iv.mpf(D)
    w3 = iv.mpf(n3) / iv.mpf(D)
    c0 = w3 / iv.mpf(2)
    c1 = -c0
    c2 = -c0
    c3 = w3

    def box_ub(a0, a1, b0, b1):
        am = (a0 + a1) * mp.mpf("0.5")
        bm = (b0 + b1) * mp.mpf("0.5")
        ia, sa = iv_h_tangent(am)
        ig0, sg0 = iv_g_tangent(bm)
        ig1, sg1 = iv_g1_tangent(bm)
        # w1*(ia + sa*a) + w2*[(1-a)*(ig0 + sg0*b) + a*(ig1 + sg1*b)] + c0 + c1*a + c2*b + c3*a*b
        # = (c0 + w1*ia + w2*ig0) + (c1 + w1*sa + w2*(ig1 - ig0))*a
        #   + (c2 + w2*sg0)*b + (c3 + w2*(sg1 - sg0))*a*b
        k0 = c0 + w1 * ia + w2 * ig0
        k1 = c1 + w1 * sa + w2 * (ig1 - ig0)
        k2 = c2 + w2 * sg0
        k3 = c3 + w2 * (sg1 - sg0)
        return iv_bilinear_ub(k0, k1, k2, k3, a0, a1, b0, b1)

    def pt_lb(a, b):
        ai, bi = iv.mpf(a), iv.mpf(b)
        val = (w1 * iv_h_pt(ai)
               + w2 * ((iv.mpf(1) - ai) * iv_g_pt(bi) + ai * iv_g_pt(iv.mpf(1) - bi))
               + c0 + c1 * ai + c2 * bi + c3 * ai * bi)
        return iv_lo(val)

    ub, lo, boxes = bnb_2d_upper_bound(box_ub, pt_lb, target_gap=mp.mpf("1e-9"), max_boxes=40000)
    print(f"[CERT 3: W_{{1/2}} TU (Z=X1)] w=({n1}/{D}, {n2}/{D}, {n3}/{D})")
    print(f"  CERTIFIED C_FB,sym(W_{{1/2}}) <= {mp.nstr(ub, 12)}  (sum <= {mp.nstr(2*ub, 12)})  "
          f"[lo={mp.nstr(lo, 10)}, boxes={boxes}, {time.time()-t0:.2f}s]", flush=True)
    return ub


def certify_wnue_separation():
    """Certify strict feedback gain C_noFB,sum(W_NUE) < C_FB,sum(W_NUE) = R_CL^(1)(W_NUE)
    for our Non-Willems Block-Rank-1 witness channel W_NUE:
      W(e | x1, x2) = (1/2) * (1/2)^{x1 + x2}   [rank-1 matrix M_e = (1/2) * [[1, 1/2], [1/2, 1/4]]!]
      W(x1 + x2 | x1, x2) = 1 - W(e | x1, x2)   [for y in {0, 1, 2}!]
    Check:
      - M_0 = [[1/2, 0], [0, 0]] (rank 1)
      - M_1 = [[0, 3/4], [3/4, 0]] (anti-diagonal: two 1x1 blocks)
      - M_2 = [[0, 0], [0, 7/8]] (rank 1)
      - M_e = [[1/2, 1/4], [1/4, 1/8]] = (1/2) * [1, 1/2]^T [1, 1/2] (rank 1, non-constant!)
    By our Block-Rank-1 Theorem, C_FB(W_NUE) = R_CL^(1)(W_NUE) EXACTLY!
    Here we certify:
      (1) Upper bound on C_noFB,sum(W_NUE) = max_{(a,b) in [0,1]^2} I(X1, X2; Y) via 2D iv branch-and-bound.
      (2) Lower bound on R_CL^(1)(W_NUE) via an explicit 2-atom U distribution evaluated in 50-digit iv.
    """
    t0 = time.time()
    # Exact channel probabilities as rationals:
    # W[00] = (1/2, 0, 0, 1/2), W[01] = (0, 3/4, 0, 1/4), W[10] = (0, 3/4, 0, 1/4), W[11] = (0, 0, 7/8, 1/8)
    W_np = np.array([
        [0.5, 0.0, 0.0, 0.5],
        [0.0, 0.75, 0.0, 0.25],
        [0.0, 0.75, 0.0, 0.25],
        [0.0, 0.0, 0.875, 0.125],
    ])
    # First find best product no-FB input and reference output pmf r for duality UB on max_{a,b} I(X1,X2;Y)!
    gs = np.linspace(0.0, 1.0, 401)
    A, B = np.meshgrid(gs, gs, indexing="ij")
    a_g, b_g = A.ravel(), B.ravel()
    P_g = np.column_stack([(1 - a_g) * (1 - b_g), (1 - a_g) * b_g, a_g * (1 - b_g), a_g * b_g])
    py_g = P_g @ W_np
    with np.errstate(divide="ignore", invalid="ignore"):
        H_fn = lambda X: np.where(X > 0, -X * np.log2(np.where(X > 0, X, 1.0)), 0.0).sum(-1)
    I_g = H_fn(py_g) - P_g @ H_fn(W_np)
    idx_best = np.argmax(I_g)
    r_best = py_g[idx_best]
    print(f"\n[CERT 4: W_NUE (Non-Willems Block-Rank-1)]")
    print(f"  Grid max no-FB sum-rate = {I_g[idx_best]:.8f} at (a,b)=({a_g[idx_best]:.4f}, {b_g[idx_best]:.4f}), r={np.round(r_best, 5)}")

    # Notice! For ANY product input p_{a,b}:
    # I(X1, X2; Y) <= E_{p_{a,b}}[ D(W(.|X1,X2) || r) ]  for ANY output pmf r!
    # Wait: E_{p_{a,b}}[ D ] is a BILINEAR function of (a, b) — its max over [0,1]^2 is AT A CORNER,
    # which would give max_x D(W_x || r) = coop bound (too loose for product inputs!).
    # Instead, enclose H(py) - E[H(W)] DIRECTLY on [a0,a1]x[b0,b1] in mpmath.iv!
    # For each y in {0, 1, 2, e}:
    #   py[0] = (1/2)(1-a)(1-b)
    #   py[1] = (3/4)(a(1-b) + (1-a)b)
    #   py[2] = (7/8)ab
    #   py[3] = (1/2)(1-a)(1-b) + (1/4)(a(1-b)+(1-a)b) + (1/8)ab = (1/2)(1 - a/2)(1 - b/2) !
    # Notice -t log2(t) is unimodal on [0, 1] with maximum at t = 1/e!
    inv_e = mp.exp(mp.mpf(-1))
    ln2 = iv.log(iv.mpf(2))

    def iv_phi_pt(t):
        if iv_lo(t) == 0 and iv_hi(t) == 0:
            return iv.mpf(0)
        return -t * iv.log(t) / ln2

    def iv_phi_range(t0, t1):
        v0 = iv_phi_pt(iv.mpf(t0))
        v1 = iv_phi_pt(iv.mpf(t1))
        lo = min(iv_lo(v0), iv_lo(v1))
        if t0 <= inv_e <= t1:
            hi = iv_hi(iv.mpf(1) / (iv.exp(iv.mpf(1)) * ln2))
        else:
            hi = max(iv_hi(v0), iv_hi(v1))
        return iv.mpf([lo, hi])

    def iv_bil_range(c0, c1, c2, c3, a0, a1, b0, b1):
        cs = [c0 + c1 * iv.mpf(a) + c2 * iv.mpf(b) + c3 * iv.mpf(a) * iv.mpf(b)
              for a in (a0, a1) for b in (b0, b1)]
        return max(mp.mpf(0), min(iv_lo(c) for c in cs)), min(mp.mpf(1), max(iv_hi(c) for c in cs))

    # Exact H(W_x)
    h00 = iv_h_pt(iv.mpf(1) / iv.mpf(2))
    h01 = iv_h_pt(iv.mpf(1) / iv.mpf(4))
    h11 = iv_h_pt(iv.mpf(1) / iv.mpf(8))
    hc0 = h00
    hc1 = h01 - h00
    hc2 = hc1
    hc3 = h00 - iv.mpf(2) * h01 + h11

    def box_ub_nofb(a0, a1, b0, b1):
        p0_lo, p0_hi = iv_bil_range(iv.mpf(1)/2, -iv.mpf(1)/2, -iv.mpf(1)/2, iv.mpf(1)/2, a0, a1, b0, b1)
        p1_lo, p1_hi = iv_bil_range(iv.mpf(0), iv.mpf(3)/4, iv.mpf(3)/4, -iv.mpf(3)/2, a0, a1, b0, b1)
        p2_lo, p2_hi = iv_bil_range(iv.mpf(0), iv.mpf(0), iv.mpf(0), iv.mpf(7)/8, a0, a1, b0, b1)
        p3_lo, p3_hi = iv_bil_range(iv.mpf(1)/2, -iv.mpf(1)/4, -iv.mpf(1)/4, iv.mpf(1)/8, a0, a1, b0, b1)
        hy_iv = (iv_phi_range(p0_lo, p0_hi) + iv_phi_range(p1_lo, p1_hi)
                 + iv_phi_range(p2_lo, p2_hi) + iv_phi_range(p3_lo, p3_hi))
        hcs = [hc0 + hc1 * iv.mpf(a) + hc2 * iv.mpf(b) + hc3 * iv.mpf(a) * iv.mpf(b)
               for a in (a0, a1) for b in (b0, b1)]
        hc_lo = min(iv_lo(c) for c in hcs)
        return iv_hi(hy_iv - iv.mpf(hc_lo))

    def pt_lb_nofb(a, b):
        ai, bi = iv.mpf(a), iv.mpf(b)
        p0 = (iv.mpf(1)/2) * (iv.mpf(1) - ai) * (iv.mpf(1) - bi)
        p1 = (iv.mpf(3)/4) * (ai * (iv.mpf(1) - bi) + (iv.mpf(1) - ai) * bi)
        p2 = (iv.mpf(7)/8) * ai * bi
        p3 = (iv.mpf(1)/2) * (iv.mpf(1) - ai/2) * (iv.mpf(1) - bi/2)
        hy = iv_phi_pt(p0) + iv_phi_pt(p1) + iv_phi_pt(p2) + iv_phi_pt(p3)
        hc = hc0 + hc1 * ai + hc2 * bi + hc3 * ai * bi
        return iv_lo(hy - hc)

    ub_nofb, lo_nofb, boxes = bnb_2d_upper_bound(box_ub_nofb, pt_lb_nofb, target_gap=mp.mpf("1e-6"), max_boxes=40000)
    print(f"  CERTIFIED C_noFB,sum(W_NUE) <= {mp.nstr(ub_nofb, 12)}  [lo={mp.nstr(lo_nofb, 10)}, boxes={boxes}]")

    W_3d = W_np.reshape(2, 2, 4)
    from cl_opt_fast import optimize_cl_fast
    res_cl = optimize_cl_fast(W_3d, k=1, nu=2, mode="sum", restarts=20, seed=77, maxiter=500)
    print(f"  Numerical CL (k=1) sum-rate = {res_cl['val']:.8f}, pu={np.round(res_cl['pu'], 4)}, "
          f"P1[:,1]={np.round(res_cl['P1'][:,1], 4)}, P2[:,1]={np.round(res_cl['P2'][:,1], 4)}")

    D = 10000
    pu_r = [iv.mpf(int(round(res_cl["pu"][0] * D))) / iv.mpf(D)]
    pu_r.append(iv.mpf(1) - pu_r[0])
    a_r = [iv.mpf(int(round(res_cl["P1"][u, 1] * D))) / iv.mpf(D) for u in range(2)]
    b_r = [iv.mpf(int(round(res_cl["P2"][u, 1] * D))) / iv.mpf(D) for u in range(2)]

    W_iv = [
        [iv.mpf(1)/2, iv.mpf(0), iv.mpf(0), iv.mpf(1)/2],
        [iv.mpf(0), iv.mpf(3)/4, iv.mpf(0), iv.mpf(1)/4],
        [iv.mpf(0), iv.mpf(3)/4, iv.mpf(0), iv.mpf(1)/4],
        [iv.mpf(0), iv.mpf(0), iv.mpf(7)/8, iv.mpf(1)/8],
    ]
    HW_iv = [h00, h01, h01, h11]

    Hcond = iv.mpf(0)
    H_Y_X2U = iv.mpf(0)
    H_Y_X1U = iv.mpf(0)
    py_tot = [iv.mpf(0)] * 4
    for u in range(2):
        au, bu = a_r[u], b_r[u]
        px = [(1 - au) * (1 - bu), (1 - au) * bu, au * (1 - bu), au * bu]
        for idx in range(4):
            Hcond += pu_r[u] * px[idx] * HW_iv[idx]
            for y in range(4):
                py_tot[y] += pu_r[u] * px[idx] * W_iv[idx][y]
        for x2, w_x2 in [(0, 1 - bu), (1, bu)]:
            qy = [(1 - au) * W_iv[x2][y] + au * W_iv[2 + x2][y] for y in range(4)]
            H_Y_X2U += pu_r[u] * w_x2 * sum(iv_phi_pt(q) for q in qy)
        for x1, w_x1 in [(0, 1 - au), (1, au)]:
            qy = [(1 - bu) * W_iv[2 * x1][y] + bu * W_iv[2 * x1 + 1][y] for y in range(4)]
            H_Y_X1U += pu_r[u] * w_x1 * sum(iv_phi_pt(q) for q in qy)
    HY = sum(iv_phi_pt(p) for p in py_tot)
    A1 = H_Y_X2U - Hcond
    A2 = H_Y_X1U - Hcond
    B = HY - Hcond
    lb_fb = min(iv_lo(A1 + A2), iv_lo(B))
    print(f"  CERTIFIED C_FB,sum(W_NUE) = R_CL^(1) >= {mp.nstr(lb_fb, 12)}  "
          f"(A1={mp.nstr(iv_lo(A1), 8)}, A2={mp.nstr(iv_lo(A2), 8)}, B={mp.nstr(iv_lo(B), 8)})")
    print(f"  CERTIFIED STRICT FEEDBACK GAIN: {mp.nstr(lb_fb - ub_nofb, 8)} > 0  [{time.time()-t0:.2f}s]", flush=True)
    assert lb_fb > ub_nofb


def certify_whalf_cl1():
    """Certify Cover-Leung (k=1) sum-rate upper bound on W_{1/2} (Y = X_J) to 9 digits!
    psi(a, b) = (1-b)g(a) + b g(1-a) + (1-a)g(b) + a g(1-b),   g(t) = h(t/2) - t.
    B <= E[D(W || r_{1/2})] = 1 - a - b + 2ab.
    Replacing g(a), g(1-a), g(b), g(1-b) by midpoint tangent lines yields an exact bilinear majorant!
    """
    t0 = time.time()
    gs = np.linspace(0.0, 1.0, 201)
    A, B = np.meshgrid(gs, gs, indexing="ij")
    a_g, b_g = A.ravel(), B.ravel()

    def h_safe(t):
        m = (t > 0) & (t < 1)
        s = np.where(m, t, 0.5)
        return np.where(m, -s * np.log2(s) - (1 - s) * np.log2(1 - s), 0.0)

    ga = h_safe(0.5 * a_g) - a_g
    g1a = h_safe(0.5 * (1 - a_g)) - (1 - a_g)
    gb = h_safe(0.5 * b_g) - b_g
    g1b = h_safe(0.5 * (1 - b_g)) - (1 - b_g)
    psi = (1 - b_g) * ga + b_g * g1a + (1 - a_g) * gb + a_g * g1b
    B_col = 1 - a_g - b_g + 2 * a_g * b_g
    M = len(a_g)
    res = linprog([1.0, 0.0, 0.0],
                  A_ub=np.column_stack([-np.ones(M), psi, B_col]),
                  b_ub=np.zeros(M),
                  A_eq=[[0.0, 1.0, 1.0]], b_eq=[1.0],
                  bounds=[(None, None), (0, 1), (0, 1)], method="highs")
    D = 100000
    nw = int(round(res.x[1] * D))
    w = iv.mpf(nw) / iv.mpf(D)
    wc = iv.mpf(D - nw) / iv.mpf(D)

    def box_ub(a0, a1, b0, b1):
        am = (a0 + a1) * mp.mpf("0.5")
        bm = (b0 + b1) * mp.mpf("0.5")
        iga0, sga0 = iv_g_tangent(am)
        iga1, sga1 = iv_g1_tangent(am)
        igb0, sgb0 = iv_g_tangent(bm)
        igb1, sgb1 = iv_g1_tangent(bm)
        # (1-b)*(iga0 + sga0*a) + b*(iga1 + sga1*a)
        #   = iga0 + sga0*a + (iga1 - iga0)*b + (sga1 - sga0)*a*b
        # (1-a)*(igb0 + sgb0*b) + a*(igb1 + sgb1*b)
        #   = igb0 + (igb1 - igb0)*a + sgb0*b + (sgb1 - sgb0)*a*b
        p0 = iga0 + igb0
        p1 = sga0 + (igb1 - igb0)
        p2 = (iga1 - iga0) + sgb0
        p3 = (sga1 - sga0) + (sgb1 - sgb0)
        k0 = w * p0 + wc
        k1 = w * p1 - wc
        k2 = w * p2 - wc
        k3 = w * p3 + iv.mpf(2) * wc
        return iv_bilinear_ub(k0, k1, k2, k3, a0, a1, b0, b1)

    def pt_lb(a, b):
        ai, bi = iv.mpf(a), iv.mpf(b)
        one = iv.mpf(1)
        psi_v = ((one - bi) * iv_g_pt(ai) + bi * iv_g_pt(one - ai)
                 + (one - ai) * iv_g_pt(bi) + ai * iv_g_pt(one - bi))
        val = w * psi_v + wc * (one - ai - bi + iv.mpf(2) * ai * bi)
        return iv_lo(val)

    ub, lo, boxes = bnb_2d_upper_bound(box_ub, pt_lb, target_gap=mp.mpf("1e-9"), max_boxes=40000)
    print(f"[CERT 3b: W_{{1/2}} CL (k=1)] w={nw}/{D}")
    print(f"  CERTIFIED max_{{R_CL^(1)}}(R1+R2) <= {mp.nstr(ub, 12)}  (sym <= {mp.nstr(ub/2, 12)})  "
          f"[lo={mp.nstr(lo, 10)}, boxes={boxes}, {time.time()-t0:.2f}s]", flush=True)
    return ub


if __name__ == "__main__":
    certify_kramer_tu()
    print()
    certify_kramer_cl1()
    print()
    certify_whalf_tu()
    print()
    certify_whalf_cl1()
    print()
    certify_wnue_separation()
