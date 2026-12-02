#!/usr/bin/env python3
"""
Certified ONE-LETTER weighted / common-message Marton values of the BSSC, with explicit dual
certificates (Claims 2-3 of the attempt file).

For a weight vector lam = (l0, l1, l2) >= 0 and a law P_{WUVX}, Marton's common-message region
(El Gamal-Kim Thm 8.4) is {R >= 0 : A R <= b(P)} with
    A = [[1,1,0],[1,0,1],[1,1,1],[1,1,1],[2,1,1]]   (rows: R0+R1, R0+R2, sum, sum, 2R0+R1+R2)
    b1 = I(WU;Y), b2 = I(WV;Z), b3 = I(WU;Y)+I(V;Z|W)-I(U;V|W),
    b4 = I(U;Y|W)+I(WV;Z)-I(U;V|W), b5 = I(WU;Y)+I(WV;Z)-I(U;V|W).
V1(lam) := sup_P max{lam.R : A R <= b(P), R >= 0}.

LOWER bound (primal certificate): an explicit rational scheme P (|W| <= 4, per w either
U = X, V const ["Y-branch"] or U const, V = X ["Z-branch"]) and an explicit rational R with
A R <= b(P) verified in interval arithmetic.

UPPER bound (dual certificate): rational y >= 0 with A^T y >= lam and min(y1,y2) = 0, and a
rational a.  With gam = y3+y4+y5, cY = y1+y3+y5, cZ = y2+y4+y5, bU = y1+gam, bV = y2+gam:
    V1(lam) <= E* + B*,
    E* = max_p [cY H_p(Y) + cZ H_p(Z) - a p],
    B* = max_q max{ psi_Y(q), psi_Z(q) },
    psi_Y(q) = -cY H_q(Y) - cZ H_q(Z) + bU I_q(X;Y) + a q,
    psi_Z(q) = -cY H_q(Y) - cZ H_q(Z) + bV I_q(X;Z) + a q,
(the two-branch formula for B* is AGN 2019 Thm 3 with delta1 = y1 or y2, delta0 = y5).
Both maxima are certified by an interval branch-and-bound on [0,1] (mpmath.iv, mean-value form).

BSSC: Y = Z-channel (0->0, 1->Unif), Z = S-channel (0->Unif, 1->1);
    H_q(Y) = h(q/2), H(Y|X) = q, H_q(Z) = h((1-q)/2), H(Z|X) = 1-q   (bits, q = P(X=1)).
"""
import json
import sys
import warnings
from fractions import Fraction as Fr

import numpy as np
from mpmath import iv, mp
from scipy.optimize import linprog, minimize

warnings.filterwarnings('ignore')
mp.prec = 113
iv.prec = 113

A_MAT = np.array([[1, 1, 0], [1, 0, 1], [1, 1, 1], [1, 1, 1], [2, 1, 1]], float)

WEIGHTS = [  # (l0, l1, l2)
    (0, 1, 1), (0, 1.25, 1), (0, 1.5, 1), (0, 2, 1), (0, 3, 1), (0, 5, 1),
    (1.25, 1, 1), (1.5, 1, 1), (2, 1, 1), (3, 1, 1), (2, 1.5, 1),
]


# ---------------------------------------------------------------------------------------
# float helpers
# ---------------------------------------------------------------------------------------
def hb(x):
    x = np.clip(np.asarray(x, float), 0, 1)
    with np.errstate(divide='ignore', invalid='ignore'):
        r = -x * np.log2(np.where(x > 0, x, 1)) - (1 - x) * np.log2(np.where(x < 1, 1 - x, 1))
    return r


def HY(q):  return hb(np.asarray(q) / 2)
def HZ(q):  return hb((1 - np.asarray(q)) / 2)
def IY(q):  return HY(q) - np.asarray(q)
def IZ(q):  return HZ(q) - (1 - np.asarray(q))


def coeffs(y, a):
    y1, y2, y3, y4, y5 = y
    gam = y3 + y4 + y5
    return dict(cY=y1 + y3 + y5, cZ=y2 + y4 + y5, bU=y1 + gam, bV=y2 + gam, a=a)


# f(q) = A h(q/2) + C h((1-q)/2) + D q + K  for each of E, psi_Y, psi_Z
def forms(cf):
    cY, cZ, bU, bV, a = cf['cY'], cf['cZ'], cf['bU'], cf['bV'], cf['a']
    return dict(E=(cY, cZ, -a, 0), psiY=(bU - cY, -cZ, a - bU, 0), psiZ=(-cY, bV - cZ, bV + a, -bV))


def fval(form, q):
    A, C, D, K = form
    q = np.asarray(q, float)
    return A * hb(q / 2) + C * hb((1 - q) / 2) + D * q + K


def fmax_float(form, n=200001):
    qs = np.linspace(0, 1, n)
    v = fval(form, qs)
    i = int(np.argmax(v))
    lo, hi = qs[max(i - 1, 0)], qs[min(i + 1, n - 1)]
    r = minimize(lambda x: -fval(form, np.clip(x[0], lo, hi)), [qs[i]], method='Nelder-Mead',
                 options={'xatol': 1e-15, 'fatol': 1e-17})
    x = float(np.clip(r.x[0], lo, hi))
    return max((float(v[i]), float(qs[i])), (float(fval(form, x)), x))


def ub_float(y, a):
    F = forms(coeffs(y, a))
    e = fmax_float(F['E'])
    by, bz = fmax_float(F['psiY']), fmax_float(F['psiZ'])
    return e[0] + max(by[0], bz[0]), e, by, bz


# ---------------------------------------------------------------------------------------
# dual: semi-infinite LP, solved by grid + cutting planes
# ---------------------------------------------------------------------------------------
def project_y(y, lam, variant):
    y = np.maximum(np.asarray(y, float), 0)
    y[1 if variant == 'Y' else 0] = 0.0
    defi = np.max(np.asarray(lam, float) - A_MAT.T @ y)
    if defi > 0:
        y[2] += defi                      # y3 enters all three dual constraints with coefficient 1
    return y


def polish_dual(lam, variant, y, a):
    """Local Nelder-Mead polish of the (convex) upper bound over feasible (y, a)."""
    obj = lambda v: ub_float(project_y(v[:5], lam, variant), v[5])[0]
    r = minimize(obj, np.concatenate([y, [a]]), method='Nelder-Mead',
                 options={'xatol': 1e-13, 'fatol': 1e-15, 'maxiter': 3000, 'maxfev': 3000})
    yb = project_y(r.x[:5], lam, variant)
    return ub_float(yb, r.x[5])[0], yb, r.x[5]


def solve_dual(lam, variant, rounds=12, tol=1e-12):
    """variant 'Y': y2 = 0 ; 'Z': y1 = 0.  Variables (y1..y5, a, s, t)."""
    grid = list(np.linspace(0, 1, 2001))
    pts_E, pts_B = list(grid), list(grid)
    best = None
    for _ in range(rounds):
        rows, rhs = [], []
        # s >= E(p) = (y1+y3+y5) HY + (y2+y4+y5) HZ - a p
        for p in pts_E:
            hy, hz = float(HY(p)), float(HZ(p))
            rows.append([hy, hz, hy, hz, hy + hz, -p, -1, 0]); rhs.append(0)
        # t >= psi_Y(q) = -(y1+y3+y5)HY - (y2+y4+y5)HZ + (y1+y3+y4+y5) IY + a q
        # t >= psi_Z(q) = ...                                + (y2+y3+y4+y5) IZ + a q
        for q in pts_B:
            hy, hz, iy, iz = float(HY(q)), float(HZ(q)), float(IY(q)), float(IZ(q))
            rows.append([-hy + iy, -hz, -hy + iy, -hz + iy, -hy - hz + iy, q, 0, -1]); rhs.append(0)
            rows.append([-hy, -hz + iz, -hy + iz, -hz + iz, -hy - hz + iz, q, 0, -1]); rhs.append(0)
        # A^T y >= lam  ->  -A^T y <= -lam
        AT = A_MAT.T
        for k in range(3):
            rows.append(list(-AT[k]) + [0, 0, 0]); rhs.append(-lam[k])
        bounds = [(0, None)] * 5 + [(-50, 50), (None, None), (None, None)]
        if variant == 'Y':
            bounds[1] = (0, 0)
        else:
            bounds[0] = (0, 0)
        res = linprog(np.array([0, 0, 0, 0, 0, 0, 1, 1.0]), A_ub=np.array(rows), b_ub=np.array(rhs),
                      bounds=bounds, method='highs')
        if res.status != 0:
            return None
        y, a = res.x[:5], res.x[5]
        ub, e, by, bz = ub_float(y, a)
        best = (ub, y, a, res.fun) if best is None or ub < best[0] else best
        if ub - res.fun < tol:
            break
        if _ == rounds - 1:
            break
        pts_E.append(e[1])
        pts_B += [by[1], bz[1]]
        # local refinement around maximisers
        for x0 in (e[1], by[1], bz[1]):
            for d in (1e-3, 1e-4, 1e-5, 1e-6):
                for xx in (x0 - d, x0 + d):
                    if 0 <= xx <= 1:
                        pts_E.append(xx); pts_B.append(xx)
    ub, y, a, lpv = best
    ub2, y2, a2 = polish_dual(lam, variant, y, a)
    if ub2 < ub:
        best = (ub2, y2, a2, lpv)
    return best


# ---------------------------------------------------------------------------------------
# primal: schemes with |W| = k, per-w branch
# ---------------------------------------------------------------------------------------
def bvec(pw, qw, br):
    pw, qw = np.asarray(pw, float), np.asarray(qw, float)
    p = float(pw @ qw)
    IWY = float(HY(p) - pw @ HY(qw))
    IWZ = float(HZ(p) - pw @ HZ(qw))
    IUY = float(sum(pw[i] * IY(qw[i]) for i in range(len(pw)) if br[i] == 'Y'))
    IVZ = float(sum(pw[i] * IZ(qw[i]) for i in range(len(pw)) if br[i] == 'Z'))
    return np.array([IWY + IUY, IWZ + IVZ, IWY + IUY + IVZ, IUY + IWZ + IVZ, IWY + IUY + IWZ + IVZ])


def lp_value(lam, b):
    res = linprog(-np.asarray(lam, float), A_ub=A_MAT, b_ub=b, bounds=[(0, None)] * 3, method='highs')
    return -res.fun, res.x


def dual_vertices(lam):
    """Vertices of {y >= 0 : A^T y >= lam}.  For b >= 0 the primal LP value is min_v v.b
    (LP duality; the recession cone of the dual is the nonnegative orthant since A >= 0)."""
    import itertools
    G = np.vstack([A_MAT.T, np.eye(5)])            # G y >= h
    h = np.concatenate([np.asarray(lam, float), np.zeros(5)])
    V = []
    for S in itertools.combinations(range(8), 5):
        M = G[list(S)]
        if abs(np.linalg.det(M)) < 1e-12:
            continue
        y = np.linalg.solve(M, h[list(S)])
        if np.all(G @ y >= h - 1e-12):
            V.append(y)
    return np.unique(np.round(np.array(V), 12), axis=0)


def primal_opt(lam, seeds, rng, nstarts=24, kmax=3):
    Vt = dual_vertices(lam)
    best = (-np.inf, None)
    for k in range(1, kmax + 1):
        for brs in range(2 ** k):
            br = ['Y' if (brs >> i) & 1 else 'Z' for i in range(k)]

            def obj(th):
                e = np.exp(th[:k] - th[:k].max())
                pw = e / e.sum()
                qw = 1 / (1 + np.exp(-th[k:]))
                return -float((Vt @ bvec(pw, qw, br)).min())

            starts = [rng.normal(size=2 * k) * 2 for _ in range(max(nstarts // (2 ** k), 3))]
            for sd in seeds:
                if len(sd) == k and [s[2] for s in sd] == br:
                    pw = np.array([s[0] for s in sd]); qw = np.clip([s[1] for s in sd], 1e-6, 1 - 1e-6)
                    starts.append(np.concatenate([np.log(pw), np.log(qw / (1 - qw))]))
            for th0 in starts:
                r = minimize(obj, th0, method='Nelder-Mead',
                             options={'xatol': 1e-12, 'fatol': 1e-15, 'maxiter': 8000, 'maxfev': 16000})
                r = minimize(obj, r.x, method='Nelder-Mead',
                             options={'xatol': 1e-13, 'fatol': 1e-16, 'maxiter': 8000, 'maxfev': 16000})
                if -r.fun > best[0]:
                    e = np.exp(r.x[:k] - r.x[:k].max())
                    best = (-r.fun, (list(e / e.sum()), list(1 / (1 + np.exp(-r.x[k:]))), br))
    return best


# ---------------------------------------------------------------------------------------
# interval certification
# ---------------------------------------------------------------------------------------
def ivh_point(x):
    """h(x) in bits for an exact rational/float point x in [0,1], as an interval."""
    if x == 0 or x == 1:
        return iv.mpf(0)
    X = iv.mpf(x) if not isinstance(x, Fr) else iv.mpf(x.numerator) / x.denominator
    return -(X * iv.log(X) + (1 - X) * iv.log(1 - X)) / iv.log(2)


def ivh_range(t0, t1):
    """enclosure of h on [t0,t1] subset [0,1/2] (h increasing there)."""
    lo, hi = ivh_point(t0), ivh_point(t1)
    return iv.mpf([lo.a, hi.b])


def F_enclose(form, q0, q1):
    """Enclosure of f on [q0,q1] (rationals), f = A h(q/2) + C h((1-q)/2) + D q + K."""
    A, C, D, K = [iv.mpf(x.numerator) / x.denominator if isinstance(x, Fr) else iv.mpf(x) for x in form]
    Q = iv.mpf([iv_fr(q0).a, iv_fr(q1).b])
    hq = ivh_range(q0 / 2, q1 / 2)
    h1q = ivh_range((1 - q1) / 2, (1 - q0) / 2)
    naive = A * hq + C * h1q + D * Q + K
    if q0 == 0 or q1 == 1:
        return naive
    m = (q0 + q1) / 2
    fm = F_point(form, m)
    ln2 = iv.log(2)
    der = (A / 2) * iv.log((2 - Q) / Q) / ln2 - (C / 2) * iv.log((1 + Q) / (1 - Q)) / ln2 + D
    Mq = iv.mpf(m.numerator) / m.denominator
    mv = fm + der * (Q - Mq)
    lo, hi = max(naive.a, mv.a), min(naive.b, mv.b)
    return iv.mpf([lo, hi])


def F_point(form, q):
    A, C, D, K = [iv.mpf(x.numerator) / x.denominator if isinstance(x, Fr) else iv.mpf(x) for x in form]
    Q = iv.mpf(q.numerator) / q.denominator
    return A * ivh_point(q / 2) + C * ivh_point((1 - q) / 2) + D * Q + K


def certify_max(form, tol=Fr(1, 10 ** 12), max_boxes=200000, q_hint=None):
    """Rigorous [lo, hi] for max_{q in [0,1]} f(q)."""
    cands = [Fr(0), Fr(1)] + ([Fr(q_hint).limit_denominator(10 ** 15)] if q_hint is not None else [])
    lo = max(F_point(form, c).a for c in cands)
    stack = [(Fr(0), Fr(1))]
    hi_acc = None
    n = 0
    while stack:
        q0, q1 = stack.pop()
        n += 1
        if n > max_boxes:
            raise RuntimeError("box budget exceeded")
        enc = F_enclose(form, q0, q1)
        m = (q0 + q1) / 2
        lo = max(lo, F_point(form, m).a)
        if enc.b <= lo + mp.mpf(tol.numerator) / tol.denominator:
            hi_acc = enc.b if hi_acc is None else max(hi_acc, enc.b)
            continue
        stack += [(q0, m), (m, q1)]
    return lo, max(hi_acc, lo), n


def to_fr(x, den=10 ** 15):
    return Fr(float(x)).limit_denominator(den)


def certify_upper(y, a, lam):
    """Rationalise (y, a), then REPAIR exact dual feasibility (A^T y >= lam, y >= 0,
    min(y1,y2) = 0) in exact rational arithmetic before certifying the bound.  (A first version
    skipped the repair; the independent Arb checker caught the resulting tiny infeasibility.)"""
    yq = [max(to_fr(v), Fr(0)) for v in y]
    if min(yq[0], yq[1]) > 0:
        yq[0 if yq[0] < yq[1] else 1] = Fr(0)
    lamq = [Fr(x).limit_denominator(10 ** 6) for x in lam]
    AT = [[1, 1, 1, 1, 2], [1, 0, 1, 1, 1], [0, 1, 1, 1, 1]]
    defi = max(l - sum(c * v for c, v in zip(row, yq)) for row, l in zip(AT, lamq))
    if defi > 0:
        yq[2] += defi                       # y3 has coefficient 1 in all three dual constraints
    assert min(yq) >= 0 and min(yq[0], yq[1]) == 0
    assert all(sum(c * v for c, v in zip(row, yq)) >= l for row, l in zip(AT, lamq))
    aq = to_fr(a)
    cf = coeffs(yq, aq)
    F = forms(cf)
    fl = ub_float([float(v) for v in yq], float(aq))
    eL, eH, n1 = certify_max(F['E'], q_hint=fl[1][1])
    yL, yH, n2 = certify_max(F['psiY'], q_hint=fl[2][1])
    zL, zH, n3 = certify_max(F['psiZ'], q_hint=fl[3][1])
    return yq, aq, (eH + max(yH, zH)).b, dict(E=(float(eL), float(eH)), psiY=(float(yL), float(yH)),
                                         psiZ=(float(zL), float(zH)), boxes=n1 + n2 + n3,
                                         argE=fl[1][1], argY=fl[2][1], argZ=fl[3][1])


def iv_fr(x):
    return iv.mpf(x.numerator) / x.denominator


def certify_lower(lam, scheme, R):
    """Interval check that rational R satisfies A R <= b(P) for the rational scheme P."""
    pw, qw, br = scheme
    pwq = [to_fr(v, 10 ** 12) for v in pw]
    pwq[-1] = 1 - sum(pwq[:-1])
    assert min(pwq) >= 0
    qwq = [min(max(to_fr(v, 10 ** 12), Fr(0)), Fr(1)) for v in qw]
    p = sum(a * b for a, b in zip(pwq, qwq))
    hY = lambda q: ivh_point(q / 2)
    hZ = lambda q: ivh_point((1 - q) / 2)
    IWY = hY(p) - sum((iv_fr(pwq[i]) * hY(qwq[i]) for i in range(len(pwq))), iv.mpf(0))
    IWZ = hZ(p) - sum((iv_fr(pwq[i]) * hZ(qwq[i]) for i in range(len(pwq))), iv.mpf(0))
    IUY = sum((iv_fr(pwq[i]) * (hY(qwq[i]) - iv_fr(qwq[i])) for i in range(len(pwq)) if br[i] == 'Y'), iv.mpf(0))
    IVZ = sum((iv_fr(pwq[i]) * (hZ(qwq[i]) - iv_fr(1 - qwq[i])) for i in range(len(pwq)) if br[i] == 'Z'), iv.mpf(0))
    b = [IWY + IUY, IWZ + IVZ, IWY + IUY + IVZ, IUY + IWZ + IVZ, IWY + IUY + IWZ + IVZ]
    Rq = [max(to_fr(r, 10 ** 12) - Fr(1, 10 ** 11), Fr(0)) for r in R]
    lhs = [Rq[0] + Rq[1], Rq[0] + Rq[2], sum(Rq), sum(Rq), 2 * Rq[0] + Rq[1] + Rq[2]]
    ok = all(iv_fr(l).b <= bb.a for l, bb in zip(lhs, b))
    val = sum(Fr(l).limit_denominator(10 ** 6) * r for l, r in zip(lam, Rq))
    return ok, val, (pwq, qwq, br), Rq


def one_weight(args):
    widx, lam = args
    rng = np.random.default_rng([20261201, widx])
    lam_f = [float(x) for x in lam]
    duals = [solve_dual(lam_f, v) for v in ('Y', 'Z')]
    duals = [d for d in duals if d is not None]
    ub, y, a, lpv = min(duals, key=lambda d: d[0])
    # seeds for the primal from the dual maximisers
    _, e, by, bz = ub_float(y, a)
    seeds = [[(0.5, by[1], 'Y'), (0.5, bz[1], 'Z')], [(0.5, bz[1], 'Z'), (0.5, by[1], 'Y')],
             [(1.0, by[1], 'Y')], [(1.0, bz[1], 'Z')]]
    pv, scheme = primal_opt(lam_f, seeds, rng, nstarts=12, kmax=2)
    if ub - pv > 1e-7:                     # adaptive: allow |W| = 3 only if needed
        pv3, scheme3 = primal_opt(lam_f, seeds, rng, nstarts=12, kmax=3)
        if pv3 > pv:
            pv, scheme = pv3, scheme3
    R = lp_value(lam_f, bvec(*scheme))[1]
    yq, aq, UBcert, info = certify_upper(y, a, lam)
    ok, LBcert, sch_q, Rq = certify_lower(lam_f, scheme, R)
    lamq = [Fr(x).limit_denominator(10 ** 6) for x in lam]
    assert all(float(l) == float(x) for l, x in zip(lamq, lam))     # weights exactly representable
    gap = float(UBcert) - float(LBcert)
    cf = coeffs(yq, aq)
    rec = dict(lam=lam, dual_feasible_exact=True, float_dual=ub, float_primal=pv, lp_lower=lpv,
               y=[str(v) for v in yq], a=str(aq),
               c2=dict(kY=str(cf['cY']), kZ=str(cf['cZ']), bU=str(cf['bU']), bV=str(cf['bV']),
                       bUV=str(yq[2] + yq[3] + yq[4]), a=str(aq)),
               UB_cert=float(UBcert), LB_cert=float(LBcert), LB_ok=ok, gap=gap,
               scheme=dict(pw=[str(v) for v in sch_q[0]], qw=[str(v) for v in sch_q[1]], br=sch_q[2]),
               R=[str(r) for r in Rq], R_float=[float(r) for r in Rq], info=info)
    line = (f"lam={lam}: certified V1 in [{float(LBcert):.12f}, {float(UBcert):.12f}]  gap={gap:.2e}  "
            f"LB_ok={ok}  R={[round(float(r), 9) for r in Rq]}  scheme br={sch_q[2]} "
            f"pw={[round(float(v), 6) for v in sch_q[0]]} qw={[round(float(v), 6) for v in sch_q[1]]}  "
            f"y={[round(float(v), 6) for v in yq]} a={float(aq):.6f}  boxes={info['boxes']}")
    return widx, rec, line


def main(outpath, nproc=6):
    import warnings
    from multiprocessing import Pool
    warnings.filterwarnings('ignore')
    with Pool(nproc) as pool:
        out = pool.map(one_weight, list(enumerate(WEIGHTS)))
    out.sort(key=lambda t: t[0])
    for _, _, line in out:
        print(line, flush=True)
    print(f"max certified gap = {max(r['gap'] for _, r, _ in out):.2e};  all LB feasible = "
          f"{all(r['LB_ok'] for _, r, _ in out)}")
    with open(outpath, 'w') as f:
        json.dump([r for _, r, _ in out], f, indent=1)


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else 'out/one_letter_certs.json',
         int(sys.argv[2]) if len(sys.argv) > 2 else 6)
