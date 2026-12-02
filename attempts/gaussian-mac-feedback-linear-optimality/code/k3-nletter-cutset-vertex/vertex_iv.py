"""Interval-arithmetic certificate (python-flint / Arb ball arithmetic) for the cut-set vertex C*(P).

Setting: 3-user Gaussian MAC with feedback, equal powers P, noise N = 1, rates in bits/real use.
Cut-set functions f_S(Q) = 1/2 log2(1 + v_S(Q)), v_S(Q) = Var(sum_{j in S} X_j | X_{S^c}), X ~ N(0, Q).

Q*(P) = [[P,a,a],[a,P,b],[a,b,P]] where (a, b) solves (exponentiated, denominators cleared)
    F1: 1 + v_23 = (1 + v_2)^2          (f_23 = 2 f_2)
    F2: 1 + v_123 = (1 + v_12)(1 + v_2) (f_123 = f_12 + f_2)
and C* = (f_12 - f_2, f_2, f_2).  By construction the six cut-set constraints
{2},{3},{12},{13},{23},{123} are tight at (C*, Q*) (exact identities, using the 2<->3 symmetry of Q*).

The script proves, in ball arithmetic:
  1. Krawczyk: the box X = [a0 +- d] x [b0 +- d] contains a unique root of (F1, F2).
  2. Q* is positive definite for every point of X; s* := f_1(Q*) - C*_1 > 0 (the {1} constraint is
     slack, which is also the dependence-balance slack g_{1|23}); 1 + alpha > 0, where alpha is the
     coefficient of X1 in E[X3 | X1, X2] (needed by the synergy lemma).
  3. KKT cone, symmetric directions w = (1, lam, lam): with y_2 = y_3, y_12 = y_13 the off-diagonal
     stationarity conditions sum_S y_S d f_S / d q_ab = 0 (a != b) are 2 equations in 4 unknowns;
     the script finds the strictly positive extreme rays (3-element supports) by cross products,
     and encloses lam = w_2 / w_1 on each.  Every lam strictly between the two ray values has a
     multiplier y > 0 on all six tight sets.
  4. nu_j = d g_y / d q_jj > 0 for both rays, and the Hessian of g_y = sum_S y_S f_S (in the 6
     coordinates of a symmetric Q) is negative definite at Q* for both rays (interval Cholesky of
     -H), hence for every convex combination.  Consequently Q* is the unique maximiser of
     g_y(Q) - sum_j nu_j Q_jj over PSD Q (concave + strict local max), and C* is the unique
     maximiser of w.R over the cut-set region for every lam in the open interval.
  5. (Non-symmetric directions) the extreme rays of the full 3-dimensional KKT cone (4-element
     supports among the six tight sets, cofactor null vectors), with their weight enclosures.

Usage: python vertex_iv.py P1 P2 ...       (P given as decimal strings; exact rationals are used)"""
import sys, itertools
from fractions import Fraction
import sympy as sp
import mpmath as mp
from flint import arb, ctx

ctx.prec = 400
mp.mp.dps = 80

# ---------------------------------------------------------------- symbolic set-up (exact)
q11, q22, q33, q12, q13, q23 = QV = sp.symbols('q11 q22 q33 q12 q13 q23')
QS = sp.Matrix([[q11, q12, q13], [q12, q22, q23], [q13, q23, q33]])
SETS = [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]
TIGHT = [(1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]
OFF = [(0, 1), (0, 2), (1, 2)]           # q12, q13, q23 are QV[3], QV[4], QV[5]
OFFIDX = {(0, 1): 3, (0, 2): 4, (1, 2): 5}


def v_expr(S):
    Sc = [j for j in range(3) if j not in S]
    one = sp.ones(len(S), 1)
    A = QS.extract(list(S), list(S))
    if Sc:
        B = QS.extract(list(S), Sc); D = QS.extract(Sc, Sc)
        A = A - B * D.inv() * B.T
    return sp.together((one.T * A * one)[0, 0])


VEXPR = {S: v_expr(S) for S in SETS}
GRAD = {S: [sp.diff(VEXPR[S], x) for x in QV] for S in SETS}
HESS = {S: [[sp.diff(GRAD[S][i], x) for x in QV] for i in range(6)] for S in SETS}
_fn = lambda e: sp.lambdify(QV, e, modules=[{}, 'math'])  # pure arithmetic -> works on arb
VF = {S: _fn(VEXPR[S]) for S in SETS}
GF = {S: [_fn(g) for g in GRAD[S]] for S in SETS}
HF = {S: [[_fn(h) for h in row] for row in HESS[S]] for S in SETS}
LN2 = arb(2).log()


def qargs(P, a, b):
    return (P, P, P, a, a, b)


def f_val(S, args):
    return (1 + VF[S](*args)).log() / (2 * LN2)


def f_grad(S, args):
    v = VF[S](*args)
    return [g(*args) / (2 * LN2 * (1 + v)) for g in GF[S]]


def f_hess(S, args):
    v = VF[S](*args)
    dv = [g(*args) for g in GF[S]]
    return [[(HF[S][i][j](*args) / (1 + v) - dv[i] * dv[j] / (1 + v) ** 2) / (2 * LN2)
             for j in range(6)] for i in range(6)]


# ---------------------------------------------------------------- the polynomial system
A_, B_, P_ = sp.symbols('a b P')
sub = {q11: P_, q22: P_, q33: P_, q12: A_, q13: A_, q23: B_}
v2, v12, v23, v123 = [sp.together(VEXPR[S].subs(sub)) for S in [(1,), (0, 1), (1, 2), (0, 1, 2)]]
F1 = sp.numer(sp.together((1 + v23) - (1 + v2) ** 2))
F2 = sp.numer(sp.together((1 + v123) - (1 + v12) * (1 + v2)))
JF = [[sp.diff(F, x) for x in (A_, B_)] for F in (F1, F2)]
F_fn = [sp.lambdify((A_, B_, P_), F, modules=[{}, 'math']) for F in (F1, F2)]
J_fn = [[sp.lambdify((A_, B_, P_), e, modules=[{}, 'math']) for e in row] for row in JF]


def ball(x, r):
    return arb(mp.nstr(x, 70), mp.nstr(r, 5))


def certify(Pstr, verbose=True):
    P_exact = Fraction(Pstr)
    Pa = arb(P_exact.numerator) / arb(P_exact.denominator)
    Pm = mp.mpf(P_exact.numerator) / P_exact.denominator
    # high-precision root (floating), then Krawczyk in ball arithmetic
    Ff = lambda a, b: [F_fn[0](a, b, Pm), F_fn[1](a, b, Pm)]
    # robust start: the log form (f_23 - 2 f_2, f_123 - f_12 - f_2) from (0.28 P, 0.35 P), then polish
    vf = lambda S, a, b: VF[S](Pm, Pm, Pm, a, a, b)
    Flog = lambda a, b: [mp.log(1 + vf((1, 2), a, b)) - 2 * mp.log(1 + vf((1,), a, b)),
                         mp.log(1 + vf((0, 1, 2), a, b)) - mp.log(1 + vf((0, 1), a, b)) - mp.log(1 + vf((1,), a, b))]
    r0 = mp.findroot(Flog, (mp.mpf('0.28') * Pm, mp.mpf('0.35') * Pm))
    root = mp.findroot(Ff, (r0[0], r0[1]))
    a0, b0 = root[0], root[1]
    J0 = mp.matrix([[J_fn[i][j](a0, b0, Pm) for j in range(2)] for i in range(2)])
    C = J0 ** -1
    Cb = [[arb(mp.nstr(C[i, j], 70)) for j in range(2)] for i in range(2)]
    d = mp.mpf(10) ** -40
    ok_kraw = False
    for _ in range(3):
        aX, bX = ball(a0, d), ball(b0, d)
        am, bm = arb(mp.nstr(a0, 70)), arb(mp.nstr(b0, 70))
        Fm = [F_fn[i](am, bm, Pa) for i in range(2)]
        JX = [[J_fn[i][j](aX, bX, Pa) for j in range(2)] for i in range(2)]
        M = [[(1 if i == j else 0) - sum(Cb[i][k] * JX[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
        dx = [aX - am, bX - bm]
        Kr = [[am, bm][i] - sum(Cb[i][k] * Fm[k] for k in range(2)) + sum(M[i][k] * dx[k] for k in range(2))
              for i in range(2)]
        rad = arb(mp.nstr(d, 30))
        inside = all(abs(Kr[i] - [am, bm][i]) < rad for i in range(2))   # K(X) in int(X)
        if inside:
            ok_kraw = True
            break
        d *= 10
    a, b = aX, bX
    args = qargs(Pa, a, b)
    # 2. PD, C*, slack, alpha
    detQ = Pa ** 3 - Pa * b ** 2 - 2 * a ** 2 * (Pa - b)
    pd = (Pa > 0) and (Pa ** 2 - a ** 2 > 0) and (detQ > 0)
    f = {S: f_val(S, args) for S in SETS}
    R1 = f[(0, 1)] - f[(1,)]; R2 = f[(1,)]
    sstar = f[(0,)] - R1
    alpha = a * (Pa - b) / (Pa ** 2 - a ** 2)
    out = {'P': Pstr, 'krawczyk': ok_kraw, 'a': a, 'b': b, 'PD': pd, 'R1': R1, 'R2': R2,
           'sum': R1 + 2 * R2, 'sstar': sstar, 'sstar_pos': sstar > 0, 'one_plus_alpha_pos': 1 + alpha > 0}
    # 3. symmetric KKT rays
    G = {S: f_grad(S, args) for S in SETS}
    cols = {'y2': [G[(1,)][i] + G[(2,)][i] for i in (3, 5)],
            'y12': [G[(0, 1)][i] + G[(0, 2)][i] for i in (3, 5)],
            'y23': [G[(1, 2)][i] for i in (3, 5)],
            'y123': [G[(0, 1, 2)][i] for i in (3, 5)]}
    names = ['y2', 'y12', 'y23', 'y123']
    rays = []
    for supp in itertools.combinations(names, 3):
        c = [cols[s] for s in supp]
        # null vector of the 2x3 matrix with columns c: cross product of its two rows
        r0 = [c[k][0] for k in range(3)]; r1 = [c[k][1] for k in range(3)]
        nv = [r0[1] * r1[2] - r0[2] * r1[1], r0[2] * r1[0] - r0[0] * r1[2], r0[0] * r1[1] - r0[1] * r1[0]]
        if all(x > 0 for x in nv) or all(x < 0 for x in nv):
            nv = [x if nv[0] > 0 else -x for x in nv]
            y = {s: arb(0) for s in names}
            for s, x in zip(supp, nv):
                y[s] = x
            w1 = 2 * y['y12'] + y['y123']
            w2 = y['y2'] + y['y12'] + y['y23'] + y['y123']
            yfull = {(1,): y['y2'], (2,): y['y2'], (0, 1): y['y12'], (0, 2): y['y12'], (1, 2): y['y23'],
                     (0, 1, 2): y['y123']}
            chk = ray_checks(yfull, G, args)
            rays.append(dict(support=supp, lam=w2 / w1, **chk))
    out['sym_rays'] = rays
    # 5. full (non-symmetric) cone
    A3 = [[G[S][OFFIDX[e]] for S in TIGHT] for e in OFF]
    full = []
    for supp in itertools.combinations(range(6), 4):
        v = []
        for k in range(4):
            cs = [supp[c] for c in range(4) if c != k]
            m = [[A3[r][c] for c in cs] for r in range(3)]
            det3 = (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                    + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
            v.append((-1) ** k * det3)
        if all(x > 0 for x in v) or all(x < 0 for x in v):
            v = [x if v[0] > 0 else -x for x in v]
            y = [arb(0)] * 6
            for c, s_ in enumerate(supp):
                y[s_] = v[c]
            w = [sum((y[i] for i, S in enumerate(TIGHT) if j in S), arb(0)) for j in range(3)]
            chk = ray_checks({S: y[i] for i, S in enumerate(TIGHT)}, G, args)
            full.append(dict(support=[TIGHT[s_] for s_ in supp], w=[w[1] / w[0], w[2] / w[0]], **chk))
    out['full_rays'] = full
    if verbose:
        report(out)
    return out


def ray_checks(yfull, G, args):
    """For multipliers y (dict over TIGHT): off-diagonal stationarity (enclosure contains 0, exact by
    construction of the null vector), nu_j = d g_y / d q_jj > 0, and Hessian of g_y negative definite."""
    gy = [sum((yfull[S] * G[S][i] for S in TIGHT), arb(0)) for i in range(6)]
    nu_pos = all(gy[i] > 0 for i in range(3))
    stationary = all(gy[i].contains(0) for i in range(3, 6))
    Hs = {S: f_hess(S, args) for S in TIGHT}
    H = [[sum((yfull[S] * Hs[S][i][j] for S in TIGHT), arb(0)) for j in range(6)] for i in range(6)]
    nd = chol_pd([[-H[i][j] for j in range(6)] for i in range(6)])
    return {'nu_pos': nu_pos, 'stationary': stationary, 'hess_nd': nd}


def chol_pd(M):
    """Interval Cholesky: True iff every pivot is a certainly-positive ball (=> M positive definite
    for every matrix in the enclosure)."""
    n = len(M); L = [[arb(0)] * n for _ in range(n)]
    for j in range(n):
        s = M[j][j] - sum((L[j][k] ** 2 for k in range(j)), arb(0))
        if not s > 0:
            return False
        L[j][j] = s.sqrt()
        for i in range(j + 1, n):
            L[i][j] = (M[i][j] - sum((L[i][k] * L[j][k] for k in range(j)), arb(0))) / L[j][j]
    return True


def s(x, n=16):
    return x.str(n, radius=False)


def report(o):
    print(f"P = {o['P']}:  Krawczyk unique root: {o['krawczyk']}   Q* PD: {o['PD']}")
    print(f"   a = Q12 = Q13 = {s(o['a'], 20)}   b = Q23 = {s(o['b'], 20)}")
    print(f"   C* = ({s(o['R1'])}, {s(o['R2'])}, {s(o['R2'])})   sum = {s(o['sum'])}")
    print(f"   s* = f_1(Q*) - C*_1 = {s(o['sstar'], 12)}  (> 0: {o['sstar_pos']});  1 + alpha > 0: {o['one_plus_alpha_pos']}")
    for r in o['sym_rays']:
        lam = r['lam']
        print(f"   symmetric ray {r['support']}: lam in [{lam.lower().str(15, radius=False)}, {lam.upper().str(15, radius=False)}]"
              f"   stationary: {r['stationary']}  nu > 0: {r['nu_pos']}  Hessian ND: {r['hess_nd']}")
    for r in o['full_rays']:
        print(f"   full-cone ray {r['support']}: (1, {s(r['w'][0], 12)}, {s(r['w'][1], 12)})"
              f"   stationary: {r['stationary']}  nu > 0: {r['nu_pos']}  Hessian ND: {r['hess_nd']}")
    good = (o['krawczyk'] and o['PD'] and o['sstar_pos'] and o['one_plus_alpha_pos'] and len(o['sym_rays']) == 2
            and all(r['nu_pos'] and r['stationary'] and r['hess_nd'] for r in o['sym_rays'] + o['full_rays']))
    print('   CERTIFIED' if good else '   NOT CERTIFIED')


if __name__ == '__main__':
    for Pstr in sys.argv[1:]:
        certify(Pstr)
