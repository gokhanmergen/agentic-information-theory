"""The cut-set vertex C*(P) of the 3-user Gaussian MAC with feedback (equal powers, N = 1).

Ansatz (2<->3 symmetric, full power):  Q = [[P, a, a], [a, P, b], [a, b, P]],
with the six cut-set constraints {2},{3},{12},{13},{23},{123} tight:
    R2 = R3 = f_2(Q),   R1 = f_12(Q) - f_2(Q),
    F1(a, b) := f_23(Q) - 2 f_2(Q) = 0,      F2(a, b) := f_123(Q) - f_12(Q) - f_2(Q) = 0.
Solves (F1, F2) = 0 in 50-digit arithmetic, prints C*, the slack of the {1} constraint, the
dependence-balance slacks g_pi(Q*), and the cone of weights (1, l2, l3) for which (C*, Q*) is a
KKT point of the cut-set program (support = the six tight sets; 3 stationarity equations).

Usage: python vertex_hp.py P [a0 b0]"""
import sys, itertools
import mpmath as mp
mp.mp.dps = 50
SETS = [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]
TIGHT = [(1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]
PARTS = [((0,), (1,), (2,)), ((0,), (1, 2)), ((1,), (0, 2)), ((2,), (0, 1))]


def Qmat(P, a, b):
    return mp.matrix([[P, a, a], [a, P, b], [a, b, P]])


def u_vec(Q, S):
    Sc = [j for j in range(3) if j not in S]
    u = [mp.mpf(0)] * 3
    for j in S:
        u[j] = mp.mpf(1)
    if Sc:
        D = mp.matrix(len(Sc), len(Sc)); r = mp.matrix(len(Sc), 1)
        for x, i in enumerate(Sc):
            for y, j in enumerate(Sc):
                D[x, y] = Q[i, j]
            r[x] = sum(Q[i, k] for k in S)
        z = mp.lu_solve(D, r)
        for x, i in enumerate(Sc):
            u[i] = -z[x]
    return u


def cvar(Q, S):
    """Var(sum_S X | X_Sc) = u' Q u."""
    u = u_vec(Q, S)
    return sum(u[x] * Q[x, y] * u[y] for x in range(3) for y in range(3))


def f(Q, S):
    return mp.log(1 + cvar(Q, S), 2) / 2


def grad(Q, S):
    u = u_vec(Q, S)
    c = 1 / (2 * mp.log(2) * (1 + cvar(Q, S)))
    return [[c * u[x] * u[y] for y in range(3)] for x in range(3)]


def solve(P, a0=None, b0=None):
    P = mp.mpf(P)
    if a0 is None:
        a0, b0 = mp.mpf('0.28') * P, mp.mpf('0.35') * P
    F = lambda a, b: [f(Qmat(P, a, b), (1, 2)) - 2 * f(Qmat(P, a, b), (1,)),
                      f(Qmat(P, a, b), (0, 1, 2)) - f(Qmat(P, a, b), (0, 1)) - f(Qmat(P, a, b), (1,))]
    s = mp.findroot(F, (mp.mpf(a0), mp.mpf(b0)))
    return s[0], s[1]


def point(P, a, b):
    Q = Qmat(mp.mpf(P), a, b)
    r = f(Q, (1,)); s = f(Q, (0, 1)) - r
    return Q, [s, r, r]


def db_slacks(Q):
    full = (0, 1, 2); out = []
    for pi in PARTS:
        tot = f(Q, full)
        for G in pi:
            Gc = tuple(j for j in full if j not in G)
            tot -= f(Q, full) - f(Q, Gc)
        out.append(tot)
    return out


def kkt_rays(Q):
    """Extreme rays of {y >= 0 on TIGHT : sum_S y_S grad f_S(Q) is diagonal}, and their weights."""
    G = [grad(Q, S) for S in TIGHT]
    A = [[g[x][y] for g in G] for (x, y) in [(0, 1), (0, 2), (1, 2)]]
    rays = []
    for supp in itertools.combinations(range(6), 4):
        # cofactor null vector of the 3x4 submatrix
        v = []
        for k in range(4):
            cols = [supp[c] for c in range(4) if c != k]
            m = mp.matrix([[A[r][c] for c in cols] for r in range(3)])
            v.append((-1) ** k * mp.det(m))
        if all(t > 0 for t in v) or all(t < 0 for t in v):
            v = [abs(t) for t in v]
            y = [mp.mpf(0)] * 6
            for c, s_ in enumerate(supp):
                y[s_] = v[c]
            w = [sum(y[i] for i, S in enumerate(TIGHT) if j in S) for j in range(3)]
            rays.append(([TIGHT[s_] for s_ in supp], y, [t / w[0] for t in w]))
    return rays


if __name__ == '__main__':
    P = mp.mpf(sys.argv[1]) if len(sys.argv) > 1 else mp.mpf(1)
    a0 = mp.mpf(sys.argv[2]) if len(sys.argv) > 2 else None
    b0 = mp.mpf(sys.argv[3]) if len(sys.argv) > 3 else None
    a, b = solve(P, a0, b0)
    Q, R = point(P, a, b)
    print('P =', mp.nstr(P, 10), ' a = Q12 = Q13 =', mp.nstr(a, 25), ' b = Q23 =', mp.nstr(b, 25))
    print('eig(Q*) =', [mp.nstr(e, 10) for e in mp.eigsy(Q)[0]])
    print('C* = (R1, R2, R3) =', [mp.nstr(r, 20) for r in R], ' sum =', mp.nstr(sum(R), 20))
    for S in SETS:
        print('  slack', S, mp.nstr(f(Q, S) - sum(R[j] for j in S), 8))
    print('DB slacks g_pi(Q*) (>= 0 means C* survives the Gaussian DB bound):', [mp.nstr(g, 10) for g in db_slacks(Q)])
    rays = kkt_rays(Q)
    for supp, y, w in rays:
        print('  ray support', supp, ' weights (1, l2, l3) =', [mp.nstr(t, 15) for t in w])
