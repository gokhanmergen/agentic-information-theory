"""KKT certificate (50-digit arithmetic) that the rate point R*(P) of the 4-mode code
(beta,-beta | i gamma | -i gamma) is a boundary point of the cut-set region, and the
cone of weight vectors w for which it maximises w.R over the cut-set region.

Gradient of f_S(Q) = 1/2 log2(1 + u'Qu), u_S = 1, u_Sc = -Q_ScSc^{-1} Q_ScS 1 (envelope thm):
    grad f_S(Q) = u u' / (2 ln2 (1 + u'Qu)).
If y >= 0 is supported on cut-set constraints that are tight at (R*, Q*) and
    sum_S y_S grad f_S(Q*)  is diagonal  (its diagonal nu is then automatically >= 0),
then g_y = sum_S y_S f_S is concave with a supergradient Diag(nu) at Q*, so for every Q with
diag Q <= P:  g_y(Q) <= g_y(Q*) + sum_j nu_j (Q_jj - P) <= g_y(Q*) = w.R*,  w = A'y.
Hence max_{R in CS} w.R = w.R*  (weak LP duality), i.e. R* is w-optimal in C_FB.
Usage: python hp_kkt.py P [beta0 gamma0]"""
import sys, itertools
import mpmath as mp
from hp_family import code, solve, f
mp.mp.dps = 50
SETS = [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]

def u_vec(Q, S):
    Sc = [j for j in range(3) if j not in S]
    u = [mp.mpf(0)] * 3
    for j in S:
        u[j] = mp.mpf(1)
    if Sc:
        D = mp.matrix(len(Sc), len(Sc)); b = mp.matrix(len(Sc), 1)
        for a, i in enumerate(Sc):
            for c, j in enumerate(Sc):
                D[a, c] = Q[i, j]
            b[a] = sum(Q[i, k] for k in S)
        x = mp.lu_solve(D, b)
        for a, i in enumerate(Sc):
            u[i] = -x[a]
    return u

def grad_f(Q, S):
    u = u_vec(Q, S)
    quad = sum(u[a] * Q[a, b] * u[b] for a in range(3) for b in range(3))
    c = 1 / (2 * mp.log(2) * (1 + quad))
    return [[c * u[a] * u[b] for b in range(3)] for a in range(3)]

def analyse(P, b0=1.165, g0=1.333, verbose=True):
    sol = solve(P, b0, g0); beta, gamma = sol[0], sol[1]
    Kx, R = code(beta, gamma)
    Q = Kx.apply(mp.re)
    tight = [S for S in SETS if abs(f(Q, S) - sum(R[j] for j in S)) < mp.mpf(10) ** (-40)]
    G = [grad_f(Q, S) for S in tight]
    # off-diagonal stationarity rows
    Arows = [[g[a][b] for g in G] for (a, b) in [(0, 1), (0, 2), (1, 2)]]
    A = mp.matrix(Arows)
    if verbose:
        print('P =', P, ' beta =', mp.nstr(beta, 20), ' gamma =', mp.nstr(gamma, 20))
        print('R* =', [mp.nstr(r, 20) for r in R])
        print('Q*_12 = Q*_13 =', mp.nstr(Q[0, 1], 20), ' Q*_23 =', mp.nstr(Q[1, 2], 20))
        print('tight sets:', tight)
    # extreme rays of the cone {y >= 0 : A y = 0}: for 3 equations in 5 unknowns, rays have
    # support of size <= 4 with a 1-dim null space; enumerate supports of size 4 (and 3).
    rays = []
    n = len(tight)
    # null vector of a 3x4 matrix by cofactors (generic case: A has full rank 3)
    for supp in itertools.combinations(range(n), 4):
        cols = [[Arows[r][c] for r in range(3)] for c in supp]
        v = []
        for k in range(4):
            minor = mp.matrix([[cols[c][r] for c in range(4) if c != k] for r in range(3)])
            v.append((-1) ** k * mp.det(minor))
        if all(x > 0 for x in v) or all(x < 0 for x in v):
            v = [abs(x) for x in v]
            y = [mp.mpf(0)] * n
            for c, s_ in enumerate(supp):
                y[s_] = v[c]
            sc = max(y); y = [x / sc for x in y]
            res = max(abs(sum(Arows[r][c] * y[c] for c in range(n))) for r in range(3))
            w = [sum(y[c] for c in range(n) if j_ in tight[c]) for j_ in range(3)]
            w = [x / w[0] for x in w]
            rays.append((supp, y, w, res))
    if verbose:
        for supp, y, w, res in rays:
            print('  extreme ray supp', [tight[s] for s in supp], ' w/w1 =', [mp.nstr(x, 12) for x in w],
                  ' min y on supp =', mp.nstr(min(y[s] for s in supp) / max(y), 6), ' residual =', mp.nstr(res, 3))
    return beta, gamma, R, Q, tight, rays

if __name__ == '__main__':
    P = mp.mpf(sys.argv[1]) if len(sys.argv) > 1 else mp.mpf(1)
    b0 = float(sys.argv[2]) if len(sys.argv) > 2 else 1.165
    g0 = float(sys.argv[3]) if len(sys.argv) > 3 else 1.333
    analyse(P, b0, g0)
