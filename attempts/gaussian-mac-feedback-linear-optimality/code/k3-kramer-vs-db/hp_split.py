"""Split variant of the 4-mode code: user 1 additionally sends an independent Gaussian codeword
of power q (decoded last, after the feedback part).  The feedback part runs over noise 1+q.
   powers:  (1+q) Kx_11 + q = P,   (1+q) Kx_22 = (1+q) Kx_33 = P
   rates :  R1 = 2 log2 beta + 1/2 log2(1+q),  R2 = R3 = log2 gamma
   input covariance  Q = (1+q) Kx + diag(q,0,0).
For a grid of q, solve for (beta, gamma), list the tight cut-set constraints at Q and the
KKT cone of weights (1, lam, lam) for which the point is cut-set optimal (50-digit arithmetic).
Usage: python hp_split.py P q1 q2 ... """
import sys, itertools
import mpmath as mp
from hp_family import code, f
from hp_kkt import grad_f, SETS
mp.mp.dps = 50

def point(P, q, b0, g0):
    q = mp.mpf(q)
    def eqs(b, g):
        Kx, _ = code(b, g)
        return [(1 + q) * mp.re(Kx[0, 0]) + q - P, (1 + q) * mp.re(Kx[1, 1]) - P]
    sol = mp.findroot(eqs, (mp.mpf(b0), mp.mpf(g0)))
    b, g = sol[0], sol[1]
    Kx, R = code(b, g)
    Q = mp.matrix(3, 3)
    for i in range(3):
        for j in range(3):
            Q[i, j] = (1 + q) * mp.re(Kx[i, j])
    Q[0, 0] += q
    R = [R[0] + mp.log(1 + q, 2) / 2, R[1], R[2]]
    return b, g, Q, R

def cone(Q, R):
    tight = [S for S in SETS if abs(f(Q, S) - sum(R[j] for j in S)) < mp.mpf(10) ** (-35)]
    G = [grad_f(Q, S) for S in tight]
    Arows = [[g[a][b] for g in G] for (a, b) in [(0, 1), (0, 2), (1, 2)]]
    n = len(tight); rays = []
    for k in range(1, min(n, 4) + 1):
        for supp in itertools.combinations(range(n), k):
            sub = mp.matrix([[Arows[r][c] for c in supp] for r in range(3)])
            # null space: solve via normal equations with one coordinate fixed
            if k == 1:
                if max(abs(sub[r, 0]) for r in range(3)) < mp.mpf(10) ** (-35):
                    v = [mp.mpf(1)]
                else:
                    continue
            else:
                Asub = mp.matrix([[sub[r, c] for c in range(k - 1)] for r in range(3)])
                rhs = mp.matrix([-sub[r, k - 1] for r in range(3)])
                try:
                    sol = mp.qr_solve(Asub, rhs)
                except (ZeroDivisionError, ValueError):
                    continue
                x, res = sol
                if res > mp.mpf(10) ** (-35):
                    continue
                v = [x[c] for c in range(k - 1)] + [mp.mpf(1)]
            if all(t > mp.mpf(10) ** (-30) for t in v):
                y = [mp.mpf(0)] * n
                for c, s_ in enumerate(supp):
                    y[s_] = v[c]
                w = [sum(y[c] for c in range(n) if j in tight[c]) for j in range(3)]
                rays.append(([tight[s] for s in supp], [x / w[0] for x in w]))
    return tight, rays

if __name__ == '__main__':
    P = mp.mpf(sys.argv[1]); qs = [mp.mpf(v) for v in sys.argv[2:]]
    b0, g0 = 1.165, 1.333
    if P < 0.5:
        b0, g0 = 1.0658, 1.134
    for q in qs:
        b, g, Q, R = point(P, q, b0, g0); b0, g0 = b, g
        tight, rays = cone(Q, R)
        lams = sorted(set(mp.nstr(w[1], 8) for _, w in rays if abs(w[1] - w[2]) < mp.mpf(10) ** (-25)))
        print('P', P, 'q', mp.nstr(q, 6), 'R', [mp.nstr(r, 10) for r in R], 'tight', tight, 'symmetric-ray lambdas', lams)
