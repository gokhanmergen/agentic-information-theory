"""Interval-arithmetic (mpmath.iv) verification of the KKT certificate for the 4-mode code.

1. A box B around the 50-digit root (beta0, gamma0) of the power equations p1 = p2 = P is shown,
   by the (preconditioned) Poincare-Miranda theorem, to contain an exact root.
2. For ALL (beta, gamma) in B, interval evaluation gives Q = Kx(beta, gamma) (real; Im Kx = 0 is
   proved analytically), the gradients of the 5 cut-set functions tight at (R*, Q) (tightness is
   an exact identity, proved analytically), the 3x5 off-diagonal stationarity matrix A, and the
   cofactor null vectors y of the two 4-column supports.  If every entry of y is a positive
   interval, then at the exact root A y = 0 holds exactly with y > 0, which is the KKT certificate.
3. The enclosures of lam = w_2/w_1 at the two extreme rays are printed.
Usage: python iv_verify.py P"""
import sys
import mpmath as mp
from mpmath import iv
from hp_kkt import analyse
mp.mp.dps = 50; iv.dps = 50

def ivc(x):
    return iv.mpc(x.real, x.imag) if isinstance(x, complex) else x

def solve_herm(M, B):
    """Gaussian elimination without pivoting (M Hermitian positive definite) on interval matrices
    given as lists; returns M^{-1} B."""
    n = len(M); m = len(B[0])
    A = [row[:] + brow[:] for row, brow in zip(M, B)]
    for k in range(n):
        piv = A[k][k]
        for i in range(k + 1, n):
            fac = A[i][k] / piv
            for j in range(k, n + m):
                A[i][j] = A[i][j] - fac * A[k][j]
    X = [[None] * m for _ in range(n)]
    for i in reversed(range(n)):
        for j in range(m):
            s = A[i][n + j]
            for k in range(i + 1, n):
                s = s - A[i][k] * X[k][j]
            X[i][j] = s / A[i][i]
    return X

def Kx_iv(beta, gamma):
    zero = iv.mpf(0)
    lam = [iv.mpc(beta, zero), iv.mpc(-beta, zero), iv.mpc(zero, gamma), iv.mpc(zero, -gamma)]
    own = [0, 0, 1, 2]
    M = [[1 / (iv.mpc(lp.real, -lp.imag) * lq - 1) for lq in lam] for lp in lam]
    E = [[iv.mpc(1 if own[p] == j else 0, 0) for j in range(3)] for p in range(4)]
    Z = solve_herm(M, E)                       # M^{-1} E   (4x3)
    K = [[sum((E[p][i] * Z[p][j] for p in range(4)), iv.mpc(0, 0)) for j in range(3)] for i in range(3)]
    return K

def u_vec(Q, S):
    Sc = [j for j in range(3) if j not in S]
    u = [iv.mpf(0)] * 3
    for j in S:
        u[j] = iv.mpf(1)
    if len(Sc) == 1:
        a = Sc[0]; u[a] = -sum((Q[a][k] for k in S), iv.mpf(0)) / Q[a][a]
    elif len(Sc) == 2:
        a, b = Sc
        det = Q[a][a] * Q[b][b] - Q[a][b] * Q[b][a]
        ra = sum((Q[a][k] for k in S), iv.mpf(0)); rb = sum((Q[b][k] for k in S), iv.mpf(0))
        u[a] = -(Q[b][b] * ra - Q[a][b] * rb) / det
        u[b] = -(-Q[b][a] * ra + Q[a][a] * rb) / det
    return u

def grad_offdiag(Q, S):
    u = u_vec(Q, S)
    quad = sum((u[a] * Q[a][b] * u[b] for a in range(3) for b in range(3)), iv.mpf(0))
    c = 1 / (2 * iv.log(2) * (1 + quad))
    return [c * u[a] * u[b] for (a, b) in [(0, 1), (0, 2), (1, 2)]]

def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))

TIGHT = [(0,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]

def verify(P, delta=mp.mpf(10) ** -25):
    beta0, gamma0, R, Qc, tight, rays = analyse(mp.mpf(P), verbose=False)
    assert tight == TIGHT, tight
    Pv = iv.mpf(P)
    def F(b, g):
        K = Kx_iv(b, g)
        return [K[0][0].real - Pv, K[1][1].real - Pv]
    # Jacobian (floating) for preconditioning
    h = mp.mpf(10) ** -20
    def Fm(b, g):
        from hp_family import code
        K, _ = code(b, g); return [mp.re(K[0, 0]) - P, mp.re(K[1, 1]) - P]
    J = mp.matrix(2, 2)
    for k, (db, dg) in enumerate([(h, 0), (0, h)]):
        fp = Fm(beta0 + db, gamma0 + dg); fm = Fm(beta0 - db, gamma0 - dg)
        J[0, k] = (fp[0] - fm[0]) / (2 * h); J[1, k] = (fp[1] - fm[1]) / (2 * h)
    C = J ** -1
    Cv = [[iv.mpf(C[i, j]) for j in range(2)] for i in range(2)]
    def G(b, g):
        f = F(b, g); return [Cv[0][0] * f[0] + Cv[0][1] * f[1], Cv[1][0] * f[0] + Cv[1][1] * f[1]]
    # Poincare-Miranda in the coordinates t, (beta, gamma) = x0 + J^{-1} t, t in [-delta, delta]^2,
    # with each face subdivided into NSUB pieces to control interval dependency.
    NSUB = 512
    def x_of(t1, t2):
        return (iv.mpf(beta0) + Cv[0][0] * t1 + Cv[0][1] * t2, iv.mpf(gamma0) + Cv[1][0] * t1 + Cv[1][1] * t2)
    def Gt(t1, t2):
        b, g = x_of(t1, t2); return G(b, g)
    d = iv.mpf(delta); ok = True
    pieces = [iv.mpf([-delta + 2 * delta * k / NSUB, -delta + 2 * delta * (k + 1) / NSUB]) for k in range(NSUB)]
    for tp in pieces:
        ok &= Gt(-d, tp)[0].b < 0 and Gt(d, tp)[0].a > 0
        ok &= Gt(tp, -d)[1].b < 0 and Gt(tp, d)[1].a > 0
    # the box in (beta, gamma) that contains the image of the t-square
    bI, gI = x_of(iv.mpf([-delta, delta]), iv.mpf([-delta, delta]))
    print(f'P={mp.nstr(P, 6)}: Poincare-Miranda sign conditions (t-box half-width {mp.nstr(delta, 3)}, {NSUB} pieces per face): {ok}')
    # interval KKT on the whole box
    K = Kx_iv(bI, gI)
    Q = [[K[i][j].real for j in range(3)] for i in range(3)]
    cols = [grad_offdiag(Q, S) for S in TIGHT]          # 5 columns, each 3 entries
    results = []
    import itertools
    for supp in itertools.combinations(range(5), 4):
        cs = [cols[s] for s in supp]
        v = []
        for k in range(4):
            minor = [[cs[c][r] for c in range(4) if c != k] for r in range(3)]
            v.append((-1) ** k * det3(minor))
        sign = 1 if v[0].a > 0 else -1
        if not (all(x.a > 0 for x in v) or all(x.b < 0 for x in v)):
            continue
        v = [sign * x for x in v]
        pos = all(x.a > 0 for x in v)
        y = {TIGHT[s]: v[c] for c, s in enumerate(supp)}
        w = [sum((y[S] for S in y if j in S), iv.mpf(0)) for j in range(3)]
        lam = w[1] / w[0]
        results.append((supp, pos, lam))
        print(f'   support {[TIGHT[s] for s in supp]}: all y > 0 (interval) = {pos};  lam = w2/w1 in [{mp.nstr(mp.mpf(lam.a), 15)}, {mp.nstr(mp.mpf(lam.b), 15)}];  |w2 - w3| <= {mp.nstr(mp.mpf(abs(w[1]-w[2]).b), 3)}')
    print(f'   positive extreme rays found: {len(results)} (expect 2)')
    return ok and len(results) == 2 and all(r[1] for r in results)

if __name__ == '__main__':
    for P in sys.argv[1:]:
        print("VERIFIED" if verify(mp.mpf(P)) else "NOT VERIFIED")
