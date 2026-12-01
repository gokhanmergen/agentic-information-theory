"""High-precision (mpmath) analysis of the 4-mode linear-feedback code found by the optimiser:
    modes  beta, -beta  (user 1),  i*gamma (user 2),  -i*gamma (user 3).
Solves the two power equations p_1 = p_2 = P (p_3 = p_2 by symmetry), then checks which
cut-set constraints are tight at the code's own steady-state input covariance K_x.
Needs mpmath (venv).  Usage: python hp_family.py P"""
import sys
import mpmath as mp
mp.mp.dps = 50

def code(beta, gamma):
    lam = [mp.mpc(beta, 0), mp.mpc(-beta, 0), mp.mpc(0, gamma), mp.mpc(0, -gamma)]
    own = [0, 0, 1, 2]
    n = len(lam)
    M = mp.matrix(n, n)
    for p in range(n):
        for q in range(n):
            M[p, q] = 1 / (mp.conj(lam[p]) * lam[q] - 1)
    Kc = M ** -1
    Kx = mp.matrix(3, 3)
    for p in range(n):
        for q in range(n):
            Kx[own[p], own[q]] += Kc[p, q]
    rates = [2 * mp.log(beta, 2), mp.log(gamma, 2), mp.log(gamma, 2)]
    return Kx, rates

def schur_var(Q, S):
    Sc = [j for j in range(3) if j not in S]
    A = mp.matrix(len(S), len(S))
    for a, i in enumerate(S):
        for b, j in enumerate(S):
            A[a, b] = Q[i, j]
    if Sc:
        B = mp.matrix(len(S), len(Sc)); D = mp.matrix(len(Sc), len(Sc))
        for a, i in enumerate(S):
            for b, j in enumerate(Sc):
                B[a, b] = Q[i, j]
        for a, i in enumerate(Sc):
            for b, j in enumerate(Sc):
                D[a, b] = Q[i, j]
        A = A - B * D ** -1 * B.H
    return sum(A[a, b] for a in range(len(S)) for b in range(len(S)))

def f(Q, S):
    return mp.log(1 + mp.re(schur_var(Q, S)), 2) / 2

def solve(P, b0=1.165, g0=1.333):
    def eqs(b, g):
        Kx, _ = code(b, g)
        return [mp.re(Kx[0, 0]) - P, mp.re(Kx[1, 1]) - P]
    return mp.findroot(eqs, (mp.mpf(b0), mp.mpf(g0)))

if __name__ == '__main__':
    P = mp.mpf(sys.argv[1]) if len(sys.argv) > 1 else mp.mpf(1)
    b0 = float(sys.argv[2]) if len(sys.argv) > 2 else 1.165
    g0 = float(sys.argv[3]) if len(sys.argv) > 3 else 1.333
    sol = solve(P, b0, g0); beta, gamma = sol[0], sol[1]
    Kx, R = code(beta, gamma)
    print('beta =', mp.nstr(beta, 30), ' gamma =', mp.nstr(gamma, 30))
    print('max |Im Kx| =', mp.nstr(max(abs(mp.im(Kx[i, j])) for i in range(3) for j in range(3)), 5))
    print('Kx (real part):'); print(mp.nstr(Kx.apply(mp.re), 20))
    print('rates =', [mp.nstr(r, 25) for r in R])
    Qr = Kx.apply(mp.re)
    for S in [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]:
        lhs = sum(R[j] for j in S)
        print(S, 'f_S =', mp.nstr(f(Qr, S), 25), '  f_S - R_S =', mp.nstr(f(Qr, S) - lhs, 5))
