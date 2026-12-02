"""Re-derive p_curv of hypotheses/coherent-information-rank2-curvature-criterion.md.

kappa_P(w) = lambda_P^2 - 2 L*(w_I, w_P) - 2 L*(w_Q, w_R)   (closed form claimed in the hypothesis)
is compared with a direct second derivative (mpmath, 40 digits) of
    S(N^c(sigma_P(r))) - S(N(sigma_P(r)))   [nats]   at r = 0,
and p_curv is the root of max_P kappa_P(w(p)) on the depolarizing and two-Pauli rays.
We also scan ALL Bloch axes (not only X, Y, Z) at n = 1, since an orthonormal pair in C^2 is an arbitrary axis.

usage: python pcurv.py
"""
import mpmath as mp
import numpy as np

mp.mp.dps = 40
PAULI = {'I': mp.matrix([[1, 0], [0, 1]]), 'X': mp.matrix([[0, 1], [1, 0]]),
         'Y': mp.matrix([[0, -1j], [1j, 0]]), 'Z': mp.matrix([[1, 0], [0, -1]])}
ORD = ['I', 'X', 'Y', 'Z']


def Lstar(a, b):
    if a == 0 or b == 0:
        return mp.mpf(0)
    if a == b:
        return a
    return a * b * mp.log(a / b) / (a - b)


def kappa_formula(w, P):
    wd = dict(zip(ORD, w))
    Q, R = [x for x in 'XYZ' if x != P]
    lam = wd['I'] + wd[P] - wd[Q] - wd[R]
    return lam ** 2 - 2 * Lstar(wd['I'], wd[P]) - 2 * Lstar(wd[Q], wd[R])


def S(M):
    ev = mp.eighe(M)[0] if hasattr(mp, 'eighe') else mp.eigh(M)[0]
    return -mp.fsum([x * mp.log(x) for x in ev if x > mp.mpf(10) ** (-35)])


def outputs(w, rho):
    B = mp.zeros(2, 2)
    for a, wa in zip(ORD, w):
        B += wa * PAULI[a] * rho * PAULI[a]
    E = mp.zeros(4, 4)
    for i, a in enumerate(ORD):
        for j, b in enumerate(ORD):
            E[i, j] = mp.sqrt(w[i] * w[j]) * sum((PAULI[b] * PAULI[a] * rho)[t, t] for t in range(2))
    return B, E


def f_axis(w, nvec, r):
    rho = (PAULI['I'] + r * (nvec[0] * PAULI['X'] + nvec[1] * PAULI['Y'] + nvec[2] * PAULI['Z'])) / 2
    B, E = outputs(w, rho)
    return S(E) - S(B)          # = -I_c(sigma(r)) in nats


def kappa_direct(w, nvec, h=mp.mpf('1e-8')):
    return (f_axis(w, nvec, h) - 2 * f_axis(w, nvec, 0) + f_axis(w, nvec, -h)) / h ** 2


def ray(p, u):
    return [1 - p] + [p * x for x in u]


def pcurv(u):
    g = lambda p: max(kappa_formula(ray(p, u), P) for P in 'XYZ')
    return mp.findroot(g, (mp.mpf('0.15'), mp.mpf('0.45')), solver='anderson')


def phash(u):
    def H(p):
        w = ray(p, u)
        return 1 - mp.fsum([-x * mp.log(x, 2) for x in w if x > 0])
    return mp.findroot(H, (mp.mpf('0.1'), mp.mpf('0.3')), solver='anderson')


if __name__ == '__main__':
    U = {'depolarizing': [mp.mpf(1) / 3] * 3, 'two-Pauli (X,Z)': [mp.mpf(1) / 2, 0, mp.mpf(1) / 2]}
    for name, u in U.items():
        pc = pcurv(u)
        print(f'{name}: p_hash = {mp.nstr(phash(u), 12)}   p_curv = {mp.nstr(pc, 12)}')
        for p in [pc, mp.mpf('0.212') if 'depol' in name else mp.mpf('0.260')]:
            w = ray(p, u)
            for P, nv in zip('XYZ', [(1, 0, 0), (0, 1, 0), (0, 0, 1)]):
                kf = kappa_formula(w, P); kd = kappa_direct(w, nv)
                print(f'   p={mp.nstr(p, 8)} axis {P}: formula {mp.nstr(kf, 12)}  direct {mp.nstr(kd, 12)}')
        # all Bloch axes at the test point
        p = mp.mpf('0.212') if 'depol' in name else mp.mpf('0.260')
        w = ray(p, u)
        best = (-1e9, None)
        for th in np.linspace(0, np.pi, 37):
            for ph in np.linspace(0, 2 * np.pi, 73):
                nv = (mp.sin(th) * mp.cos(ph), mp.sin(th) * mp.sin(ph), mp.cos(th))
                k = kappa_direct(w, nv, h=mp.mpf('1e-6'))
                if k > best[0]:
                    best = (k, (float(th), float(ph)))
        print(f'   max over 37x73 Bloch axes of direct curvature at p={mp.nstr(p, 6)}: {mp.nstr(best[0], 10)} at (theta,phi)={best[1]}')
