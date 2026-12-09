# Exact-arithmetic certificate that  G(psi) = [S(BS)-S(ES)] + [S(BP)-S(EP)] > 0
# for the two-Pauli channel T_p at a RATIONAL point p = 8t^2/(2+t^2)^2, where
#   sqrt(p/2) = a = 2t/(2+t^2),  sqrt(1-p) = b = (2-t^2)/(2+t^2)   (both rational).
# psi is a Gaussian-rational vector on R (x) P (x) S (x) A (dims 2, d, d, 2).
#
# Method.  All four marginals M are Hermitian with entries in Q(i); their characteristic polynomials
# have rational coefficients (computed exactly by Faddeev-LeVerrier).  Each eigenvalue is bracketed by
# an exact sign change of the characteristic polynomial at rational points (so each disjoint bracket
# holds >= 1 eigenvalue); eigenvalues below 1e-8 are lumped and controlled by the exact trace = 1
# and positivity (see entropy_bounds).  Entropy terms
# eta(x) = -x log2 x are then bounded on each bracket (eta is monotone on [0,1/e] and [1/e,1]); the
# floating-point log is padded by 1e-12 per term, far above libm error.
#
# Usage: python3 certify.py witness.json
import json, sys, math
from fractions import Fraction as Fr
import numpy as np


class C:  # Gaussian rational
    __slots__ = ('re', 'im')
    def __init__(s, re, im=Fr(0)): s.re, s.im = Fr(re), Fr(im)
    def __add__(s, o): return C(s.re + o.re, s.im + o.im)
    def __sub__(s, o): return C(s.re - o.re, s.im - o.im)
    def __mul__(s, o): return C(s.re * o.re - s.im * o.im, s.re * o.im + s.im * o.re)
    def conj(s): return C(s.re, -s.im)


def matmul(A, B):
    n = len(A); m = len(B[0]); k = len(B)
    return [[sum((A[i][l] * B[l][j] for l in range(k)), C(0)) for j in range(m)] for i in range(n)]


def charpoly(M):
    """Faddeev-LeVerrier: returns rational c with det(xI - M) = sum c[k] x^(n-k)."""
    n = len(M); c = [Fr(1)]
    Mk = [[C(0) for _ in range(n)] for _ in range(n)]
    for k in range(1, n + 1):
        # Mk = M (Mk + c_{k-1} I)
        T = [[Mk[i][j] + (C(c[-1]) if i == j else C(0)) for j in range(n)] for i in range(n)]
        Mk = matmul(M, T)
        tr = sum((Mk[i][i] for i in range(n)), C(0))
        assert tr.im == 0
        c.append(-tr.re / k)
    return c


def peval(c, x):
    v = Fr(0)
    for a in c: v = v * x + a
    return v


def eta(x):  # -x log2 x for float x in [0,1]
    return 0.0 if x <= 0 else -x * math.log2(x)


def entropy_bounds(M, tag):
    n = len(M)
    c = charpoly(M)
    H = np.array([[complex(float(M[i][j].re), float(M[i][j].im)) for j in range(n)] for i in range(n)])
    lam = np.sort(np.linalg.eigvalsh(H))
    rad = Fr(1, 10 ** 13)
    lo_tot, hi_tot = 0.0, 0.0
    prev_hi = None
    big = [l for l in lam if l > 1e-8]          # bracketed individually
    k = n - len(big)                             # lumped near-zero eigenvalues
    sum_lo = Fr(0)
    for l in big:
        q = Fr(float(l)).limit_denominator(10 ** 18)
        lo, hi = q - rad, q + rad
        if prev_hi is not None:
            assert lo > prev_hi, f"{tag}: brackets overlap"
        assert peval(c, lo) * peval(c, hi) < 0, f"{tag}: no sign change at {float(q)}"
        prev_hi = hi
        sum_lo += lo
        a, b = max(float(lo), 0.0), min(float(hi), 1.0)
        vals = [eta(a), eta(b)]
        e_max = eta(1 / math.e) if a <= 1 / math.e <= b else max(vals)
        lo_tot += min(vals) - 1e-12
        hi_tot += e_max + 1e-12
    # Pick one eigenvalue in each bracket (each has a sign change, so >= 1 root).  The other k
    # eigenvalues are >= 0 (PSD) and sum to at most tau = 1 - sum(lo); their entropy lies in
    # [0, tau*log2(k/tau)] (valid for tau <= k/e).
    if k > 0:
        tau = float(1 - sum_lo) * (1 + 1e-9)
        assert 0 < tau <= k / math.e
        hi_tot += tau * math.log2(k / tau) + 1e-12
    print(f"   {tag}: {len(big)} bracketed eigenvalues, {k} lumped (total mass <= {float(1-sum_lo):.3e})")
    return lo_tot, hi_tot, float(min(lam))


def main(path):
    W = json.load(open(path))
    t = Fr(W['t'][0], W['t'][1])
    a = 2 * t / (2 + t * t); b = (2 - t * t) / (2 + t * t)
    p = 2 * a * a
    assert b * b == 1 - p
    dR, d = W['dR'], W['d']
    den = W['den']
    amp = [C(Fr(r, den), Fr(i, den)) for r, i in zip(W['re'], W['im'])]   # index (r,p,s,a)
    norm2 = sum((x.re * x.re + x.im * x.im for x in amp), Fr(0))
    # Kraus (unnormalized by norm2; we normalise the marginals at the end)
    K = [[[C(b), C(0)], [C(0), C(b)]], [[C(0), C(a)], [C(a), C(0)]], [[C(a), C(0)], [C(0), C(-a)]]]
    idx = lambda r, pp, s, aa: ((r * d + pp) * d + s) * 2 + aa
    # output w[r][pp][s][bb][e]
    w = {}
    for r in range(dR):
        for pp in range(d):
            for s in range(d):
                for bb in range(2):
                    for e in range(3):
                        w[(r, pp, s, bb, e)] = K[e][bb][0] * amp[idx(r, pp, s, 0)] + K[e][bb][1] * amp[idx(r, pp, s, 1)]

    def marg(which):
        # which: ('s','b'), ('s','e'), ('p','b'), ('p','e')
        X, Y = which
        dX = d; dY = 2 if Y == 'b' else 3
        n = dX * dY
        M = [[C(0) for _ in range(n)] for _ in range(n)]
        for key, val in w.items():
            r, pp, s, bb, e = key
            x = s if X == 's' else pp
            y = bb if Y == 'b' else e
            # partner index: same traced indices, varying kept ones
            for x2 in range(dX):
                for y2 in range(dY):
                    k2 = list(key)
                    if X == 's': k2[2] = x2
                    else: k2[1] = x2
                    if Y == 'b': k2[3] = y2
                    else: k2[4] = y2
                    v2 = w[tuple(k2)]
                    M[x * dY + y][x2 * dY + y2] = M[x * dY + y][x2 * dY + y2] + val * v2.conj()
        inv = Fr(1) / norm2
        return [[C(z.re * inv, z.im * inv) for z in row] for row in M]

    res = {}
    for nm in [('s', 'b'), ('s', 'e'), ('p', 'b'), ('p', 'e')]:
        M = marg(nm)
        tr = sum((M[i][i] for i in range(len(M))), C(0))
        assert tr.re == 1 and tr.im == 0
        res[nm] = entropy_bounds(M, nm)
        print(nm, 'S in [%.15f, %.15f]  min eig %.3e' % res[nm])
    lo = res[('s', 'b')][0] - res[('s', 'e')][1] + res[('p', 'b')][0] - res[('p', 'e')][1]
    hi = res[('s', 'b')][1] - res[('s', 'e')][0] + res[('p', 'b')][1] - res[('p', 'e')][0]
    print('p =', p, '=', float(p))
    print('G in [%.6e, %.6e]  (bits)' % (lo, hi))
    print('CERTIFIED G > 0' if lo > 0 else 'NOT certified')


if __name__ == '__main__':
    main(sys.argv[1])
