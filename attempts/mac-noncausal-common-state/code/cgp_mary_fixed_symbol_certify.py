"""Uniform-fixed-symbol CGP family on the fair M-ary switch MAC (attempt 2026-12-11, claude-opus-5-5).

Channel: S ~ Bern(1/2), Y = X1 if S = 0, Y = X2 if S = 1, alphabets [M], L = log2 M.
Family (parameters q in (0,1/2), b in (0,1)):
  U0 = (F, A), F uniform on [M], A uniform on {1,2}, S = (A-1) xor E, E ~ Bern(q), F indep.
  In slice (f, A=1): sender 2 sends f; sender 1 sends f at S=1 and, at S=0, sends f w.p. b
  and each other symbol w.p. (1-b)/(M-1).  Slice (f, A=2) is the mirror image.  U_i = X_i.
Closed forms (bits), m = q + (1-q) b:
  A3 = (1-q) [h(b) + (1-b) log2(M-1)],     A4 = L - 1 + m h(q/m),     A1 = A2 = A3/2,
  sum rate R(q,b) = min(A3, A4).
This script (i) optimizes (q,b) in floating point, (ii) rounds to rationals with 6 decimals,
(iii) certifies min(A3,A4) >= stated bound with exact-rational interval arithmetic (atanh series
      with explicit remainder, endpoints rounded outward to a 1e-40 grid),
(iv) cross-checks A1..A4 against a brute-force evaluation of the CGP mutual informations,
(v) prints the earlier lower bounds (PSF optimum, L^2/(L+1)) and the collision upper bound.
Usage: python3 cgp_mary_fixed_symbol_certify.py
"""
import itertools
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import minimize



def hf(x):
    x = np.clip(x, 1e-300, 1 - 1e-16)
    return -(x * np.log2(x) + (1 - x) * np.log2(1 - x))


def A3f(M, q, b):
    return (1 - q) * (hf(b) + (1 - b) * np.log2(M - 1))


def A4f(M, q, b):
    m = q + (1 - q) * b
    return np.log2(M) - 1 + m * hf(q / m)


def opt(M):
    best = (-1, None)
    for q0 in np.linspace(0.01, 0.45, 23):
        for b0 in np.linspace(0.01, 0.95, 25):
            f = lambda z: -min(A3f(M, z[0], z[1]), A4f(M, z[0], z[1]))
            r = minimize(f, [q0, b0], method='Nelder-Mead',
                         options={'xatol': 1e-12, 'fatol': 1e-14, 'maxiter': 4000})
            q, b = r.x
            if 0 < q < 0.5 and 0 < b < 1 and -r.fun > best[0]:
                best = (-r.fun, (q, b))
    return best


# ---------- interval certification (exact rationals, outward rounding) ----------
DEN = 10 ** 40


def rd(x):  # round down to grid
    return Fr((x.numerator * DEN) // x.denominator, DEN)


def ru(x):  # round up to grid
    return Fr(-((-x.numerator * DEN) // x.denominator), DEN)


class I:
    def __init__(s, lo, hi=None):
        s.lo = rd(Fr(lo)); s.hi = ru(Fr(lo if hi is None else hi))
        assert s.lo <= s.hi

    def __add__(s, o):
        o = o if isinstance(o, I) else I(o); return I(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__

    def __neg__(s):
        return I(-s.hi, -s.lo)

    def __sub__(s, o):
        o = o if isinstance(o, I) else I(o); return s + (-o)

    def __rsub__(s, o):
        return I(o) - s

    def __mul__(s, o):
        o = o if isinstance(o, I) else I(o)
        c = [s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi]; return I(min(c), max(c))
    __rmul__ = __mul__

    def __truediv__(s, o):
        o = o if isinstance(o, I) else I(o); assert o.lo > 0
        return s * I(1 / o.hi, 1 / o.lo)


def ln_pos(t, terms=60):
    """Enclosure of ln t for rational t > 0: reduce by powers of 2 then atanh series."""
    t = Fr(t); k = 0
    while t > Fr(4, 3): t /= 2; k += 1
    while t < Fr(2, 3): t *= 2; k -= 1
    z = (t - 1) / (t + 1)
    part = sum(2 * z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    err = 2 * abs(z) ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    r = I(part - err, part + err)
    return r + k * LN2 if k else r


def _ln2():
    z = Fr(1, 3); terms = 80
    part = sum(2 * z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    err = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return I(part - err, part + err)


LN2 = _ln2()


def ilog2(t):  # t rational
    return ln_pos(t) / LN2


def ih(x):  # x rational in (0,1)
    x = Fr(x)
    return -(x * ilog2(x) + (1 - x) * ilog2(1 - x))


def certify(M, q, b):
    q = Fr(q); b = Fr(b)
    A3 = (1 - q) * (ih(b) + (1 - b) * ilog2(M - 1)) if M > 2 else (1 - q) * ih(b)
    m = q + (1 - q) * b
    A4 = ilog2(M) - 1 + m * ih(q / m)
    return min(A3.lo, A4.lo), A3, A4


# ---------- brute-force cross-check of the closed forms ----------
def H(p):
    p = p[p > 1e-300]
    return -(p * np.log2(p)).sum()


def brute(M, q, b):
    # joint over (s, u0=(f,a), x1, x2, y); U_i = X_i
    U = [(f, a) for f in range(M) for a in (1, 2)]
    J = np.zeros((2, len(U), M, M, M))
    for s in (0, 1):
        for k, (f, a) in enumerate(U):
            pa = 0.5 * ((1 - q) if (s == a - 1) else q) / M  # P(s,u0)
            pu = pa
            for x1 in range(M):
                for x2 in range(M):
                    if a == 1:
                        p2 = 1.0 if x2 == f else 0.0
                        if s == 0:
                            p1 = b if x1 == f else (1 - b) / (M - 1)
                        else:
                            p1 = 1.0 if x1 == f else 0.0
                    else:
                        p1 = 1.0 if x1 == f else 0.0
                        if s == 1:
                            p2 = b if x2 == f else (1 - b) / (M - 1)
                        else:
                            p2 = 1.0 if x2 == f else 0.0
                    y = x1 if s == 0 else x2
                    J[s, k, x1, x2, y] += pu * p1 * p2

    def h(*keep):
        ax = tuple(i for i in range(5) if i not in keep)
        return H(J.sum(axis=ax).ravel())
    Hu = h(1)
    I_V1V2_Y_U = h(1, 2, 3) + h(1, 4) - h(1, 2, 3, 4) - Hu
    I_V1_S_U = h(1, 2) + h(0, 1) - h(0, 1, 2) - Hu
    I_V2_S_U = h(1, 3) + h(0, 1) - h(0, 1, 3) - Hu
    I_V1_Y_UV2 = h(1, 2, 3) + h(1, 3, 4) - h(1, 2, 3, 4) - h(1, 3)
    I_V2_Y_UV1 = h(1, 2, 3) + h(1, 2, 4) - h(1, 2, 3, 4) - h(1, 2)
    I_U_Y = h(1) + h(4) - h(1, 4)
    I_U_S = h(1) + h(0) - h(0, 1)
    A3 = I_V1V2_Y_U - I_V1_S_U - I_V2_S_U
    A4 = A3 + I_U_Y - I_U_S
    return np.array([I_V1_Y_UV2 - I_V1_S_U, I_V2_Y_UV1 - I_V2_S_U, A3, A4])


def psf_opt(M):
    L = np.log2(M)
    return max((1 - t) * L * L / (L + 1 - hf(t)) for t in np.linspace(1e-6, 0.5, 200001))


def collision_ub(M):
    # codex-attack Claim 4 closed form, k = 2 senders, fair switch (H = 1)
    L = np.log2(M)
    return L - (2.0 / 3.0) * (1 - np.log2(1 + M ** -0.5))


if __name__ == '__main__':
    print('M  cert_lower  (q,b)  A3  A4  | PSF_opt  L^2/(L+1)  collision_UB  | brute-check maxdiff')
    for M in [2, 3, 4, 5, 6, 8, 16, 64, 256, 1024]:
        v, (q, b) = opt(M)
        qr = Fr(round(q * 10**6), 10**6); br = Fr(round(b * 10**6), 10**6)
        lo, A3, A4 = certify(M, qr, br)
        L = np.log2(M)
        chk = ''
        if M <= 8:
            bf = brute(M, float(qr), float(br))
            cf = np.array([A3f(M, float(qr), float(br)) / 2, A3f(M, float(qr), float(br)) / 2,
                           A3f(M, float(qr), float(br)), A4f(M, float(qr), float(br))])
            chk = '%.1e' % np.abs(bf - cf).max()
        print(M, '%.10f' % float(lo), (str(qr), str(br)), '%.10f' % float(A3.lo), '%.10f' % float(A4.lo), '|',
              round(psf_opt(M), 6), round(L * L / (L + 1), 6), round(collision_ub(M), 6), '|', chk,
              '| float opt', round(v, 9))
