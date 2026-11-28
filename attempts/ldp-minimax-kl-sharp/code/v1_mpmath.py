"""High-precision (mpmath, 25 digits) check of the 1-D boundary constant V1 = W_1.

1. Optimise a sparse prior on [0, 9] with sparselocal (Gauss-Hermite G = 60, continuous atom
   positions, candidate atoms on a 0.25-grid), starting from the 1-D least-favourable shape.
2. Re-evaluate with mpmath.quad at 25 digits
   - the Bayes risk B of that prior                       (a lower bound on V1),
   - the risk R(u) of its posterior-mean rule at u in {0, 0.25, ..., 8}
     (convergence diagnostic: equals B on the support at an exact least-favourable prior).
Requires mpmath (pip install mpmath).
"""
import numpy as np
import mpmath as mp
from sparselocal import SparseLocal

mp.mp.dps = 25
sl = SparseLocal([[1.0]], gh=60)
sl.set_prior([[0.0], [1.66], [3.58], [5.8], [8.2]], [0.578, 0.375, 0.045, 0.0015, 1e-5])
for o in range(6):
    B, R = sl.optimise(rounds=40)
    cands, Rc = sl.candidate_max(np.arange(0, 9.0001, 0.25))
    sl.add_candidates(cands, Rc, B, nadd=3, wnew=1e-8)
B, R = sl.optimise(rounds=60)
keep = sl.W > 1e-15
U = [mp.mpf(float(u[0])) for u in sl.reps[keep]]
w = [mp.mpf(float(x)) for x in sl.W[keep]]
s = sum(w); w = [x / s for x in w]
print('float (GH60) B = %.12f, atoms:' % B, [(round(float(u), 4), float(x)) for u, x in zip(U, w)], flush=True)


def m_of(x):
    num = mp.mpf(0); den = mp.mpf(0)
    for ui, wi in zip(U, w):
        e = wi * mp.e ** (x * ui - ui * ui / 2)
        num += e * ui; den += e
    return num / den


def phi(x):
    return mp.e ** (-x * x / 2) / mp.sqrt(2 * mp.pi)


def risk(u):
    f = lambda x: phi(x - u) * (m_of(x) - (u * mp.log(m_of(x)) if u > 0 else 0))
    E = mp.quad(f, [-mp.inf, u - 8, u - 3, u, u + 3, u + 8, mp.inf])
    return (u * mp.log(u) if u > 0 else 0) - u + E


Bm = sum(wi * risk(ui) for ui, wi in zip(U, w))
print('mpmath Bayes risk B = %s   (lower bound on V1)' % mp.nstr(Bm, 15), flush=True)
Rs = [(float(u), risk(mp.mpf(u))) for u in np.arange(0, 8.0001, 0.25)]
umax, Rmax = max(Rs, key=lambda t: t[1])
print('mpmath max_{u in {0,.25,...,8}} R(u) = %s at u=%.2f' % (mp.nstr(Rmax, 15), umax))
