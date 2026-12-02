#!/usr/bin/env python3
"""
Weighted / common-message Marton DUAL functionals for binary-input two-receiver BCs (float64).

Attempt file:
  attempts/marton-inner-bound-tightness/2026-12-01-claude-opus-5-5-binary-weighted-dual.md

Everything is in BITS.  A binary-input BC is given by its two marginals
    TY : 2 x kY row-stochastic,   TZ : 2 x kZ row-stochastic.

Generalised dual functional (AGN 2019 Thm 3 form, see attempt file, Claim 1):
    G(P_UVX; c) = -kY H(Y) - kZ H(Z) + bU I(U;Y) + bV I(V;Z) - bUV I(U;V) + E a(X),
    c = (kY, kZ, bU, bV, bUV, a),  with bUV = min(bU, bV)   (AGN form: one of U,V boosted)
    B_T(c) = sup over finite-alphabet P_UVX of G.
Using I(U;Y) = H(U)+H(Y)-H(UY) etc.:
    G = (bU-kY)H(Y) + (bV-kZ)H(Z) + (bU-bUV)H(U) + (bV-bUV)H(V)
        - bU H(UY) - bV H(VZ) + bUV H(UV) + E a(X).

Cardinality (AGN 2019 Thm 3, cited): a maximiser exists with X = f(U,V), |U|+|V| <= |X|+1.
  * one letter (|X|=2): (U=X, V const) or (U const, V=X)  -> 1-D problem in q = P(X=1).
  * two letters (|X|=4, input index x = 2*x1 + x2): (|U|,|V|) in {(1,4),(2,3),(3,2),(4,1)},
    smaller alphabets being faces.  B_2 is searched numerically (multistart mirror ascent over
    all maps f up to relabelling, + L-BFGS polish).  This gives LOWER bounds on B_2 only.
"""
import itertools
import numpy as np
from scipy.optimize import minimize

LN2 = np.log(2.0)


def ent(p, axis=-1):
    q = np.where(p > 0, p, 1.0)
    return -(p * np.log2(q)).sum(axis=axis)


def bssc():
    TY = np.array([[1.0, 0.0], [0.5, 0.5]])     # Y: 0 -> 0, 1 -> Unif   (Z-channel)
    TZ = np.array([[0.5, 0.5], [0.0, 1.0]])     # Z: 0 -> Unif, 1 -> 1    (S-channel)
    return TY, TZ


def product2(T):
    return np.kron(T, T)


# ---------------------------------------------------------------------------------------
# one letter
# ---------------------------------------------------------------------------------------
def branches1(q, TY, TZ, c):
    """Values of the two one-letter branches at q = P(X=1) (vectorised in q)."""
    kY, kZ, bU, bV, bUV, a = c
    q = np.asarray(q, float)
    P = np.stack([1 - q, q], -1)
    HY, HZ = ent(P @ TY), ent(P @ TZ)
    IY = HY - P @ ent(TY)
    IZ = HZ - P @ ent(TZ)
    base = -kY * HY - kZ * HZ + a * q
    return base + bU * IY, base + bV * IZ


def max1d(f, n=100001, iters=200):
    """max of a smooth 1-D function on [0,1]: grid + golden section around the best grid point
    (also around the 2nd-best separated local max).  Float only."""
    qs = np.linspace(0, 1, n)
    v = f(qs)
    best = (float(v.max()), float(qs[int(np.argmax(v))]))
    order = np.argsort(-v)
    seeds = [int(order[0])]
    for i in order[1:50]:
        if all(abs(int(i) - s) > 5 for s in seeds):
            seeds.append(int(i))
            break
    g = (np.sqrt(5) - 1) / 2
    for i in seeds:
        lo, hi = qs[max(i - 1, 0)], qs[min(i + 1, n - 1)]
        x1, x2 = hi - g * (hi - lo), lo + g * (hi - lo)
        f1, f2 = float(f(x1)), float(f(x2))
        for _ in range(iters):
            if f1 < f2:
                lo, x1, f1 = x1, x2, f2
                x2 = lo + g * (hi - lo)
                f2 = float(f(x2))
            else:
                hi, x2, f2 = x2, x1, f1
                x1 = hi - g * (hi - lo)
                f1 = float(f(x1))
        for val, arg in ((f1, x1), (f2, x2)):
            if val > best[0]:
                best = (val, float(arg))
    return best


def B1(TY, TZ, c, return_arg=False):
    rY = max1d(lambda q: branches1(q, TY, TZ, c)[0])
    rZ = max1d(lambda q: branches1(q, TY, TZ, c)[1])
    if rY[0] >= rZ[0]:
        out = (rY[0], rY[1], "UX", rZ[0])
    else:
        out = (rZ[0], rZ[1], "VX", rY[0])
    return out if return_arg else out[0]


def entropy_part1(TY, TZ, kY, kZ, a):
    """max_p [kY H_p(Y) + kZ H_p(Z) - a p]  (the input-side part of the upper bound)."""
    f = lambda p: kY * ent(np.stack([1 - p, p], -1) @ TY) + kZ * ent(np.stack([1 - p, p], -1) @ TZ) - a * p
    return max1d(f)


# ---------------------------------------------------------------------------------------
# two letters
# ---------------------------------------------------------------------------------------
def canonical_maps(nu, nv, nx=4):
    seen, out = set(), []
    pu = list(itertools.permutations(range(nu)))
    pv = list(itertools.permutations(range(nv)))
    for f in itertools.product(range(nx), repeat=nu * nv):
        F = np.array(f).reshape(nu, nv)
        key = min(tuple(F[np.ix_(a, b)].ravel()) for a in pu for b in pv)
        if key in seen:
            continue
        seen.add(key)
        out.append(np.array(key).reshape(nu, nv))
    return np.array(out)


class Dual2:
    """Two-letter G for X^2 = f(U,V), batched over (map, start)."""

    def __init__(self, TY, TZ, c, maps):
        self.c = c
        kY, kZ, bU, bV, bUV, a = c
        self.TY2, self.TZ2 = product2(TY), product2(TZ)
        a2 = np.array([a * (x1 + x2) for x1 in (0, 1) for x2 in (0, 1)], float)
        self.maps = np.asarray(maps)
        M, self.nu, self.nv = self.maps.shape
        self.WY = self.TY2[self.maps]          # (M,nu,nv,kY2)
        self.WZ = self.TZ2[self.maps]
        self.A = a2[self.maps]                 # (M,nu,nv)
        self.co = dict(Y=bU - kY, Z=bV - kZ, U=bU - bUV, V=bV - bUV, UY=-bU, VZ=-bV, UV=bUV)

    def sub(self, m):
        s = Dual2.__new__(Dual2)
        s.__dict__ = dict(self.__dict__)
        s.maps = self.maps[m:m + 1]
        s.WY, s.WZ, s.A = self.WY[m:m + 1], self.WZ[m:m + 1], self.A[m:m + 1]
        return s

    def value_grad(self, P):
        """P: (M,B,nu,nv) -> G (M,B) and dG/dP (M,B,nu,nv) up to a constant shift."""
        co = self.co
        WY, WZ = self.WY, self.WZ
        PUY = np.einsum('mbuv,muvy->mbuy', P, WY)
        PVZ = np.einsum('mbuv,muvz->mbvz', P, WZ)
        pY, pZ = PUY.sum(2), PVZ.sum(2)
        pU, pV = P.sum(3), P.sum(2)
        sh = P.shape[:2]
        G = (co['Y'] * ent(pY) + co['Z'] * ent(pZ) + co['U'] * ent(pU) + co['V'] * ent(pV)
             + co['UY'] * ent(PUY.reshape(*sh, -1)) + co['VZ'] * ent(PVZ.reshape(*sh, -1))
             + co['UV'] * ent(P.reshape(*sh, -1)) + (P * self.A[:, None]).sum((2, 3)))
        lg = lambda x: np.log2(np.maximum(x, 1e-300))
        g = (-co['Y'] * np.einsum('muvy,mby->mbuv', WY, lg(pY))
             - co['Z'] * np.einsum('muvz,mbz->mbuv', WZ, lg(pZ))
             - co['U'] * lg(pU)[:, :, :, None] - co['V'] * lg(pV)[:, :, None, :]
             - co['UY'] * np.einsum('muvy,mbuy->mbuv', WY, lg(PUY))
             - co['VZ'] * np.einsum('muvz,mbvz->mbuv', WZ, lg(PVZ))
             - co['UV'] * lg(P) + self.A[:, None])
        return G, g


def mirror_ascent(D, B, iters, rng, eta=0.5):
    M, nu, nv = D.maps.shape
    n = nu * nv
    conc = rng.choice([0.2, 0.5, 1.0, 3.0], size=(M, B, 1))
    P = rng.gamma(np.broadcast_to(conc, (M, B, n)))
    P = np.maximum(P / P.sum(-1, keepdims=True), 1e-12)
    P = (P / P.sum(-1, keepdims=True)).reshape(M, B, nu, nv)
    for it in range(iters):
        _, g = D.value_grad(P)
        g = g - (P * g).sum((2, 3), keepdims=True)
        P = P * np.exp(np.clip(eta / (1.0 + 0.002 * it) * g, -30, 30))
        P = np.maximum(P, 1e-300)
        P /= P.sum((2, 3), keepdims=True)
    G, _ = D.value_grad(P)
    return G, P


def polish(D, m, p0):
    s = D.sub(m)
    th0 = np.log(np.maximum(np.asarray(p0, float).ravel(), 1e-14))

    def obj(th):
        e = np.exp(th - th.max())
        P = e / e.sum()
        G, g = s.value_grad(P.reshape(1, 1, D.nu, D.nv))
        g = g.ravel()
        return -G[0, 0], -(P * (g - P @ g))

    r = minimize(obj, th0, jac=True, method='L-BFGS-B',
                 options={'maxiter': 3000, 'ftol': 1e-16, 'gtol': 1e-13})
    e = np.exp(r.x - r.x.max())
    return -r.fun, e / e.sum()


_MAPS = {}


def maps_for(nu, nv):
    if (nu, nv) not in _MAPS:
        if nu * nv == 4 and min(nu, nv) == 1:
            _MAPS[(nu, nv)] = np.arange(4).reshape(1, nu, nv)     # bijection; others are faces
        else:
            _MAPS[(nu, nv)] = canonical_maps(nu, nv)
    return _MAPS[(nu, nv)]


def B2_search(TY, TZ, c, rng, B=32, iters=1500, npolish=6, shapes=((2, 3), (3, 2), (4, 1), (1, 4))):
    """Numerical LOWER bound on B_{T(x)T}(c with a(+)a).  Returns (best, info)."""
    best = (-np.inf, None)
    info = {}
    for nu, nv in shapes:
        maps = maps_for(nu, nv)
        D = Dual2(TY, TZ, c, maps)
        Bb = B if len(maps) > 1 else 8 * B
        G, P = mirror_ascent(D, Bb, iters, rng)
        flat = np.argsort(-G.ravel())
        tried = set()
        for idx in flat:
            m, b = divmod(int(idx), G.shape[1])
            if m in tried:
                continue
            tried.add(m)
            v, p = polish(D, m, P[m, b])
            v = max(v, float(G[m, b]))
            if v > best[0]:
                best = (v, dict(shape=(nu, nv), map=D.maps[m].tolist(), P=p.reshape(nu, nv).tolist()))
            if len(tried) >= npolish:
                break
        info[f"{nu}{nv}"] = float(G.max())
    return best[0], best[1], info


def structure(TY, TZ, c, cand):
    """Input-marginal structure of a two-letter candidate: (I(X1;X2), P(X1=1), P(X2=1))."""
    F = np.array(cand['map'])
    P = np.array(cand['P'])
    px = np.zeros(4)
    np.add.at(px, F.ravel(), P.ravel())
    J = px.reshape(2, 2)
    I = ent(J.sum(1)) + ent(J.sum(0)) - ent(px)
    return float(I), float(J[1].sum()), float(J[:, 1].sum())
