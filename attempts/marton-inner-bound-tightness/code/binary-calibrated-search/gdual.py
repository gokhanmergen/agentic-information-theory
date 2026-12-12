#!/usr/bin/env python3
"""
Generic n-letter Marton DUAL functional with STOCHASTIC X|U,V (nats), batched multistart search.

Attempt: attempts/marton-inner-bound-tightness/2026-12-11-claude-opus-5-5-calibrated-binary-search.md

  G_T(P_UVX; c) = -kY H(Y) - kZ H(Z) + bU I(U;Y) + bV I(V;Z) - bUV I(U;V) + E a(X)
               = (bU-kY)H(Y) + (bV-kZ)H(Z) + (bU-bUV)H(U) + (bV-bUV)H(V)
                 - bU H(UY) - bV H(VZ) + bUV H(UV) + E a(X)
  c = (kY, kZ, bU, bV, bUV, a), a a vector over the input alphabet.
  B_T(c) = sup G_T  (sup over finite-alphabet P_UVX).

Unlike ../binary-weighted-dual/wdual.py (which enumerates deterministic maps X^2 = f(U,V)), this
searches the full joint simplex of (U,V,X) with |U| = nu, |V| = nv and X arbitrary given (U,V), by
batched exponentiated-gradient (mirror) ascent.  Independent code path.  Every value it returns is
G at a feasible law, i.e. a LOWER bound on B, never an upper bound.
"""
import numpy as np


def ent(p, axis=-1):
    q = np.where(p > 0, p, 1.0)
    return -(p * np.log(q)).sum(axis=axis)


class Dual:
    def __init__(self, TY, TZ, c):
        kY, kZ, bU, bV, bUV, a = c
        self.TY, self.TZ = np.asarray(TY, float), np.asarray(TZ, float)
        self.a = np.asarray(a, float)
        self.co = dict(Y=bU - kY, Z=bV - kZ, U=bU - bUV, V=bV - bUV, UY=-bU, VZ=-bV, UV=bUV)

    def _marg(self, P):
        PUY = np.einsum('...uvx,xy->...uy', P, self.TY)
        PVZ = np.einsum('...uvx,xz->...vz', P, self.TZ)
        PUV = P.sum(-1)
        return PUY, PVZ, PUV, PUY.sum(-2), PVZ.sum(-2), PUV.sum(-1), PUV.sum(-2)

    def value(self, P):
        co = self.co
        PUY, PVZ, PUV, pY, pZ, pU, pV = self._marg(P)
        sh = P.shape[:-3]
        return (co['Y'] * ent(pY) + co['Z'] * ent(pZ) + co['U'] * ent(pU) + co['V'] * ent(pV)
                + co['UY'] * ent(PUY.reshape(*sh, -1)) + co['VZ'] * ent(PVZ.reshape(*sh, -1))
                + co['UV'] * ent(PUV.reshape(*sh, -1)) + (P.sum((-3, -2)) * self.a).sum(-1))

    def value_grad(self, P):
        co = self.co
        TY, TZ = self.TY, self.TZ
        PUY, PVZ, PUV, pY, pZ, pU, pV = self._marg(P)
        G = self.value(P)
        lg = lambda x: np.log(np.maximum(x, 1e-300))
        g = (-co['Y'] * np.einsum('xy,...y->...x', TY, lg(pY))[..., None, None, :]
             - co['Z'] * np.einsum('xz,...z->...x', TZ, lg(pZ))[..., None, None, :]
             - co['U'] * lg(pU)[..., :, None, None] - co['V'] * lg(pV)[..., None, :, None]
             - co['UY'] * np.einsum('xy,...uy->...ux', TY, lg(PUY))[..., :, None, :]
             - co['VZ'] * np.einsum('xz,...vz->...vx', TZ, lg(PVZ))[..., None, :, :]
             - co['UV'] * lg(PUV)[..., None]
             + self.a)
        return G, g


def random_starts(rng, B, nu, nv, nx):
    conc = rng.choice([0.05, 0.2, 0.5, 1.0], size=(B, 1))
    P = rng.gamma(np.broadcast_to(conc, (B, nu * nv * nx)))
    P = np.maximum(P / P.sum(-1, keepdims=True), 1e-14)
    P = P / P.sum(-1, keepdims=True)
    return P.reshape(B, nu, nv, nx)


def mirror_ascent(D, P, iters, eta=0.3):
    for it in range(iters):
        _, g = D.value_grad(P)
        g = g - (P * g).sum((-3, -2, -1), keepdims=True)
        P = P * np.exp(np.clip(eta / (1.0 + 0.001 * it) * g, -30, 30))
        P = np.maximum(P, 1e-300)
        P = P / P.sum((-3, -2, -1), keepdims=True)
    G, _ = D.value_grad(P)
    return G, P


def mi_x1x2(P, nx1):
    """I(X1;X2) for X = (X1,X2), index x = x1*nx2 + x2."""
    px = P.sum((-3, -2))
    nx2 = px.shape[-1] // nx1
    J = px.reshape(*px.shape[:-1], nx1, nx2)
    return ent(J.sum(-1)) + ent(J.sum(-2)) - ent(px)


def mi_uv(P):
    PUV = P.sum(-1)
    sh = P.shape[:-3]
    return ent(PUV.sum(-1)) + ent(PUV.sum(-2)) - ent(PUV.reshape(*sh, -1))


def B1_binary(TY, TZ, c, n=200001):
    """One-letter B_T for BINARY input via AGN 2019 Thm 3 (|U|+|V| <= 3, X = f(U,V)):
    the larger of the two 1-D branch maxima (U=X, V const) / (U const, V=X).
    Dense grid + golden-section polish (float; not a certificate)."""
    kY, kZ, bU, bV, bUV, a = c
    a = np.asarray(a, float)
    TY, TZ = np.asarray(TY, float), np.asarray(TZ, float)

    def br(q):
        q = np.atleast_1d(np.asarray(q, float))
        P = np.stack([1 - q, q], -1)
        HY, HZ = ent(P @ TY), ent(P @ TZ)
        IY, IZ = HY - P @ ent(TY), HZ - P @ ent(TZ)
        base = -kY * HY - kZ * HZ + P @ a
        return base + bU * IY, base + bV * IZ

    qs = np.linspace(0, 1, n)
    vy, vz = br(qs)
    best, arg = -np.inf, None
    gr = (np.sqrt(5) - 1) / 2
    for k, v in ((0, vy), (1, vz)):
        i = int(np.argmax(v))
        lo, hi = qs[max(i - 1, 0)], qs[min(i + 1, n - 1)]
        f = lambda q: float(br(q)[k][0])
        x1, x2 = hi - gr * (hi - lo), lo + gr * (hi - lo)
        f1, f2 = f(x1), f(x2)
        for _ in range(100):
            if f1 < f2:
                lo, x1, f1 = x1, x2, f2
                x2 = lo + gr * (hi - lo)
                f2 = f(x2)
            else:
                hi, x2, f2 = x2, x1, f1
                x1 = hi - gr * (hi - lo)
                f1 = f(x1)
        for val, q in ((float(v[i]), qs[i]), (f1, x1), (f2, x2)):
            if val > best:
                best, arg = val, (k, float(q))
    return best, arg
