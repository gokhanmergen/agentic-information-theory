"""Exchangeable boundary problem W_d(rho) with symmetry-reduced Gauss-Hermite quadrature.

Same mathematics as sparselocal.py (prior = exchangeable set of atoms, Bayes rule = posterior
mean, B = sum_o W_o R(r_o)), but the expectation E_{X ~ N(u, Sigma)} F(X) of a function F that
is invariant under the stabiliser of u (permutations of coordinates on which u is constant) is
computed with the tensor Gauss-Hermite rule reduced modulo that stabiliser: with the symmetric
square root S = Sigma^{1/2} (which commutes with coordinate permutations because Sigma is
exchangeable), X = u + S z, and z-nodes that differ by a permutation inside a block of equal
coordinates of u give the same value of F.  Each block of size g therefore uses multisets of
g node indices with multinomial multiplicities.  This is exact re-summation of the tensor rule,
not an approximation.  All functions integrated (the risk integrand sum_a [m_a - u_a log m_a]
and the score term after block-averaging) are stabiliser-invariant.
"""
import itertools
from math import factorial
from collections import Counter
import numpy as np

from sparselocal import psi, orbit


def blocks_of(u, tol=1e-12):
    """Sizes of maximal runs of equal values in the sorted vector u."""
    sizes, i = [], 0
    while i < len(u):
        j = i
        while j + 1 < len(u) and abs(u[j + 1] - u[i]) < tol:
            j += 1
        sizes.append(j - i + 1)
        i = j + 1
    return tuple(sizes)


class SymLocal:
    def __init__(self, Sigma, G=12):
        self.Sigma = np.asarray(Sigma, float)
        self.d = self.Sigma.shape[0]
        ev, Q = np.linalg.eigh(self.Sigma)
        self.Ssq = (Q * np.sqrt(ev)) @ Q.T                 # symmetric square root
        self.Sinvsq = (Q / np.sqrt(ev)) @ Q.T
        self.Prec = np.linalg.inv(self.Sigma)
        x, wt = np.polynomial.hermite_e.hermegauss(G)
        self.x, self.wt = x, wt / wt.sum()
        self.G = G
        self.cache = {}
        self.prune = 1e-40

    def nodes(self, pattern):
        """Reduced z-nodes (n x d) and weights for a block pattern (tuple of block sizes)."""
        if pattern in self.cache:
            return self.cache[pattern]
        per_block = []
        for g in pattern:
            zs, ws = [], []
            for c in itertools.combinations_with_replacement(range(self.G), g):
                cnt = Counter(c)
                mult = factorial(g)
                for v in cnt.values():
                    mult //= factorial(v)
                zs.append(self.x[list(c)])
                ws.append(mult * np.prod(self.wt[list(c)]))
            per_block.append((np.array(zs), np.array(ws)))
        Z, Wt = per_block[0]
        for zb, wb in per_block[1:]:
            Z = np.hstack([np.repeat(Z, len(zb), axis=0), np.tile(zb, (len(Z), 1))])
            Wt = np.repeat(Wt, len(wb)) * np.tile(wb, len(Wt))
        self.cache[pattern] = (Z, Wt)
        return Z, Wt

    # ---- prior ------------------------------------------------------------------------
    def set_prior(self, reps, W):
        self.reps = np.sort(np.array(reps, float), axis=1)
        self.W = np.array(W, float) / np.sum(W)
        self._expand()

    def _expand(self):
        atoms, w = [], []
        for r, Wo in zip(self.reps, self.W):
            orb = orbit(r)
            atoms.append(orb); w.append(np.full(len(orb), Wo / len(orb)))
        self.U = np.vstack(atoms); self.w = np.concatenate(w)
        self.PU = self.U @ self.Prec
        self.uPu = np.einsum('ij,ij->i', self.PU, self.U)
        self.logw = np.log(self.w)

    def postmean(self, X, chunk=8000):
        out = np.empty_like(X)
        for s in range(0, len(X), chunk):
            lk = X[s:s + chunk] @ self.PU.T - 0.5 * self.uPu[None, :] + self.logw[None, :]
            lk -= lk.max(axis=1, keepdims=True)
            e = np.exp(lk)
            out[s:s + chunk] = (e @ self.U) / e.sum(axis=1, keepdims=True)
        return np.maximum(out, 1e-300)

    def risk1(self, u, grad=False):
        u = np.asarray(u, float)
        pat = blocks_of(u)
        Z, Wt = self.nodes(pat)
        X = u[None, :] + Z @ self.Ssq.T
        m = self.postmean(X)
        lm = np.log(m)
        F = (m - u[None, :] * lm).sum(axis=1)
        EF = F @ Wt
        R = float(np.sum(psi(u) - u) + EF)
        if not grad:
            return R
        # d/du_b R = log u_b - E log m_b + E[(F - EF) * (Sigma^{-1}(X-u))_b], block-averaged
        Elm = Wt @ lm
        sc = ((F - EF) * Wt) @ (Z @ self.Sinvsq.T)
        with np.errstate(divide='ignore'):
            lu = np.where(u > 0, np.log(np.maximum(u, 1e-300)), 0.0)
        g = lu - Elm + sc
        i = 0
        for bsz in pat:
            g[i:i + bsz] = g[i:i + bsz].mean()
            i += bsz
        g[u <= 0] = 0.0
        return R, g

    def bayes(self, grad=False):
        out = [self.risk1(r, grad=grad) for r in self.reps]
        if grad:
            R = np.array([o[0] for o in out]); g = np.array([o[1] for o in out])
        else:
            R = np.array(out); g = None
        return float(self.W @ R), R, g

    def optimise(self, rounds=30, wsteps=6, eta=1.0, pstep=0.2, verbose=False):
        B, R, g = self.bayes(grad=True)
        for rd in range(rounds):
            for _ in range(wsteps):
                while True:
                    lw = np.log(np.maximum(self.W, 1e-300)) + eta * (R - R.max())
                    W2 = np.exp(lw - lw.max()); W2 /= W2.sum()
                    old = self.W; self.W = W2; self._expand()
                    B2, R2, g2 = self.bayes(grad=True)
                    if B2 >= B - 1e-12 or eta < 1e-4:
                        break
                    self.W = old; self._expand(); eta *= 0.5
                B, R, g = B2, R2, g2
                eta = min(eta * 1.3, 50.0)
            while True:
                old = self.reps.copy()
                newr = np.maximum(self.reps + pstep * g, 0.0)
                newr[self.reps <= 0] = 0.0
                newr[(self.reps > 0) & (newr < 1e-3)] = 1e-3
                self.reps = np.sort(newr, axis=1)   # block-averaged steps keep blocks equal
                self._expand()
                B2, R2, g2 = self.bayes(grad=True)
                if B2 >= B - 1e-12 or pstep < 1e-4:
                    break
                self.reps = old; self._expand(); pstep *= 0.5
            B, R, g = B2, R2, g2
            pstep = min(pstep * 1.2, 1.0)
            keep = self.W > self.prune
            if not keep.all():
                self.reps, self.W = self.reps[keep], self.W[keep] / self.W[keep].sum()
                self._expand(); B, R, g = self.bayes(grad=True)
            if verbose and rd % 5 == 0:
                print('    round', rd, B, R.max(), len(self.reps), flush=True)
        return B, R

    def candidate_max(self, levels):
        cands = np.array(list(itertools.combinations_with_replacement(levels, self.d)), float)
        Rc = np.array([self.risk1(c) for c in cands])
        return cands, Rc

    def add_candidates(self, cands, Rc, B, nadd=10, wnew=1e-12):
        idx = [i for i in np.argsort(-Rc)[:nadd] if Rc[i] > B * (1 + 1e-5)]
        if not idx:
            return 0
        self.reps = np.vstack([self.reps, cands[idx]])
        self.W = np.concatenate([self.W * (1 - wnew * len(idx)), np.full(len(idx), wnew)])
        self._expand()
        return len(idx)
