"""Sparse-atom solver for the exchangeable boundary problem W_d(rho).

W_d(rho) := V(R_rho),  R_rho = (1-rho) I_d + rho J_d  (unit-diagonal exchangeable covariance),
V(Sigma)  = inf_v sup_{u >= 0} E_{X ~ N(u, Sigma)} sum_a [u_a log(u_a / v_a) - u_a + v_a].

The prior is exchangeable and stored as orbit representatives r_o (sorted, coordinates either
exactly 0 or free > 0) with orbit weights W_o.  Expectations over X ~ N(r_o, Sigma) use the
same scrambled-Sobol normal points z_j for every orbit (randomised QMC); by exchangeability of
Sigma and of the posterior-mean map, E_{sigma r_o} F = E_{r_o} F for permutation-symmetric F.

Outputs: B (Bayes risk of the final prior: a LOWER bound on W, up to QMC error) and
max R over a candidate grid (an UPPER bound for the box-truncated problem, up to QMC error and
risk between candidate points).
"""
import itertools
import numpy as np
from scipy.stats import qmc, norm


def psi(t):
    t = np.asarray(t, dtype=float)
    out = np.zeros_like(t)
    pos = t > 0
    out[pos] = t[pos] * np.log(t[pos])
    return out


def orbit(r):
    return np.array(sorted(set(itertools.permutations(tuple(r)))), dtype=float)


class SparseLocal:
    def __init__(self, Sigma, J=8192, seed=0, gh=None, sym=True):
        """gh=G uses a tensor Gauss-Hermite rule with G nodes per axis (weights qw);
        otherwise J scrambled-Sobol normal points with equal weights."""
        self.Sigma = np.asarray(Sigma, float)
        self.d = d = self.Sigma.shape[0]
        self.Lc = np.linalg.cholesky(self.Sigma)
        self.Prec = np.linalg.inv(self.Sigma)
        if gh is None:
            s = qmc.Sobol(d, scramble=True, seed=seed)
            u = s.random(J)
            z = norm.ppf(np.clip(u, 1e-15, 1 - 1e-15))
            qw = np.full(J, 1.0 / J)
        else:
            x, wt = np.polynomial.hermite_e.hermegauss(gh)
            wt = wt / wt.sum()
            z = np.array(list(itertools.product(x, repeat=d)))
            qw = np.prod(np.array(list(itertools.product(wt, repeat=d))), axis=1)
        self.Lz = z @ self.Lc.T                      # nodes of N(0, Sigma)
        self.score = z @ np.linalg.inv(self.Lc)      # rows: Sigma^{-1} (X-u) = L^{-T} z
        self.qw = qw
        self.J = len(z)
        self.prune = 1e-40
        self.sym = sym              # True: Sigma exchangeable, prior S_d-invariant; False: no symmetry

    # ---- prior bookkeeping -------------------------------------------------------------
    def set_prior(self, reps, W):
        self.reps = np.array(reps, float)
        self.W = np.array(W, float) / np.sum(W)
        self._expand()

    def _expand(self):
        atoms, w, owner = [], [], []
        for o, (r, Wo) in enumerate(zip(self.reps, self.W)):
            orb = orbit(r) if self.sym else np.array([r], float)
            atoms.append(orb)
            w.append(np.full(len(orb), Wo / len(orb)))
            owner.append(np.full(len(orb), o))
        self.U = np.vstack(atoms)
        self.w = np.concatenate(w)
        self.owner = np.concatenate(owner)
        self.uPu = np.einsum('ij,jk,ik->i', self.U, self.Prec, self.U)
        self.PU = self.U @ self.Prec

    # ---- posterior means ----------------------------------------------------------------
    def postmean(self, X, chunk=20000):
        """m(X): posterior means (n x d) under the current prior, computed stably."""
        out = np.empty_like(X)
        logw = np.log(self.w)
        for s in range(0, len(X), chunk):
            Xc = X[s:s + chunk]
            # log kernel up to X-only terms: -0.5 (u'Pu) + X'Pu
            lk = Xc @ self.PU.T - 0.5 * self.uPu[None, :] + logw[None, :]
            lk -= lk.max(axis=1, keepdims=True)
            e = np.exp(lk)
            out[s:s + chunk] = (e @ self.U) / e.sum(axis=1, keepdims=True)
        return np.maximum(out, 1e-300)

    def risk(self, u, grad=False):
        """Risk of the current Bayes rule at points u (K x d); optionally its gradient."""
        u = np.atleast_2d(np.asarray(u, float))
        K, d, J = len(u), self.d, self.J
        X = (u[:, None, :] + self.Lz[None, :, :]).reshape(-1, d)
        m = self.postmean(X).reshape(K, J, d)
        lm = np.log(m)
        Em = np.einsum('kjd,j->kd', m, self.qw)
        Elm = np.einsum('kjd,j->kd', lm, self.qw)
        R = (psi(u) - u + Em - u * Elm).sum(axis=1)
        if not grad:
            return R, m
        F = (m - u[:, None, :] * lm).sum(axis=2)          # K x J
        F = F - (F @ self.qw)[:, None]
        sc = np.einsum('kj,jd->kd', F * self.qw[None, :], self.score)
        with np.errstate(divide='ignore'):
            lu = np.where(u > 0, np.log(np.maximum(u, 1e-300)), 0.0)
        g = lu - Elm + sc
        g[u <= 0] = 0.0                                    # zero coordinates stay at 0
        return R, m, g

    def bayes(self, grad=False):
        out = self.risk(self.reps, grad=grad)
        R = out[0]
        B = float(np.sum(self.W * R))                       # = sum_i w_i R(u_i) for Bayes rule
        return (B,) + tuple(out)

    # ---- optimisation -------------------------------------------------------------------
    def optimise(self, rounds=60, wsteps=10, eta=1.0, pstep=0.2, verbose=False):
        B, R, m, g = self.bayes(grad=True)
        for rd in range(rounds):
            # multiplicative weight steps (concave in W for fixed atoms)
            for _ in range(wsteps):
                while True:
                    lw = np.log(np.maximum(self.W, 1e-300)) + eta * (R - R.max())
                    W2 = np.exp(lw - lw.max()); W2 /= W2.sum()
                    old = self.W; self.W = W2; self._expand()
                    B2, R2, m2, g2 = self.bayes(grad=True)
                    if B2 >= B - 1e-12 or eta < 1e-4:
                        break
                    self.W = old; self._expand(); eta *= 0.5
                B, R, m, g = B2, R2, m2, g2
                eta = min(eta * 1.3, 50.0)
            # position step along W_o * grad R (envelope gradient of B)
            while True:
                old = self.reps.copy()
                newr = np.maximum(self.reps + pstep * g, 0.0)
                newr[self.reps <= 0] = 0.0
                newr[(self.reps > 0) & (newr < 1e-3)] = 1e-3
                self.reps = np.sort(newr, axis=1) if self.sym else newr
                self._expand()
                B2, R2, m2, g2 = self.bayes(grad=True)
                if B2 >= B - 1e-12 or pstep < 1e-4:
                    break
                self.reps = old; self._expand(); pstep *= 0.5
            B, R, m, g = B2, R2, m2, g2
            pstep = min(pstep * 1.2, 1.0)
            # prune
            keep = self.W > self.prune
            if not keep.all():
                self.reps, self.W = self.reps[keep], self.W[keep] / self.W[keep].sum()
                self._expand(); B, R, m, g = self.bayes(grad=True)
            if verbose and rd % 10 == 0:
                print(rd, B, R.max(), len(self.reps), flush=True)
        return B, R

    def candidate_max(self, levels):
        it = itertools.combinations_with_replacement if self.sym else itertools.product
        cands = np.array(list(it(levels, repeat=self.d) if not self.sym else it(levels, self.d)), float)
        out = []
        for s in range(0, len(cands), 64):
            out.append(self.risk(cands[s:s + 64])[0])
        Rc = np.concatenate(out)
        return cands, Rc

    def add_candidates(self, cands, Rc, B, nadd=5, wnew=1e-12):
        idx = np.argsort(-Rc)[:nadd]
        idx = [i for i in idx if Rc[i] > B * (1 + 1e-5)]
        if not idx:
            return 0
        self.reps = np.vstack([self.reps, cands[idx]])
        self.W = np.concatenate([self.W * (1 - wnew * len(idx)), np.full(len(idx), wnew)])
        self._expand()
        return len(idx)
