"""Local (Gaussian-limit) minimax problem for KL loss at the boundary of the simplex.

Problem  V(Sigma) = inf_v sup_{u in R_+^d} E_{X ~ N(u, Sigma)} sum_a phi(u_a, v_a(X)),
         phi(u, v) = u log(u/v) - u + v      (generalised / Poisson KL, natural log).

Bayes rule for a prior w is the posterior mean, so the Bayes risk is
         B(w) = sum_a E_w psi(u_a) - E_X sum_a psi(E[u_a | X]),   psi(t) = t log t.
B is concave in w and dB/dw(u) = R(u; posterior mean of w).  We maximise B over priors
supported on the grid {0, h, ..., N h}^d by exponentiated-gradient (mirror) ascent.
Every prior gives a valid LOWER bound B(w) <= V_U <= V; the maximal grid risk of the Bayes
rule, max_i R(u_i), is an UPPER bound on the minimax value of the box-truncated problem V_U
(up to the risk between grid points).  All convolutions are FFTs on an aligned grid.
"""
import numpy as np
from scipy.signal import fftconvolve


def psi(t):
    t = np.asarray(t, dtype=float)
    out = np.zeros_like(t)
    pos = t > 0
    out[pos] = t[pos] * np.log(t[pos])
    return out


class LocalProblem:
    def __init__(self, Sigma, h, U, nsig=9.0):
        Sigma = np.atleast_2d(np.asarray(Sigma, dtype=float))
        self.d = d = Sigma.shape[0]
        self.Sigma = Sigma
        self.h = h
        self.N = int(round(U / h))
        sd = np.sqrt(np.max(np.diag(Sigma)))
        self.Lk = int(np.ceil(nsig * sd / h))
        offs = np.arange(-self.Lk, self.Lk + 1) * h
        grids = np.meshgrid(*([offs] * d), indexing="ij")
        D = np.stack(grids, axis=-1)
        P = np.linalg.inv(Sigma)
        q = np.einsum("...i,ij,...j->...", D, P, D)
        K = np.exp(-0.5 * q) / np.sqrt((2 * np.pi) ** d * np.linalg.det(Sigma)) * h ** d
        self.Kmass = K.sum()
        self.K = K / K.sum()          # renormalise truncated kernel
        ug = np.arange(self.N + 1) * h
        self.ug = ug
        self.U_axes = [ug.reshape([-1 if a == b else 1 for b in range(d)]) for a in range(d)]
        self.psiu = sum(np.broadcast_to(psi(ua), (self.N + 1,) * d) for ua in self.U_axes)

    def conv_full(self, f):
        if self.d == 1:
            return np.convolve(f, self.K, mode="full")      # exact direct sum in 1-D
        return fftconvolve(f, self.K, mode="full")

    def corr_valid(self, f):
        Kr = self.K[(slice(None, None, -1),) * self.d]
        if self.d == 1:
            return np.convolve(f, Kr, mode="valid")
        return fftconvolve(f, Kr, mode="valid")

    def evaluate(self, w):
        """Return Bayes risk B(w) and the risk array R of the Bayes rule over the prior grid."""
        d = self.d
        p = np.maximum(self.conv_full(w), 1e-300)
        Bpsi = 0.0
        R = np.broadcast_to(self.psiu, w.shape).copy()
        for a in range(d):
            ua = self.U_axes[a]
            g = np.maximum(self.conv_full(w * ua), 1e-300)
            m = np.clip(g / p, 1e-300, self.N * self.h)
            Bpsi += np.sum(p * psi(m))
            Em = self.corr_valid(m)
            Elog = self.corr_valid(np.log(m))
            R += -ua + Em - ua * Elog
        B = np.sum(w * self.psiu) - Bpsi
        return B, R

    def solve(self, w0=None, iters=2000, eta=2.0, tol=1e-7, verbose=False):
        shape = (self.N + 1,) * self.d
        if w0 is None:
            w = np.ones(shape) / np.prod(shape)
        else:
            w = w0 / w0.sum()
        B, R = self.evaluate(w)
        for it in range(iters):
            gap = R.max() - B
            if verbose and it % 200 == 0:
                print(it, B, R.max(), gap, eta, flush=True)
            if gap < tol * max(B, 1e-12):
                break
            while True:
                lw = np.log(np.maximum(w, 1e-300)) + eta * (R - R.max())
                lw -= lw.max()
                w2 = np.exp(lw)
                w2[w2 < 1e-250] = 0.0
                w2 /= w2.sum()
                B2, R2 = self.evaluate(w2)
                if B2 >= B or eta < 1e-6:
                    break
                eta *= 0.5
            w, B, R = w2, B2, R2
            eta *= 1.1
        return dict(B=B, Rmax=R.max(), w=w, R=R, iters=it + 1)
