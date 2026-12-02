"""Single-mode phase-insensitive Gaussian channels  Phi = Amp_g o Loss_tau  acting on Fock-truncated codes,
and coherent information of finite-rank codes (float64, analytic gradient).

Used as the large-n ("Holstein-Primakoff") limit of N^{(x)n} restricted to Sym^n inputs with a bounded number
of excitations above a pole (see the attempt file, Claim 3):
  * depolarizing D_p, any pole:      thermal attenuator, transmissivity eta = 1-4p/3, vacuum output mean
                                     (1-eta)/(2 eta)  <=>  tau = 2 eta^2/(1+eta), g = (1+eta)/(2 eta);
  * two-Pauli (X,Z) N_p, Y pole:      tau = 1-p, g = (1-p)/(1-2p)    (overall gain (1-p)^2/(1-2p) > 1);
  * two-Pauli (X,Z) N_p, X or Z pole: phase-SENSITIVE (not handled here).

Loss_tau:  |s><t| -> sum_l sqrt(C(s,l)C(t,l)) tau^{(s+t)/2-l} (1-tau)^l |s-l><t-l|
Amp_g:     |a><b| -> sum_l sqrt(C(a+l,l)C(b+l,l)) ((g-1)/g)^l g^{-(a+b+2)/2} |a+l><b+l|
Phi(|s><t|) = sum_r c[s,t,r] |r><r-(s-t)|  (phase covariance).
"""
import numpy as np
from math import lgamma, log, exp


def lbinom(a, b):
    return lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)


def two_pauli_Ypole(p):
    return 1 - p, (1 - p) / (1 - 2 * p)


def depol_limit(p):
    eta = 1 - 4 * p / 3
    return 2 * eta ** 2 / (1 + eta), (1 + eta) / (2 * eta)


class Channel:
    def __init__(self, tau, g, M, Kout):
        """M: max input Fock level; Kout: output truncation (levels 0..Kout-1)."""
        self.M, self.K = M, Kout
        assert 0 < tau < 1 and g > 1
        from scipy.special import gammaln
        c = np.zeros((M + 1, M + 1, Kout))
        lt, l1t = log(tau), log(1 - tau)
        lg, lg1 = log(g), log((g - 1) / g)
        LB = lambda a, b: gammaln(a + 1) - gammaln(b + 1) - gammaln(a - b + 1)
        Lr = np.arange(Kout)
        for s in range(M + 1):
            for t in range(M + 1):
                d = s - t
                l = np.arange(min(s, t) + 1)            # loss: |s><t| -> |s-l><t-l|
                a, b = s - l, t - l
                w1 = 0.5 * (LB(s, l) + LB(t, l)) + ((s + t) / 2 - l) * lt + l * l1t
                # amplifier: |a><b| -> |a+L><b+L|, r = a + L must satisfy r < Kout and r - d < Kout
                rmax = min(Kout, Kout + d)
                for li in range(len(l)):
                    L = Lr[:max(rmax - a[li], 0)]
                    if len(L) == 0:
                        continue
                    w2 = 0.5 * (LB(a[li] + L, L) + LB(b[li] + L, L)) + L * lg1 - (a[li] + b[li] + 2) / 2 * lg
                    c[s, t, a[li] + L] += np.exp(w1[li] + w2)
        self.c = c

    def apply(self, X):
        """X: (M+1)x(M+1) input operator -> Kout x Kout output (truncated)."""
        M1, K = self.M + 1, self.K
        Y = np.zeros((K, K), dtype=complex)
        for d in range(-(M1 - 1), M1):
            # pairs (s, t) with s - t = d
            s0 = max(d, 0)
            ss = np.arange(s0, M1 if d >= 0 else M1 + d)
            ts = ss - d
            if len(ss) == 0:
                continue
            v = (X[ss, ts][:, None] * self.c[ss, ts, :]).sum(0)   # over r
            r = np.arange(K)
            ok = (r - d >= 0) & (r - d < K)
            Y[r[ok], (r - d)[ok]] += v[ok]
        return Y

    def adjoint(self, G):
        """Phi^dagger(G) restricted to (M+1)x(M+1)."""
        M1, K = self.M + 1, self.K
        X = np.zeros((M1, M1), dtype=complex)
        r = np.arange(K)
        for d in range(-(M1 - 1), M1):
            ss = np.arange(max(d, 0), M1 if d >= 0 else M1 + d)
            if len(ss) == 0:
                continue
            ts = ss - d
            ok = (r - d >= 0) & (r - d < K)
            gd = np.zeros(K, dtype=complex)
            gd[ok] = G[r[ok], (r - d)[ok]]
            X[ss, ts] = self.c[ss, ts, :] @ gd
        return X

    def trace_loss(self, psi):
        """1 - Tr Phi(rho): truncation loss (should be tiny)."""
        rho = sum(np.outer(x, x.conj()) for x in psi)
        rho = rho / np.trace(rho).real
        return 1 - np.trace(self.apply(rho)).real


def _ent(H):
    w, V = np.linalg.eigh((H + H.conj().T) / 2)
    w = np.clip(w, 0, None)
    pos = w > 1e-300
    lw = np.zeros_like(w); lw[pos] = np.log2(w[pos])
    lw_g = np.where(pos, lw, np.log2(1e-300))
    return -np.sum(w * lw), -(V * (lw_g + 1 / np.log(2))) @ V.conj().T


def coh_info(ch, psi, grad=False):
    """psi: (R, M+1) complex, rows = unnormalized codeword vectors; rho = sum_i |psi_i><psi_i| / Z.
    Returns I_c (bits) and optionally gradient w.r.t. conj(psi) of the normalized objective."""
    Z = np.sum(np.abs(psi) ** 2)
    u = psi / np.sqrt(Z)
    R = u.shape[0]; K = ch.K
    blocks = [[ch.apply(np.outer(u[i], u[j].conj())) for j in range(R)] for i in range(R)]
    Bm = sum(blocks[i][i] for i in range(R))
    RB = np.block(blocks)
    sB, GB = _ent(Bm); sRB, GRB = _ent(RB)
    Ic = sB - sRB
    if not grad:
        return Ic
    # dI = Tr(GB dB) - Tr(GRB dRB);  d/d conj(u_j): Phi^dag(GB) u_j - sum_i Phi^dag(GRB_{ji}) u_i
    PB = ch.adjoint(GB)
    g = np.zeros_like(u)
    for j in range(R):
        g[j] += PB @ u[j]
        for i in range(R):
            g[j] -= ch.adjoint(GRB[j * K:(j + 1) * K, i * K:(i + 1) * K]) @ u[i]
    # normalization: u = psi/sqrt(Z)
    g = (g - np.real(np.vdot(u, g)) * u) / np.sqrt(Z)
    return Ic, g


def gaussian_Ic_inf(tau, g):
    """Infinite-energy Gaussian coherent information of Amp_g o Loss_tau (Holevo-Werner), bits."""
    G = g * tau                     # overall gain
    Y = 2 * g - G - 1               # added noise, vacuum variance = 1 units
    def gg(N): return 0.0 if N <= 0 else (N + 1) * np.log2(N + 1) - N * np.log2(N)
    if G < 1:
        N = Y / (2 * (1 - G)) - 0.5
        return np.log2(G / (1 - G)) - gg(N)
    N = Y / (2 * (G - 1)) - 0.5
    return np.log2(G / (G - 1)) - gg(N)
