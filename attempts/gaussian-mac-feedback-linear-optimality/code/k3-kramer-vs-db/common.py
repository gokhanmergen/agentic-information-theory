"""Shared helpers: Gaussian cut-set functions, dependence-balance (DB) slacks,
Kramer / AWKJ-Theorem-2 linear-feedback rate points, and closed-form references.

Units: bits per real channel use, noise variance N = 1 (so P is the SNR).
"""
import itertools
import numpy as np
from scipy.optimize import brentq

K = 3
SUBSETS = [S for r in range(1, K + 1) for S in itertools.combinations(range(K), r)]
# partitions of {0,1,2} into >= 2 blocks (dependence-balance constraints)
PARTITIONS = [((0,), (1,), (2,)), ((0,), (1, 2)), ((1,), (0, 2)), ((2,), (0, 1))]


def C(x):
    return 0.5 * np.log2(1.0 + x)


def cond_sum_var(Q, S):
    """Var(sum_{j in S} X_j | X_{S^c}) for a real covariance Q."""
    S = list(S)
    Sc = [j for j in range(Q.shape[0]) if j not in S]
    one = np.ones(len(S))
    A = Q[np.ix_(S, S)]
    if Sc:
        B = Q[np.ix_(S, Sc)]
        D = Q[np.ix_(Sc, Sc)]
        A = A - B @ np.linalg.pinv(D, rcond=1e-13, hermitian=True) @ B.T
    return max(float(one @ A @ one), 0.0)


def fvec(Q):
    """Cut-set values f_S(Q) = I(X_S; Y | X_{S^c}) for all S in SUBSETS (dict)."""
    return {S: C(cond_sum_var(Q, S)) for S in SUBSETS}


def db_slacks(f):
    """g_pi = f_123 - sum_{G in pi} I(X_G;Y)  >= 0 is the DB constraint for partition pi.
    Uses I(X_G;Y) = f_123 - f_{G^c}."""
    full = (0, 1, 2)
    out = []
    for pi in PARTITIONS:
        s = 0.0
        for G in pi:
            Gc = tuple(j for j in full if j not in G)
            s += f[full] - f[Gc]
        out.append(f[full] - s)
    return np.array(out)


# ---------- Kramer's code, AWKJ (2012) Theorem 2, in closed form ----------
def kramer_K(a):
    """Unique PD solution of K = A K A^H - (A K 1)(1 + 1'K1)^{-1}(A K 1)^H,
    A = diag(a), |a_j|>1 distinct.  K^{-1} = L with L_jk = 1/(conj(a_j) a_k - 1)."""
    a = np.asarray(a, dtype=complex)
    L = 1.0 / (np.conj(a)[:, None] * a[None, :] - 1.0)
    return np.linalg.inv(L)


def kramer_point(a):
    """Rates (bits/real use) log2|a_j| and powers K*_jj of Kramer's code."""
    a = np.asarray(a, dtype=complex)
    rates = np.log2(np.abs(a))
    bad = (rates, np.full(len(a), np.inf), None)
    if not np.all(np.isfinite(a)) or np.any(np.abs(a) <= 1.0):
        return bad
    with np.errstate(all='ignore'):
        Kst = kramer_K(a)
    if not np.all(np.isfinite(Kst)):
        return bad
    Kst = 0.5 * (Kst + Kst.conj().T)
    # validate: PSD, DARE residual, determinant identity prod|a_j|^2 = 1 + 1'K1
    one = np.ones(len(a)); A = np.diag(a)
    AK1 = A @ Kst @ one
    res = A @ Kst @ A.conj().T - np.outer(AK1, AK1.conj()) / (1 + np.real(one @ Kst @ one)) - Kst
    scale = max(1.0, np.max(np.abs(Kst)))
    if (np.min(np.linalg.eigvalsh(Kst)) < -1e-9 * scale or np.max(np.abs(res)) > 1e-7 * scale
            or abs(rates.sum() - 0.5 * np.log2(1 + np.real(one @ Kst @ one))) > 1e-7):
        return bad
    return rates, np.real(np.diag(Kst)), Kst


# ---------- references ----------
def phi_sym(Kusers, P):
    """phi in [1,K] solving (1+K P phi)^{K-1} = (1+P phi (K-phi))^K (AWKJ eq. (3))."""
    if Kusers == 1:
        return 1.0
    g = lambda ph: (Kusers - 1) * np.log1p(Kusers * P * ph) - Kusers * np.log1p(P * ph * (Kusers - ph))
    return brentq(g, 1.0 + 1e-12, Kusers - 1e-12) if g(1.0 + 1e-12) < 0 else 1.0


def csum_sym(Kusers, P):
    return C(Kusers * P * phi_sym(Kusers, P))


def ozarow_rho_star(P):
    """Ozarow equal-power optimal correlation: (1+P(1-r^2))^2 = 1 + 2P(1+r)."""
    g = lambda r: 2 * np.log1p(P * (1 - r * r)) - np.log1p(2 * P * (1 + r))
    return brentq(g, 0.0, 1.0 - 1e-15)


def ozarow_weighted(P, w1, w2, ngrid=20001):
    """max w1 R1 + w2 R2 over Ozarow's equal-power region (K=2)."""
    rs = ozarow_rho_star(P)
    best = -np.inf
    for r in np.linspace(0.0, rs, ngrid):
        a = C(P * (1 - r * r))
        s = C(2 * P * (1 + r))
        # pentagon {R1<=a, R2<=a, R1+R2<=s}, s <= 2a for r<=rs
        hi, lo = (w1, w2) if w1 >= w2 else (w2, w1)
        val = hi * a + lo * (s - a)
        best = max(best, val)
    return best
