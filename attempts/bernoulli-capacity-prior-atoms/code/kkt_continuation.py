#!/usr/bin/env python3
"""Capacity-achieving prior of the n-sample Bernoulli (binomial) channel by KKT continuation.

Channel: theta in [0,1] -> S ~ Bin(n, theta).  For a K-atom prior (theta_j, w_j) put
Q(s) = sum_j w_j P_{theta_j}(s) and f(theta) = D(P_theta || Q) (nats).  The prior is
capacity-achieving iff f(theta) <= V := I(prior) on [0,1] (KKT), with equality on the atoms.

For each n we solve the square KKT system (endpoints 0,1 are atoms, Zieder et al. 2024 Prop. 5)
    f(theta_j) = V            j = 1..K
    g(theta_j) = 0            j = 2..K-1,   g(theta) := theta(1-theta) f'(theta)
    sum_j w_j  = 1
in unknowns (interior atoms, weights, V) by damped Newton, then scan f on a fine grid:
a local max of f above V + tol away from the atoms -> insert an atom there;
a negative weight -> delete that atom; repeat until consistent.  Continuation in n.

FLOATING-POINT ONLY: the output (k_n, gap) is numerical evidence, not a certificate.
Usage:  python kkt_continuation.py NMAX [out.csv]
"""
import sys, math
import numpy as np
from scipy.special import gammaln

def logbinom_matrix(n, th):
    s = np.arange(n + 1)
    lc = gammaln(n + 1) - gammaln(s + 1) - gammaln(n - s + 1)
    th = np.asarray(th, float)
    with np.errstate(divide="ignore", invalid="ignore"):
        lt = np.log(th)[:, None] * s[None, :]
        l1 = np.log1p(-th)[:, None] * (n - s)[None, :]
    lt = np.where(s[None, :] == 0, 0.0, lt)
    l1 = np.where((n - s)[None, :] == 0, 0.0, l1)
    return lc[None, :] + lt + l1          # -inf where pmf is 0

def logmix(LA, w):
    """log sum_j w_j exp(LA[j, s]), robust to all -inf columns."""
    m = LA.max(axis=0)
    mf = np.where(np.isfinite(m), m, 0.0)
    with np.errstate(divide="ignore"):
        return mf + np.log((w[:, None] * np.exp(LA - mf[None, :])).sum(axis=0))

def kkt_funcs(n, th, w, grid):
    """log Q, and f, g on 'grid' points."""
    LA = logbinom_matrix(n, th)
    logQ = logmix(LA, w)
    LG = logbinom_matrix(n, grid)
    PG = np.exp(LG)
    L = np.where(PG > 0, LG - logQ[None, :], 0.0)
    s = np.arange(n + 1)
    f = (PG * L).sum(axis=1)
    g = (PG * (s[None, :] - n * grid[:, None]) * L).sum(axis=1)
    return logQ, f, g

def resid(n, th, w, V):
    K = len(th)
    LA = logbinom_matrix(n, th)
    A = np.exp(LA)
    logQ = logmix(LA, w)
    with np.errstate(invalid="ignore"):
        L = np.where(A > 0, LA - logQ[None, :], 0.0)
    s = np.arange(n + 1)
    f = (A * L).sum(1)
    g = ((A * (s[None, :] - n * th[:, None])) * L).sum(1)
    F = np.concatenate([f - V, g[1:K - 1], [w.sum() - 1.0]])
    return np.abs(F).max()

def newton(n, th, w, iters=60, tol=1e-13, verbose=False):
    """th sorted, th[0]=0, th[-1]=1. Returns th, w, V, residual."""
    K = len(th)
    s = np.arange(n + 1)
    V = None
    for it in range(iters):
        LA = logbinom_matrix(n, th)
        A = np.exp(LA)
        logQ = logmix(LA, w)
        Qinv = np.exp(-logQ)
        L = np.where(A > 0, LA - logQ[None, :], 0.0)
        dev = s[None, :] - n * th[:, None]
        B = A * dev
        f = (A * L).sum(1)
        g = (B * L).sum(1)
        if V is None:
            V = float(w @ f)
        inner = slice(1, K - 1)
        tt = th[inner] * (1 - th[inner])
        # residual
        F = np.concatenate([f - V, g[inner], [w.sum() - 1.0]])
        res = np.abs(F).max()
        if verbose:
            print(it, res)
        if res < tol:
            break
        ADA = (A * Qinv) @ A.T
        ADB = (A * Qinv) @ B.T
        BDA = ADA.T * 0 + (B * Qinv) @ A.T
        BDB = (B * Qinv) @ B.T
        nI = K - 2
        J = np.zeros((2 * K - 1, 2 * K - 1))
        # columns: [interior theta (nI)] [w (K)] [V]
        # rows f_j - V
        J[0:K, 0:nI] = -ADB[:, inner] * (w[inner] / tt)[None, :]
        fp = g[inner] / tt
        J[1 + np.arange(nI), np.arange(nI)] += fp
        J[0:K, nI:nI + K] = -ADA
        J[0:K, -1] = -1.0
        # rows g_j interior
        r = slice(K, K + nI)
        J[r, 0:nI] = -BDB[inner][:, inner] * (w[inner] / tt)[None, :]
        dg = (A[inner] * dev[inner] ** 2 * L[inner]).sum(1) / tt - n * f[inner] + n
        J[K + np.arange(nI), np.arange(nI)] += dg
        J[r, nI:nI + K] = -BDA[inner]
        J[-1, nI:nI + K] = 1.0
        try:
            d = np.linalg.solve(J, -F)
        except np.linalg.LinAlgError:
            d = np.linalg.lstsq(J, -F, rcond=None)[0]
        # damping to keep ordering / bounds
        lam = 1.0
        dth = d[:nI]
        for _ in range(60):
            newth = th.copy(); newth[inner] = th[inner] + lam * dth
            neww = w + lam * d[nI:nI + K]
            if np.all(np.diff(newth) > 0) and newth[1] > 0 and newth[-2] < 1:
                Qn = neww @ np.exp(logbinom_matrix(n, newth))
                if np.all(Qn > 0) and np.all(np.isfinite(Qn)):
                    Fn = resid(n, newth, neww, V + lam * d[-1])
                    if np.isfinite(Fn) and (Fn < (1 - 1e-4 * lam) * res or lam < 1e-6):
                        break
            lam *= 0.5
        th = newth
        w = neww
        V = V + lam * d[-1]
    return th, w, V, res

def scan(n, th, w, V, M=None):
    """Return list of local maxima (theta, f-V) of f on a fine arcsine grid, not at atoms."""
    if M is None:
        M = max(4001, 320 * len(th) + 1)
    phi = np.linspace(0, np.pi / 2, M)
    grid = np.sin(phi) ** 2
    _, f, _ = kkt_funcs(n, th, w, grid)
    out = []
    if not np.all(np.isfinite(f)):
        # some output symbol has Q(s)=0: insert at the middle of the largest arcsine gap
        ph = np.arcsin(np.sqrt(th)); j = int(np.argmax(np.diff(ph)))
        return [(math.sin((ph[j] + ph[j + 1]) / 2) ** 2, np.inf)], np.inf
    for i in range(1, M - 1):
        if f[i] > f[i - 1] and f[i] >= f[i + 1]:
            out.append((grid[i], f[i] - V))
    return out, f.max() - V

def ba_weights(n, th, w=None, iters=4000, tol=1e-14):
    """Blahut-Arimoto for the weights on a fixed finite candidate set th."""
    A = np.exp(logbinom_matrix(n, th))
    LA = logbinom_matrix(n, th)
    w = np.full(len(th), 1.0 / len(th)) if w is None else w.copy()
    for it in range(iters):
        Q = w @ A
        with np.errstate(divide="ignore", invalid="ignore"):
            L = np.where(A > 0, LA - np.log(Q)[None, :], 0.0)
        D = (A * L).sum(1)
        I = w @ D
        if D.max() - I < tol:
            break
        w = w * np.exp(D - D.max()); w /= w.sum()
    return w

def orbits(th):
    """interior atom index groups closed under theta -> 1-theta."""
    K = len(th); seen = set(); out = []
    for j in range(1, K - 1):
        if j in seen: continue
        jm = K - 1 - j
        grp = sorted({j, jm}) if abs(th[j] + th[jm] - 1) < 1e-6 else [j]
        seen.update(grp); out.append(grp)
    return out

def try_set(n, th, w):
    try:
        th2, w2, V, res = newton(n, th, w)
    except Exception:
        return None
    if not np.isfinite(res) or res > 1e-9 or np.any(w2 <= 0):
        return None
    maxima, gap = scan(n, th2, w2, V)
    ph = np.arcsin(np.sqrt(th2))
    bad = [t for (t, val) in maxima if val > 1e-11 and
           np.min(np.abs(ph - math.asin(math.sqrt(t)))) > 1e-3 / math.sqrt(n + 1)]
    return th2, w2, V, res, gap, bad

def reindex(th, w, K2):
    """K2-atom initial guess: interpolate arcsine positions / weight density over index."""
    K = len(th); ph = np.arcsin(np.sqrt(th))
    x = np.linspace(0, K - 1, K2)
    ph2 = np.interp(x, np.arange(K), ph)
    w2 = np.interp(x, np.arange(K), w); w2 /= w2.sum()
    return np.sin(ph2) ** 2, w2

def solve_n(n, th, w, verbose=False):
    # fast path + reindexing path: try K, K+1, K+2 atom configurations
    r = try_set(n, th, w)
    if r is not None and not r[5]:
        return r[:5]
    best = None
    for K2 in [K2 for K2 in (len(th) + 1, len(th) + 2, len(th) - 1) if K2 >= 2]:
        t2, w2 = reindex(th, w, K2)
        r2 = try_set(n, t2, w2)
        if r2 is not None and not r2[5] and (best is None or r2[2] > best[2]):
            best = r2
    if best is not None:
        return best[:5]
    for rnd in range(50):
        r = try_set(n, th, w)
        if r is not None and not r[5]:
            return r[:5]
        if r is not None:
            th, w, V, res, gap, bad = r
            if verbose: print(f"  n={n}: candidates", bad)
            allth = np.concatenate([th, bad]); order = np.argsort(allth)
            cand = allth[order]
            wc = np.concatenate([w, np.zeros(len(bad))])[order] + 0.2 / len(allth)
            wc = ba_weights(n, cand, wc / wc.sum())
        else:
            cand, wc = th, w
        # try the full candidate set, then remove one symmetric orbit at a time
        best = None
        r = try_set(n, cand, wc)
        if r is not None:
            best = r
        else:
            for grp in orbits(cand):
                keep = np.ones(len(cand), bool); keep[grp] = False
                wfull = wc.copy()
                for j in grp:   # hand the removed weight to the two neighbours
                    wfull[j - 1] += wfull[j] / 2; wfull[j + 1] += wfull[j] / 2
                ww = wfull[keep] / wfull[keep].sum()
                r = try_set(n, cand[keep], ww)
                if r is None: continue
                if best is None or r[2] > best[2] + 1e-14:
                    best = r
        if best is None:
            raise RuntimeError("no admissible subset at n=%d" % n)
        th, w = best[0], best[1]
        if not best[5]:
            return best[:5]
    raise RuntimeError("no convergence at n=%d" % n)

def run(nmax, out=None, verbose=False):
    th = np.array([0.0, 1.0]); w = np.array([0.5, 0.5])
    rows = []
    n = 1
    while n <= nmax:
        # rescale atoms from previous n in arcsine coordinate (positions roughly stable)
        th, w, V, res, gap = solve_n(n, th, w, verbose)
        rows.append((n, len(th), V / math.log(2), res, gap))
        if verbose or n % 50 == 0 or n < 40:
            print(n, len(th), V / math.log(2), res, gap, flush=True)
        if out:
            np.save(f"{out}_atoms_{n}.npy", np.vstack([th, w])) if n in SAVE else None
        n = n + 1 if n < STEP1 else n + max(1, n // STEPDIV)
    return rows

SAVE = set()
STEP1 = 10**9
STEPDIV = 100

if __name__ == "__main__":
    nmax = int(sys.argv[1])
    out = sys.argv[2] if len(sys.argv) > 2 else None
    if len(sys.argv) > 3:
        STEP1 = int(sys.argv[3])
    SAVE = {10, 20, 50, 100, 200, 500, 1000, 2000, 3000, 5000}
    rows = run(nmax, out)
    if out:
        with open(out + ".csv", "w") as fh:
            fh.write("n,k,C_bits,newton_residual,grid_kkt_gap_nats\n")
            for r in rows:
                fh.write("%d,%d,%.15f,%.3e,%.3e\n" % r)
