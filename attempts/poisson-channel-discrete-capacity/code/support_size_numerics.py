"""Numerical support size of the capacity-achieving input of the peak-constrained
discrete-time Poisson channel (dark current lam0, peak A, no mean constraint).

Method.
 1. Blahut-Arimoto on a fine grid uniform in r = 2 sqrt(x + lam0) (the
    variance-stabilising coordinate), x in [0, A].  Output alphabet truncated at
    Ymax with tail mass < 1e-14 for every input.
 2. Atom refinement: the grid mass is clustered into atoms (contiguous runs of
    mass), each cluster is replaced by one atom at its mass barycentre, and the
    atom positions and weights are then polished by projected-gradient ascent
    on I(X;Y) (positions free inside [0, A]; weights via one BA step).
 3. Certificate (duality): for every P_Y, C <= max_x D(W(.|x) || P_Y).
    We evaluate i(x) = D(W(.|x) || P_Y*) on a dense grid (plus the atoms), and
    report the lower bound I(P_X*), the upper bound max_x i(x), and their gap.
    The reported support size N is the number of polished atoms with weight
    > 1e-12; it is only as reliable as the gap is small (see the attempt file).
Floating point (float64); not interval certified.
Usage: python3 support_size_numerics.py A [lam0]
"""
import sys
import numpy as np
from scipy.special import gammaln

LN2 = np.log(2.0)


def kernel(xs, ys, lam0):
    """log W(y|x) for Poisson(x+lam0); rows = xs, cols = ys."""
    lamb = xs[:, None] + lam0
    with np.errstate(divide="ignore", invalid="ignore"):
        lw = ys[None, :] * np.log(lamb) - lamb - gammaln(ys[None, :] + 1)
    lw = np.where(lamb == 0, np.where(ys[None, :] == 0, 0.0, -np.inf), lw)
    return lw


def divergences(lW, py):
    """i(x) = D(W(.|x) || py) in nats, for each row of lW."""
    W = np.exp(lW)
    with np.errstate(divide="ignore", invalid="ignore"):
        t = np.where(W > 0, W * (lW - np.log(np.maximum(py, 1e-300))[None, :]), 0.0)
    return t.sum(axis=1)


def blahut_arimoto(lW, iters, tol=1e-12, p=None):
    W = np.exp(lW)
    G = W.shape[0]
    p = np.full(G, 1.0 / G) if p is None else p
    for it in range(iters):
        py = p @ W
        d = divergences(lW, py)
        lo = float(p @ d)
        hi = float(d.max())
        if hi - lo < tol:
            break
        p = p * np.exp(d - d.max())
        p /= p.sum()
    return p, lo, hi


def newton_weights(lWa, w=None, iters=200):
    """Maximise I(w) = sum_j w_j D(W_j || w W) over the simplex by active-set
    Newton: Hessian H_jk = -sum_y W_jy W_ky / p_y, equality constraint sum w = 1;
    atoms whose weight would turn negative are dropped (they can be re-added by
    the outer column-generation loop).  Returns (w, active mask)."""
    W = np.exp(lWa)
    n = W.shape[0]
    w = np.full(n, 1.0 / n) if w is None else w.copy()
    act = np.ones(n, bool)
    for _ in range(iters):
        idx = np.where(act)[0]
        py = w[idx] @ W[idx]
        d = divergences(lWa[idx], py)
        g = d - 1.0
        Wi = W[idx] / np.sqrt(np.maximum(py, 1e-300))[None, :]
        H = -(Wi @ Wi.T)
        k = len(idx)
        K = np.zeros((k + 1, k + 1)); K[:k, :k] = H; K[:k, k] = 1; K[k, :k] = 1
        rhs = np.concatenate([-g, [0.0]])
        try:
            sol = np.linalg.solve(K, rhs)
        except np.linalg.LinAlgError:
            sol = np.linalg.lstsq(K, rhs, rcond=None)[0]
        step = sol[:k]
        wi = w[idx]
        neg = step < 0
        tmax = np.min(-wi[neg] / step[neg]) if neg.any() else np.inf
        if tmax < 1.0:
            j = idx[neg][np.argmin(-wi[neg] / step[neg])]
            w[idx] = wi + tmax * step
            w[j] = 0.0; act[j] = False
            w[act] = np.maximum(w[act], 0); w /= w.sum()
            continue
        w[idx] = wi + step
        if np.max(np.abs(step)) < 1e-14:
            break
    w[~act] = 0.0
    return w / w.sum(), act


def polish_positions(ax, aw, ys, lam0, A, maxiter=300):
    """L-BFGS-B on atom positions (in r = 2 sqrt(x+lam0) coordinates) with the
    weights re-optimised by Newton at every evaluation.  By the envelope theorem
    dI/dx_j = w_j * sum_y dW(y|x_j)/dx log(W(y|x_j)/p_y)."""
    from scipy.optimize import minimize
    r_lo, r_hi = 2 * np.sqrt(lam0), 2 * np.sqrt(A + lam0)
    state = {"w": aw.copy()}

    def f(r):
        x = np.clip(r * r / 4 - lam0, 0, A)
        lW = kernel(x, ys, lam0)
        w, act = newton_weights(lW, state["w"])
        state["w"] = np.where(act, np.maximum(w, 1e-12), 1e-12); state["w"] /= state["w"].sum()
        W = np.exp(lW)
        py = w @ W
        I = float(w @ divergences(lW, py))
        lam = x + lam0
        with np.errstate(divide="ignore", invalid="ignore"):
            score = np.where(lam[:, None] > 0, ys[None, :] / lam[:, None] - 1.0, 0.0)
            lr = np.where(W > 0, lW - np.log(np.maximum(py, 1e-300))[None, :], 0.0)
        gx = w * (W * score * lr).sum(axis=1)
        return -I, -gx * (r / 2)          # dx/dr = r/2

    r0 = 2 * np.sqrt(ax + lam0)
    res = minimize(f, r0, jac=True, method="L-BFGS-B", bounds=[(r_lo, r_hi)] * len(r0),
                   options={"maxiter": maxiter, "ftol": 1e-16, "gtol": 1e-12})
    x = np.clip(res.x ** 2 / 4 - lam0, 0, A)
    w, act = newton_weights(kernel(x, ys, lam0), state["w"])
    keep = act & (w > 1e-15)
    o = np.argsort(x[keep])
    return x[keep][o], (w[keep] / w[keep].sum())[o]


def local_maxima(xs, d):
    """Indices of local maxima of d on the grid xs (endpoints included)."""
    idx = []
    n = len(d)
    for k in range(n):
        left = d[k - 1] if k > 0 else -np.inf
        right = d[k + 1] if k < n - 1 else -np.inf
        if d[k] >= left and d[k] > right or (d[k] > left and d[k] >= right):
            idx.append(k)
    return np.array(idx, dtype=int)


def refine_max(x0, h, ys, lam0, py, A, steps=40):
    """Golden-section refinement of a local max of i(x) on [x0-h, x0+h] in r-coords."""
    r = lambda x: 2 * np.sqrt(x + lam0)
    xr = lambda rr: np.clip(rr * rr / 4 - lam0, 0, A)
    a, b = max(r(0), r(x0) - h), min(r(A), r(x0) + h)
    f = lambda rr: float(divergences(kernel(np.array([xr(rr)]), ys, lam0), py)[0])
    g = (np.sqrt(5) - 1) / 2
    c, d_ = b - g * (b - a), a + g * (b - a)
    fc, fd = f(c), f(d_)
    for _ in range(steps):
        if fc > fd:
            b, d_, fd = d_, c, fc
            c = b - g * (b - a); fc = f(c)
        else:
            a, c, fc = c, d_, fd
            d_ = a + g * (b - a); fd = f(d_)
    cand = [(f(a), a), (fc, c), (fd, d_), (f(b), b)]
    return xr(max(cand)[1])


def solve(A, lam0=0.0, pts_per_unit=40, ba_iters=4000, outer=60, tol=1e-12, verbose=True):
    ymax = int(A + lam0 + 12 * np.sqrt(A + lam0 + 1) + 30)
    ys = np.arange(ymax + 1, dtype=float)
    r0, r1 = 2 * np.sqrt(lam0), 2 * np.sqrt(A + lam0)
    G = max(400, int((r1 - r0) * pts_per_unit))
    rs = np.linspace(r0, r1, G)
    xs = np.clip(rs ** 2 / 4 - lam0, 0, A)
    lWg = kernel(xs, ys, lam0)
    p, lo, hi = blahut_arimoto(lWg, ba_iters, tol=1e-9)
    py = p @ np.exp(lWg)
    h = 2.0 * (r1 - r0) / G
    rc = lambda x: 2 * np.sqrt(x + lam0)
    # initial atoms: refined local maxima of i(x) under the BA output law
    d = divergences(lWg, py)
    km = local_maxima(xs, d)
    ax = np.unique(np.array([refine_max(xs[k], h, ys, lam0, py, A) for k in km[d[km] > d.max() - 0.05]]))
    aw = None
    for it in range(outer):
        # column generation: keep current atoms, add refined maxima of i(x) above I_lo
        lWa = kernel(ax, ys, lam0)
        w0 = None if aw is None or len(aw) != len(ax) else aw
        aw, _, _ = blahut_arimoto(lWa, 50, tol=1e-13, p=w0)   # a few BA steps, then Newton
        aw, act = newton_weights(lWa, aw)
        keep = act & (aw > 1e-15)
        ax, aw = ax[keep], aw[keep] / aw[keep].sum()
        if len(ax) > 2:
            ax, aw = polish_positions(ax, aw, ys, lam0, A)
            # merge atoms that the polish drove together (closer than 0.05 in r)
            rr = 2 * np.sqrt(ax + lam0)
            grp = [[0]]
            for k in range(1, len(ax)):
                (grp[-1].append(k) if rr[k] - rr[grp[-1][-1]] < 0.05 else grp.append([k]))
            ax = np.array([np.average(ax[g], weights=aw[g]) for g in grp]); aw = np.array([aw[g].sum() for g in grp])
            aw, act = newton_weights(kernel(ax, ys, lam0), aw); ax, aw = ax[act], aw[act] / aw[act].sum()
        lWa = kernel(ax, ys, lam0)
        py = aw @ np.exp(lWa)
        I_lo = float(aw @ divergences(lWa, py))
        dg = divergences(lWg, py)
        cand = np.array([refine_max(xs[k], h, ys, lam0, py, A) for k in local_maxima(xs, dg)])
        dc = divergences(kernel(cand, ys, lam0), py)
        C_hi = max(float(dg.max()), float(dc.max()))
        if verbose > 1: print(it, len(ax), I_lo, C_hi)
        if C_hi - I_lo < tol:
            break
        new_pts = cand[dc > I_lo + 1e-14]
        if len(new_pts):
            ax = np.concatenate([ax, new_pts]); aw = np.concatenate([aw, np.full(len(new_pts), 1e-3)])
            order = np.argsort(ax); ax, aw = ax[order], aw[order] / aw.sum()
    # count atoms: merge points closer than 0.02 in r = 2 sqrt(x + lam0)
    groups = [[0]]
    for k in range(1, len(ax)):
        (groups[-1].append(k) if rc(ax[k]) - rc(ax[groups[-1][-1]]) < 0.02 else groups.append([k]))
    ax = np.array([np.average(ax[g], weights=aw[g]) for g in groups])
    aw = np.array([aw[g].sum() for g in groups])
    N = len(ax)
    dg = divergences(lWg, py)
    lm = local_maxima(xs, dg)
    lvl = np.array([float(divergences(kernel(np.array([refine_max(xs[k], h, ys, lam0, py, A)]), ys, lam0), py)[0]) for k in lm])
    N_kkt = int((lvl > I_lo - max(10 * (C_hi - I_lo), 1e-9)).sum())
    second = np.sort(lvl[lvl <= I_lo - max(10 * (C_hi - I_lo), 1e-9)])[-1:] if (lvl <= I_lo - 1e-9).any() else []
    if verbose:
        print(f"   KKT count (local maxima of i(x) at level C): {N_kkt};  highest off-support local max is "
              f"{(I_lo - second[0]) / LN2 if len(second) else float('nan'):.3e} bits below C")
        print(f"A={A:g} lam0={lam0:g}: N={N}  I_lo={I_lo / LN2:.12f} bits  "
              f"dual_hi={C_hi / LN2:.12f} bits  gap={(C_hi - I_lo) / LN2:.2e}  "
              f"(grid G={G}, outer iters {it + 1})  min weight={aw.min():.2e}")
    return N, I_lo, C_hi, ax, aw, N_kkt


if __name__ == "__main__":
    A = float(sys.argv[1]); lam0 = float(sys.argv[2]) if len(sys.argv) > 2 else 0.0
    N, lo, hi, ax, aw, nk = solve(A, lam0)
    print("atoms:", np.round(ax, 4).tolist())
