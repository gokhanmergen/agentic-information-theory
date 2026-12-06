"""Exact optimizers of the peak-constrained discrete-time Poisson channel by
joint Newton on the KKT system plus continuation in the peak A.

Channel: Y ~ Poisson(x + lam0), 0 <= x <= A, no mean constraint (frozen
Statement uses C(lam0, A, A)).  Everything is in nats internally.

KKT system at a fixed support {x_1 < ... < x_N} with x_1 = 0, x_N = A:
    i(x_j) = C                 for all j        (N equations)
    i'(x_j) = 0                for 1 < j < N    (N-2 equations)
    sum_j w_j = 1                                (1 equation)
unknowns: w_1..w_N, interior x_j, C.  i(x) = D(W(.|x) || P_Y).
The Jacobian is analytic (see jacobian()).  After each Newton solve the
support is checked globally: i(x) is evaluated on a grid of spacing `dr` in
r = 2 sqrt(x + lam0), every local maximum is refined by golden section, and
  * if some local max exceeds C by more than `add_tol`, an atom is inserted
    there (this is how new atoms are born as A grows);
  * atoms whose Newton weight goes nonpositive are removed.
The reported certificate is the dual gap  max_x i(x) - I(P_X)  (float64,
grid + refinement, not interval-certified).  Endpoint atoms are verified
a posteriori: the solution is accepted only if the global check passes.

Continuation: A_{k+1} = A_k (1 + h) (on failure the step factor is
retried as h*(2, 4, 1/2, 8, 1/4, 16): Newton is ill-conditioned right at
the birth of a new atom, so the solver jumps over births); old atoms are mapped by
r -> r + (L' - L) (r / L)^4 (bottom profile kept, top endpoint moved to L').

Usage:  python3 kkt_newton_continuation.py LAM0 AMAX [H] [OUTFILE]
Writes one JSON line per recorded peak (atoms in x, weights, C, gap, N, N_kkt).
"""
import json
import sys
import time

import numpy as np
from scipy.special import gammaln

LN2 = np.log(2.0)


class Chan:
    def __init__(self, A, lam0):
        self.A, self.lam0 = A, lam0
        ymax = int(A + lam0 + 14 * np.sqrt(A + lam0 + 1) + 40)
        self.ys = np.arange(ymax + 1, dtype=float)
        self.lgy = gammaln(self.ys + 1)

    def logW(self, xs):
        mu = np.asarray(xs, float)[:, None] + self.lam0
        y = self.ys[None, :]
        with np.errstate(divide="ignore", invalid="ignore"):
            lw = y * np.log(mu) - mu - self.lgy[None, :]
        lw = np.where(mu == 0, np.where(y == 0, 0.0, -np.inf), lw)
        return lw

    def score_curv(self, xs):
        mu = np.asarray(xs, float)[:, None] + self.lam0
        s = self.ys[None, :] / mu - 1.0
        return s, s * s - self.ys[None, :] / mu ** 2

    def idiv(self, xs, lp, chunk=400):
        """i(x) = sum_y W log(W/p) for an array of x."""
        out = np.empty(len(xs))
        for s in range(0, len(xs), chunk):
            lw = self.logW(xs[s:s + chunk])
            W = np.exp(lw)
            with np.errstate(invalid="ignore"):
                t = np.where(W > 0, W * (lw - lp[None, :]), 0.0)
            out[s:s + chunk] = t.sum(1)
        return out


def residual_and_jac(ch, x, w, C, need_jac=True):
    N = len(x)
    lw = ch.logW(x)
    W = np.exp(lw)
    p = w @ W
    lp = np.log(np.maximum(p, 1e-320))
    with np.errstate(invalid="ignore"):
        L = np.where(W > 0, lw - lp[None, :], 0.0)
    i_val = (W * L).sum(1)
    I = float(w @ i_val)
    inter = np.arange(1, N - 1)
    s, c2 = ch.score_curv(x[inter])                         # d log W/dx, W''/W
    Wp = W[inter] * s                                       # dW/dx
    Wpp = W[inter] * c2
    ip = (Wp * L[inter]).sum(1)
    F = np.concatenate([i_val - C, ip, [w.sum() - 1.0]])
    if not need_jac:
        return F, I, p, lp, i_val
    M = len(inter)
    ipp = (Wpp * L[inter]).sum(1) + (W[inter] * s * s).sum(1)
    Wn = W / p[None, :]
    Wpn = Wp / p[None, :]
    J = np.zeros((N + M + 1, N + M + 1))
    # F1 rows
    J[:N, :N] = -Wn @ W.T
    J[:N, N:N + M] = -(Wn @ Wp.T) * w[inter][None, :]
    J[inter, N + np.arange(M)] += ip
    J[:N, -1] = -1.0
    # F2 rows
    J[N:N + M, :N] = -Wpn @ W.T
    J[N:N + M, N:N + M] = -(Wpn @ Wp.T) * w[inter][None, :]
    J[N + np.arange(M), N + np.arange(M)] += ipp
    # sum row
    J[-1, :N] = 1.0
    return F, I, p, lp, i_val, J


def newton(ch, x, w, C=None, iters=60, tol=1e-13):
    x, w = x.copy(), w.copy()
    if C is None:
        F, I, *_ = residual_and_jac(ch, x, w, 0.0, need_jac=False)
        C = I
    N = len(x)
    inter = np.arange(1, N - 1)
    for it in range(iters):
        F, I, p, lp, iv, J = residual_and_jac(ch, x, w, C)
        nrm = np.linalg.norm(F)
        if nrm < tol:
            return x, w, C, True, nrm
        try:
            d = -np.linalg.solve(J, F)
        except np.linalg.LinAlgError:
            d = -np.linalg.lstsq(J, F, rcond=None)[0]
        dw, dx, dC = d[:N], d[N:N + len(inter)], d[-1]
        t = 1.0
        # keep positions ordered and inside, weights positive (allow approach to 0)
        for _ in range(40):
            xn = x.copy(); xn[inter] = x[inter] + t * dx
            wn = w + t * dw
            ok = np.all(np.diff(xn) > 1e-9) and np.all(wn > 0)
            if ok:
                Fn = residual_and_jac(ch, xn, wn, C + t * dC, need_jac=False)[0]
                if np.linalg.norm(Fn) < (1 - 1e-4 * t) * nrm or nrm < 1e-10:
                    break
            t *= 0.5
        else:
            return x, w, C, False, nrm
        x, w, C = xn, wn, C + t * dC
    F = residual_and_jac(ch, x, w, C, need_jac=False)[0]
    return x, w, C, np.linalg.norm(F) < 1e-10, np.linalg.norm(F)


def weight_newton(ch, x, w, ba_iters=400, iters=60):
    """Maximise the concave I(w) at fixed positions: Blahut-Arimoto steps
    (monotone, positivity preserving), then Newton on the simplex with
    backtracking that keeps every weight positive.  Atoms are dropped only
    at the end, if their weight fell below 1e-14.  Returns (w, active)."""
    lw = ch.logW(x)
    W = np.exp(lw)
    w = np.maximum(w.copy(), 1e-12); w /= w.sum()

    def iv(w):
        p = w @ W; lp = np.log(np.maximum(p, 1e-320))
        with np.errstate(invalid="ignore"):
            return np.where(W > 0, W * (lw - lp[None, :]), 0.0).sum(1), p
    for _ in range(ba_iters):
        d, p = iv(w)
        if d.max() - w @ d < 1e-9:
            break
        w = w * np.exp(d - d.max()); w /= w.sum()
    for _ in range(iters):
        d, p = iv(w); I = w @ d
        Wi = W / np.sqrt(p)[None, :]
        H = -(Wi @ Wi.T); n = len(w)
        K = np.zeros((n + 1, n + 1)); K[:n, :n] = H; K[:n, n] = 1; K[n, :n] = 1
        step = np.linalg.lstsq(K, np.concatenate([-(d - 1.0), [0.0]]), rcond=None)[0][:n]
        t = 1.0
        neg = step < 0
        if neg.any():
            t = min(1.0, 0.99 * np.min(-w[neg] / step[neg]))
        while t > 1e-12:
            wn = w + t * step
            if np.all(wn > 0) and iv(wn)[0] @ wn >= I - 1e-15:
                break
            t /= 2
        w = wn / wn.sum()
        if np.abs(t * step).max() < 1e-15:
            break
    act = w > 1e-14
    w = np.where(act, w, 0.0)
    return w / w.sum(), act


def global_check(ch, lp, dr=0.04):
    """Local maxima of i on [0, A] (grid in r + golden refinement)."""
    lam0, A = ch.lam0, ch.A
    r0, r1 = 2 * np.sqrt(lam0), 2 * np.sqrt(A + lam0)
    rs = np.linspace(r0, r1, max(200, int((r1 - r0) / dr)))
    xs = np.clip(rs ** 2 / 4 - lam0, 0, A)
    d = ch.idiv(xs, lp)
    n = len(d)
    pk = [k for k in range(n) if (k == 0 or d[k] >= d[k - 1]) and (k == n - 1 or d[k] >= d[k + 1])]
    out = []
    g = (np.sqrt(5) - 1) / 2
    f = lambda rr: float(ch.idiv(np.array([np.clip(rr * rr / 4 - lam0, 0, A)]), lp)[0])
    h = rs[1] - rs[0]
    for k in pk:
        if k == 0 or k == n - 1:
            out.append((xs[k], d[k])); continue
        a, b = rs[k] - h, rs[k] + h
        c, e = b - g * (b - a), a + g * (b - a); fc, fe = f(c), f(e)
        for _ in range(45):
            if fc > fe:
                b, e, fe = e, c, fc; c = b - g * (b - a); fc = f(c)
            else:
                a, c, fc = c, e, fe; e = a + g * (b - a); fe = f(e)
        rr = c if fc > fe else e
        out.append((float(np.clip(rr * rr / 4 - lam0, 0, A)), max(fc, fe)))
    return out


def polish(ch, x, w, maxiter=3000):
    """Monotone ascent fallback: L-BFGS-B on interior positions (r-coords),
    weights re-optimised by weight_newton at every evaluation; gradient by the
    envelope theorem dI/dx_j = w_j i'(x_j)."""
    from scipy.optimize import minimize
    lam0, A = ch.lam0, ch.A
    st = {"w": w.copy()}
    N = len(x)

    def f(rint):
        xx = x.copy(); xx[1:-1] = np.clip(rint ** 2 / 4 - lam0, 0, A)
        ww, act = weight_newton(ch, xx, np.maximum(st["w"], 1e-9) / np.maximum(st["w"], 1e-9).sum(), ba_iters=10, iters=20)
        st["w"] = ww
        F, I, p, lp, iv = residual_and_jac(ch, xx, ww, 0.0, need_jac=False)
        ip = F[N:N + N - 2]
        return -I, -(ww[1:-1] * ip) * (rint / 2)

    r0 = 2 * np.sqrt(x[1:-1] + lam0)
    lo, hi = 2 * np.sqrt(lam0), 2 * np.sqrt(A + lam0)
    res = minimize(f, r0, jac=True, method="L-BFGS-B", bounds=[(lo, hi)] * len(r0),
                   options={"maxiter": maxiter, "ftol": 1e-16, "gtol": 1e-12})
    xx = x.copy(); xx[1:-1] = np.clip(res.x ** 2 / 4 - lam0, 0, A)
    o = np.argsort(xx); xx = xx[o]
    ww, act = weight_newton(ch, xx, np.maximum(st["w"][o], 1e-9) / np.maximum(st["w"][o], 1e-9).sum())
    # merge atoms closer than 0.03 in r, drop zero-weight interior atoms
    rr = 2 * np.sqrt(xx + lam0)
    keep = (ww > 1e-12); keep[0] = keep[-1] = True
    xx, ww, rr = xx[keep], ww[keep], rr[keep]
    gx, gw = [xx[0]], [ww[0]]
    for z, v, q in zip(xx[1:], ww[1:], rr[1:]):
        if q - 2 * np.sqrt(gx[-1] + lam0) < 0.03:
            if z == A:
                gx[-1], gw[-1] = z, gw[-1] + v
            elif gx[-1] != 0.0:
                gx[-1] = (gx[-1] * gw[-1] + z * v) / (gw[-1] + v); gw[-1] += v
            else:
                gw[-1] += v
        else:
            gx.append(z); gw.append(v)
    ww = np.array(gw); return np.array(gx), ww / ww.sum()


def solve_at(ch, x, w, add_tol=1e-12, verbose=False, max_outer=40):
    lam0, A = ch.lam0, ch.A
    rc = lambda z: 2 * np.sqrt(z + lam0)
    C = None
    for outer in range(max_outer):
        w, act = weight_newton(ch, x, w)
        keep = act | (np.arange(len(x)) == 0) | (np.arange(len(x)) == len(x) - 1)
        x, w = x[keep], np.maximum(w[keep], 1e-6); w /= w.sum()
        x2, w2, C2, ok, nrm = newton(ch, x, w)
        if not ok:
            if verbose: print("   newton failed, nrm", nrm, "N", len(x), "-> polish")
            if len(x) > 2:
                x, w = polish(ch, x, w)
            x2, w2, C2, ok, nrm = newton(ch, x, w)
            if not ok:
                if verbose: print("   newton failed again, nrm", nrm, "-> drop smallest interior atom")
                if len(x) <= 2:
                    return None
                j = 1 + int(np.argmin(w[1:-1]))
                x = np.delete(x, j); w = np.delete(w, j); w /= w.sum()
                continue
        x, w, C = x2, w2, C2
        F, I, p, lp, iv = residual_and_jac(ch, x, w, C, need_jac=False)
        peaks = global_check(ch, lp)
        cmax = max(v for _, v in peaks)
        bad = [(z, v) for z, v in peaks if v > I + add_tol and np.min(np.abs(rc(x) - rc(z))) > 0.02]
        if not bad:
            return dict(x=x, w=w, C=I, upper=max(cmax, iv.max()), peaks=peaks)
        if verbose: print("   inserting", [(round(rc(z), 3), v - I) for z, v in bad])
        for z, v in [max(bad, key=lambda t: t[1])]:   # one insertion at a time
            k = np.searchsorted(x, z)
            if 0 < k < len(x) and z < A:
                x = np.insert(x, k, z); w = np.insert(w, k, 1e-3)
            elif z >= A:
                # i peaks at the endpoint region: shift previous top interior
                x = np.insert(x, len(x) - 1, A * 0.999); w = np.insert(w, len(w) - 1, 1e-3)
        w /= w.sum()
    return None


def kkt_count(ch, res, rel=1e-9):
    peaks = res["peaks"]; I = res["C"]
    lv = np.array([v for _, v in peaks])
    on = lv > I - rel
    off = lv[~on]
    return int(on.sum()), (I - off.max()) if len(off) else np.nan


def run(lam0, Amax, h=0.02, out=None, A0=None):
    """Continuation in A with adaptive step: on failure the step is halved
    (up to 8 times).  If `out` already has records for this lam0, resume
    from the last one."""
    rec0 = None
    if out:
        try:
            with open(out) as g:
                for line in g:
                    r = json.loads(line)
                    if r["lam0"] == lam0:
                        rec0 = r
        except FileNotFoundError:
            pass
    if rec0:
        A = rec0["A"]; ch = Chan(A, lam0)
        res = solve_at(ch, np.array(rec0["x"]), np.array(rec0["w"]))
        skip_first = True
    else:
        A = A0 if A0 else (2.0 if lam0 == 0 else 1.0)
        ch = Chan(A, lam0)
        res = solve_at(ch, np.array([0.0, A]), np.array([0.5, 0.5]))
        skip_first = False
    f = open(out, "a") if out else None
    while True:
        x, w = res["x"], res["w"]
        Nk, sep = kkt_count(ch, res)
        rec = dict(A=A, lam0=lam0, N=len(x), N_kkt=Nk, C_bits=res["C"] / LN2,
                   gap_bits=(res["upper"] - res["C"]) / LN2, min_w=float(w.min()),
                   offsupport_sep_bits=float(sep / LN2) if np.isfinite(sep) else None,
                   x=x.tolist(), w=w.tolist())
        if f and not skip_first:
            f.write(json.dumps(rec) + "\n"); f.flush()
        skip_first = False
        print(f"A={A:9.3f} N={len(x):3d} Nkkt={Nk:3d} C={rec['C_bits']:.12f} gap={rec['gap_bits']:.1e} "
              f"minw={w.min():.2e} sep={rec['offsupport_sep_bits']}", flush=True)
        if A >= Amax:
            break
        for fac in (1, 2, 4, 0.5, 8, 0.25, 16):
            hh = h * fac
            An = min(A * (1 + hh), Amax)
            L, Ln = 2 * np.sqrt(A + lam0), 2 * np.sqrt(An + lam0)
            r = 2 * np.sqrt(x + lam0)
            rn = r + (Ln - L) * ((r - r[0]) / (L - r[0])) ** 4
            xn = np.clip(rn ** 2 / 4 - lam0, 0, An); xn[0] = 0.0; xn[-1] = An
            chn = Chan(An, lam0)
            res2 = solve_at(chn, xn, w.copy())
            if res2 is not None:
                break
        if res2 is None:
            print("FAILED at", An); break
        A, ch, res = An, chn, res2
    if f:
        f.close()


if __name__ == "__main__":
    lam0 = float(sys.argv[1]); Amax = float(sys.argv[2])
    h = float(sys.argv[3]) if len(sys.argv) > 3 else 0.02
    out = sys.argv[4] if len(sys.argv) > 4 else None
    run(lam0, Amax, h, out)
