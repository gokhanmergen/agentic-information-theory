"""High-precision KKT solver for the amplitude-constrained AWGN CAID using python-flint (arb).

Same mathematics as awgn_caid.py (see its docstring) but
  * all arithmetic in arb ball arithmetic at `prec` bits (default 256 ~ 77 digits; the
    ball radii bound the floating-point rounding error, NOT the quadrature error),
  * the trapezoidal step is a power of two (default h = 2^-5) so the grid is exact,
  * Newton uses an analytic Jacobian (in arb, or the same formulas in float64 via numpy,
    `jac="np"`), damped by Deuflhard's natural monotonicity test.

Unknown vector (as in awgn_caid.py):
    x_1..x_{m-1} (minus x_1 in mode "x1"), w_1..w_{m-1}, [w0 (odd K, not in mode "w0")], C,
    [A (modes "w0", "x1", "birth", "split")].
Equations:
    i(x_i) - C (i=1..m),  [i(0) - C (odd K)],  i'(x_i) (i=1..m-1),
    [i(0) - C  (mode "birth", even K)]   or   [i''(0) (mode "split", odd K)].
Modes "birth"/"split" therefore solve directly for the transition amplitude A*.
"""
from __future__ import annotations

import math

import numpy as np
from flint import arb, arb_mat, ctx

ctx.prec = 256


def set_prec(bits):
    ctx.prec = bits


class HState:
    def __init__(self, K, A, xin, win, w0=0, C=0):
        self.K = K
        self.A = arb(A)
        self.xin = [arb(v) for v in xin]
        self.win = [arb(v) for v in win]
        self.w0 = arb(w0)
        self.C = arb(C)

    @property
    def m(self):
        return self.K // 2

    @property
    def odd(self):
        return self.K % 2 == 1

    def wA(self):
        s = sum(self.win, arb(0))
        return ((1 - self.w0) / 2 - s) if self.odd else (arb(1) / 2 - s)

    def copy(self):
        return HState(self.K, self.A, self.xin, self.win, self.w0, self.C)

    def to_float(self):
        return dict(K=self.K, A=float(self.A.mid()), xin=[float(v.mid()) for v in self.xin],
                    win=[float(v.mid()) for v in self.win], w0=float(self.w0.mid()),
                    C=float(self.C.mid()), wA=float(self.wA().mid()))


class HP:
    def __init__(self, h_log2=-5, L=16):
        self.h = arb(2) ** h_log2
        self.hf = 2.0 ** h_log2
        self.L = L
        self.c = 1 / arb.pi().sqrt() / arb(2).sqrt()       # 1/sqrt(2 pi)
        self.k0 = -(arb(2) * arb.pi()).log() / 2 - arb(1) / 2   # -1/2 log(2 pi e)

    # ---------------------------------------------------------------- basic objects
    def prepare(self, st: HState):
        A = st.A
        n = int(math.ceil((float(A.mid()) + self.L) / self.hf))
        self.n = n
        self.y = [self.h * k for k in range(-n, n + 1)]
        xp = st.xin + [A]
        wp = st.win + [st.wA()]
        self.xp, self.wp = xp, wp
        # E[j][k] = exp(-(y_k - x_j)^2/2), F[j][k] = exp(-(y_k + x_j)^2/2) for positive atoms
        cut = self.L + 1.0
        self.E, self.F = [], []
        for x in xp:
            xf = float(x.mid())
            self.E.append([(-(yk - x) ** 2 / 2).exp() if abs(float(yk.mid()) - xf) < cut + 8 else arb(0)
                           for yk in self.y])
            self.F.append([(-(yk + x) ** 2 / 2).exp() if abs(float(yk.mid()) + xf) < cut + 8 else arb(0)
                           for yk in self.y])
        if st.odd:
            self.E0 = [(-(yk * yk) / 2).exp() for yk in self.y]
        p = []
        for k in range(len(self.y)):
            s = arb(0)
            for j in range(len(xp)):
                s += wp[j] * (self.E[j][k] + self.F[j][k])
            if st.odd:
                s += st.w0 * self.E0[k]
            p.append(self.c * s)
        self.p = p
        self.lp = [v.log() for v in p]

    def window(self, x):
        xf = float(x.mid()) if isinstance(x, arb) else float(x)
        lo = max(0, int(math.floor((xf - self.L) / self.hf)) + self.n)
        hi = min(2 * self.n, int(math.ceil((xf + self.L) / self.hf)) + self.n)
        return range(lo, hi + 1)

    def weights(self, x, deriv):
        x = arb(x)
        out = []
        for k in self.window(x):
            u = self.y[k] - x
            ph = self.c * (-(u * u) / 2).exp()
            if deriv == 0:
                w = ph
            elif deriv == 1:
                w = u * ph
            elif deriv == 2:
                w = (u * u - 1) * ph
            elif deriv == 3:
                w = (u * u * u - 3 * u) * ph
            else:
                w = (u ** 4 - 6 * u * u + 3) * ph
            out.append((k, w))
        return out

    def idens(self, x, deriv=0, vec=None):
        vec = self.lp if vec is None else vec
        s = arb(0)
        for k, w in self.weights(x, deriv):
            s += w * vec[k]
        v = -self.h * s
        if deriv == 0 and vec is self.lp:
            v += self.k0
        return v

    # ---------------------------------------------------------------- system
    def layout(self, st: HState, mode: str):
        """List of unknown names."""
        names = []
        for j in range(st.m - 1):
            if not (mode == "x1" and j == 0):
                names.append(("x", j))
        for j in range(st.m - 1):
            names.append(("w", j))
        if st.odd and mode != "w0":
            names.append(("w0", 0))
        names.append(("C", 0))
        if mode != "A":
            names.append(("A", 0))
        return names

    def get(self, st, nm):
        t, j = nm
        return {"x": lambda: st.xin[j], "w": lambda: st.win[j], "w0": lambda: st.w0,
                "C": lambda: st.C, "A": lambda: st.A}[t]()

    def set(self, st, nm, v):
        t, j = nm
        if t == "x":
            st.xin[j] = v
        elif t == "w":
            st.win[j] = v
        elif t == "w0":
            st.w0 = v
        elif t == "C":
            st.C = v
        else:
            st.A = v

    def residual(self, st: HState, mode: str, prepared=False):
        if not prepared:
            self.prepare(st)
        r = [self.idens(x) - st.C for x in self.xp]
        if st.odd:
            r.append(self.idens(arb(0)) - st.C)
        r += [self.idens(x, 1) for x in st.xin]
        if mode == "birth":
            r.append(self.idens(arb(0)) - st.C)
        elif mode == "split":
            r.append(self.idens(arb(0), 2))
        return r

    def dp_vector(self, st, nm):
        """(dp/dtheta)/p on the grid, for theta a mixture parameter (or None)."""
        t, j = nm
        c = self.c
        N = len(self.y)
        if t == "x":
            x, w = st.xin[j], st.win[j]
            return [c * w * ((self.y[k] - x) * self.E[j][k] - (self.y[k] + x) * self.F[j][k]) / self.p[k]
                    for k in range(N)]
        mA = len(self.xp) - 1
        if t == "w":
            return [c * (self.E[j][k] + self.F[j][k] - self.E[mA][k] - self.F[mA][k]) / self.p[k]
                    for k in range(N)]
        if t == "w0":
            return [c * (self.E0[k] - (self.E[mA][k] + self.F[mA][k]) / 2) / self.p[k] for k in range(N)]
        if t == "A":
            wA, A = st.wA(), st.A
            return [c * wA * ((self.y[k] - A) * self.E[mA][k] - (self.y[k] + A) * self.F[mA][k]) / self.p[k]
                    for k in range(N)]
        return None

    def jacobian(self, st: HState, mode: str):
        names = self.layout(st, mode)
        # equation descriptors: (point, deriv, explicit-dependence-name)
        eqs = []
        for i, x in enumerate(self.xp):
            own = ("x", i) if i < len(self.xp) - 1 else ("A", 0)
            eqs.append((x, 0, own, True))
        if st.odd:
            eqs.append((arb(0), 0, None, True))
        for i, x in enumerate(st.xin):
            eqs.append((x, 1, ("x", i), False))
        if mode == "birth":
            eqs.append((arb(0), 0, None, True))
        elif mode == "split":
            eqs.append((arb(0), 2, None, False))
        dps = {nm: self.dp_vector(st, nm) for nm in names}
        J = arb_mat(len(eqs), len(names))
        for a, (x, d, own, hasC) in enumerate(eqs):
            wts = self.weights(x, d)
            for b, nm in enumerate(names):
                v = arb(0)
                g = dps[nm]
                if g is not None:
                    s = arb(0)
                    for k, w in wts:
                        s += w * g[k]
                    v = -self.h * s
                if nm == own:
                    v += self.idens(x, d + 1)
                if nm == ("C", 0) and hasC:
                    v -= 1
                J[a, b] = v
        return J, names

    def jacobian_np(self, st: HState, mode: str):
        """Same analytic Jacobian as `jacobian`, evaluated in float64 with numpy (used as an
        approximate Newton matrix; the residual is always evaluated in arb, so the iteration still
        converges to the arb-precision solution, linearly with a tiny contraction factor)."""
        names = self.layout(st, mode)
        f = lambda v: float(v.mid())
        A = f(st.A)
        xp = np.array([f(v) for v in st.xin] + [A])
        wp = np.array([f(v) for v in st.win] + [f(st.wA())])
        w0 = f(st.w0)
        n = int(math.ceil((A + self.L) / self.hf))
        y = self.hf * np.arange(-n, n + 1)
        c = 1 / math.sqrt(2 * math.pi)
        E = np.exp(-0.5 * (y[None, :] - xp[:, None]) ** 2)
        F = np.exp(-0.5 * (y[None, :] + xp[:, None]) ** 2)
        E0 = np.exp(-0.5 * y * y)
        p = c * ((wp[:, None] * (E + F)).sum(0) + (w0 * E0 if st.odd else 0))
        lp = np.log(p)
        mA = len(xp) - 1

        def g(nm):
            t, j = nm
            if t == "x":
                return c * wp[j] * ((y - xp[j]) * E[j] - (y + xp[j]) * F[j]) / p
            if t == "w":
                return c * (E[j] + F[j] - E[mA] - F[mA]) / p
            if t == "w0":
                return c * (E0 - (E[mA] + F[mA]) / 2) / p
            if t == "A":
                return c * wp[mA] * ((y - A) * E[mA] - (y + A) * F[mA]) / p
            return None

        def wts(x, d):
            u = y - x
            ph = c * np.exp(-0.5 * u * u)
            return [ph, u * ph, (u * u - 1) * ph, (u ** 3 - 3 * u) * ph][d]

        eqs = []
        for i, x in enumerate(xp):
            eqs.append((x, 0, ("x", i) if i < mA else ("A", 0), True))
        if st.odd:
            eqs.append((0.0, 0, None, True))
        for i, x in enumerate(xp[:-1]):
            eqs.append((x, 1, ("x", i), False))
        if mode == "birth":
            eqs.append((0.0, 0, None, True))
        elif mode == "split":
            eqs.append((0.0, 2, None, False))
        G = {nm: g(nm) for nm in names}
        J = np.zeros((len(eqs), len(names)))
        for a_, (x, d, own, hasC) in enumerate(eqs):
            W = wts(x, d)
            for b, nm in enumerate(names):
                v = 0.0
                if G[nm] is not None:
                    v = -self.hf * np.dot(W, G[nm])
                if nm == own:
                    v += -self.hf * np.dot(wts(x, d + 1), lp)
                if nm == ("C", 0) and hasC:
                    v -= 1.0
                J[a_, b] = v
        return J, names

    def valid(self, st):
        xs = [arb(0)] + st.xin + [st.A]
        for a, b in zip(xs[:-1], xs[1:]):
            if not (b.mid() > a.mid()):
                return False
        ws = st.win + [st.wA()] + ([st.w0] if st.odd else [])
        return all(w.mid() > 0 for w in ws)

    def solve(self, st0: HState, mode="A", tol_bits=None, maxit=30, verbose=False, jac="np"):
        tol = arb(2) ** (-(tol_bits or (ctx.prec - 40)))
        st = st0.copy()
        r = self.residual(st, mode)
        nr = max(abs(v.mid()) for v in r)
        hist = [float(nr)]
        for it in range(maxit):
            if nr < tol:
                break
            if jac == "np":
                # float64 Jacobian; Newton correction computed in float64 relative to the arb
                # residual (chord-like: linear convergence with contraction ~ cond(J) * 1e-16)
                Jn, names = self.jacobian_np(st, mode)
                rn_ = np.array([float(v.mid()) for v in r])
                dun = np.linalg.solve(Jn, -rn_)
                du = arb_mat([[arb(float(v))] for v in dun])
            else:
                J, names = self.jacobian(st, mode)
                Jm = arb_mat([[J[i, j].mid() for j in range(J.ncols())] for i in range(J.nrows())])
                Jn = np.array([[float(J[i, j].mid()) for j in range(J.ncols())] for i in range(J.nrows())])
                rv = arb_mat([[-v.mid()] for v in r])
                du = Jm.solve(rv)
            # Damping by the affine-invariant natural monotonicity test (Deuflhard): accept the
            # step t*du if the simplified Newton correction J^{-1} r(new) is smaller than
            # (1 - t/2)|du|.  (A residual-norm test is not scale invariant and rejects good steps
            # when one equation, e.g. the event equation, has a tiny sensitivity.)
            nd = float(np.max(np.abs([float(du[b, 0].mid()) for b in range(len(names))])))
            t = arb(1)
            while True:
                stn = st.copy()
                for b, nm in enumerate(names):
                    self.set(stn, nm, (self.get(st, nm) + t * du[b, 0]).mid())
                if self.valid(stn):
                    rn = self.residual(stn, mode)
                    nrn = max(abs(v.mid()) for v in rn)
                    dbar = np.linalg.solve(Jn, -np.array([float(v.mid()) for v in rn]))
                    if float(np.max(np.abs(dbar))) <= (1 - float(t) / 2) * nd or nrn < tol or t < 1e-3:
                        break
                t = t / 2
                if t < 1e-8:
                    raise RuntimeError("line search failed")
            st, r, nr = stn, rn, nrn
            hist.append(float(nr))
            if verbose:
                print(it, float(nr), float(t))
        if not nr < tol * 2 ** 20 or not self.valid(st):
            raise RuntimeError(f"no convergence: |r|={float(nr):.3e} hist={hist}")
        st.res = nr
        st.hist = hist
        return st

    # ---------------------------------------------------------------- diagnostics
    def events(self, st):
        """Event functions for a solved state (prepare must correspond to st)."""
        self.prepare(st)
        ev = {}
        if st.odd:
            ev["split"] = self.idens(arb(0), 2)
            ev["death"] = st.w0
        else:
            ev["birth"] = self.idens(arb(0)) - st.C
            ev["merge"] = st.xin[0] if st.m > 1 else st.A
        ev["minmass"] = min([w.mid() for w in st.win + [st.wA()]])
        return ev

    def kkt_scan(self, st, dx=0.02, prepared=False):
        """max over a grid of [0,A] (excluding +-1e-6 neighbourhoods of atoms after refinement)
        of i(x) - C, with local maxima refined by Newton on i'."""
        if not prepared:
            self.prepare(st)
        A = float(st.A.mid())
        n = max(4, int(math.ceil(A / dx)))
        xs = [arb(A) * k / n for k in range(n + 1)]
        g = [self.idens(x) - st.C for x in xs]
        gm = [float(v.mid()) for v in g]
        atoms = ([0.0] if st.odd else []) + [float(v.mid()) for v in self.xp]
        cands = [0] + [k for k in range(1, n) if gm[k] >= gm[k - 1] and gm[k] >= gm[k + 1]]
        best = (-math.inf, None)
        for k in cands:
            x = xs[k]
            if k != 0:
                for _ in range(60):
                    d1 = self.idens(x, 1); d2 = self.idens(x, 2)
                    if not d2.mid() < 0:
                        break
                    step = -(d1 / d2).mid()
                    x = (x + step).mid()
                    if abs(float(step)) < 1e-40:
                        break
            xf = float(x.mid())
            if min(abs(xf - a) for a in atoms) < 1e-6:
                continue
            v = self.idens(x) - st.C
            if float(v.mid()) > best[0]:
                best = (float(v.mid()), xf)
        return best
