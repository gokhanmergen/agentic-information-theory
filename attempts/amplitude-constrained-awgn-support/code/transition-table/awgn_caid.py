"""Capacity-achieving input (CAID) of the amplitude-constrained real AWGN channel
Y = X + Z, Z ~ N(0,1), |X| <= A, computed by solving the KKT stationarity system
for a symmetric K-point input, plus a global KKT check on [-A, A].

All information quantities are in nats.

Quadrature.  For a symmetric input with atoms s_j and masses q_j the output density is
p(y) = sum_j q_j phi(y - s_j), and the information density (KKT function + C) is

    i(x) = D(N(x,1) || p) = -1/2 log(2 pi e) - int phi(y - x) log p(y) dy.

The integrand is a Gaussian times an analytic function of y, so the trapezoidal rule on a
uniform grid y_l = l*h, |y_l| <= A + L, converges geometrically in 1/h (error ~ exp(-2 pi d/h),
d = half-width of the strip of analyticity of log p) and the truncation error is
~ exp(-L^2/2) * poly(A).  Defaults h = 0.04, L = 13 (truncation < 1e-30).  Derivatives in x
are obtained by differentiating phi under the integral:

    i'(x)   = -int (y-x) phi(y-x) log p(y) dy
    i''(x)  = -int ((y-x)^2 - 1) phi(y-x) log p(y) dy
    i''''(x)= -int ((y-x)^4 - 6 (y-x)^2 + 3) phi(y-x) log p(y) dy

Parametrisation of a symmetric K-point input, m = floor(K/2) positive atoms
0 < x_1 < ... < x_m = A (Smith: +-A always in the support), masses w_1..w_m on each of +-x_i,
and for odd K an atom at 0 with mass w0.  Normalisation eliminates w_m.

KKT stationarity system (unknowns: x_1..x_{m-1}, w_1..w_{m-1}, [w0], C):
    i(x_i) - C = 0      (i = 1..m)
    i(0)   - C = 0      (odd K)
    i'(x_i)    = 0      (i = 1..m-1)
Square system.  "Branch-switching" modes free A and instead fix w0 (odd K, birth at 0)
or x_1 (even K, splitting of the 0-atom).
"""
from __future__ import annotations

import math
from dataclasses import dataclass, field

import numpy as np

LOG2PIE_HALF = 0.5 * math.log(2 * math.pi * math.e)
LOGSQRT2PI = 0.5 * math.log(2 * math.pi)


@dataclass
class Quad:
    h: float = 0.04
    L: float = 13.0


@dataclass
class State:
    """Symmetric input: K atoms."""
    K: int
    A: float
    xin: np.ndarray            # interior positive atoms x_1..x_{m-1} (sorted)
    win: np.ndarray            # masses of x_1..x_{m-1} (each of +-x_i)
    w0: float = 0.0            # mass at 0 (odd K)
    C: float = 0.0

    @property
    def m(self) -> int:
        return self.K // 2

    @property
    def odd(self) -> bool:
        return self.K % 2 == 1

    def wA(self) -> float:
        return (1.0 - self.w0) / 2.0 - float(np.sum(self.win)) if self.odd else 0.5 - float(np.sum(self.win))

    def pos_atoms(self):
        return np.concatenate([self.xin, [self.A]])

    def pos_masses(self):
        return np.concatenate([self.win, [self.wA()]])

    def atoms_masses(self):
        xp, wp = self.pos_atoms(), self.pos_masses()
        if self.odd:
            s = np.concatenate([-xp[::-1], [0.0], xp])
            q = np.concatenate([wp[::-1], [self.w0], wp])
        else:
            s = np.concatenate([-xp[::-1], xp])
            q = np.concatenate([wp[::-1], wp])
        return s, q

    def copy(self) -> "State":
        return State(self.K, self.A, self.xin.copy(), self.win.copy(), self.w0, self.C)


class Channel:
    def __init__(self, quad: Quad | None = None):
        self.quad = quad or Quad()

    def ygrid(self, A):
        h, L = self.quad.h, self.quad.L
        n = int(math.ceil((A + L) / h))
        return h * np.arange(-n, n + 1)

    def logp(self, y, s, q):
        # log sum_j q_j phi(y - s_j), stable
        z = np.log(q)[None, :] - 0.5 * (y[:, None] - s[None, :]) ** 2
        zmax = z.max(axis=1)
        return zmax + np.log(np.exp(z - zmax[:, None]).sum(axis=1)) - LOGSQRT2PI

    def prepare(self, st: State):
        s, q = st.atoms_masses()
        y = self.ygrid(st.A)
        return y, self.logp(y, s, q)

    def idens(self, x, y, lp, deriv=0):
        """i^(deriv)(x) for an array x, given grid y and log p on it."""
        x = np.atleast_1d(np.asarray(x, dtype=float))
        h = self.quad.h
        u = y[None, :] - x[:, None]
        ph = np.exp(-0.5 * u * u) / math.sqrt(2 * math.pi)
        if deriv == 0:
            return -LOG2PIE_HALF - h * (ph * lp[None, :]).sum(axis=1)
        if deriv == 1:
            return -h * (u * ph * lp[None, :]).sum(axis=1)
        if deriv == 2:
            return -h * ((u * u - 1.0) * ph * lp[None, :]).sum(axis=1)
        if deriv == 3:
            return -h * ((u ** 3 - 3.0 * u) * ph * lp[None, :]).sum(axis=1)
        if deriv == 4:
            return -h * ((u ** 4 - 6.0 * u * u + 3.0) * ph * lp[None, :]).sum(axis=1)
        raise ValueError

    def mutual_info(self, st: State):
        s, q = st.atoms_masses()
        y, lp = self.prepare(st)
        return float(np.dot(q, self.idens(s, y, lp)))

    # ------------------------------------------------------------------ KKT system
    def pack(self, st: State, mode: str):
        parts = []
        xin = st.xin[1:] if mode == "x1" else st.xin
        parts.append(xin)
        parts.append(st.win)
        if st.odd and mode != "w0":
            parts.append([st.w0])
        parts.append([st.C])
        if mode != "A":
            parts.append([st.A])
        return np.concatenate([np.asarray(p, float) for p in parts])

    def unpack(self, u, tmpl: State, mode: str) -> State:
        st = tmpl.copy()
        k = 0
        nfree_x = st.m - 1 - (1 if mode == "x1" else 0)
        xs = u[k:k + nfree_x]; k += nfree_x
        st.xin = np.concatenate([[tmpl.xin[0]], xs]) if mode == "x1" else xs.copy()
        st.win = u[k:k + st.m - 1].copy(); k += st.m - 1
        if st.odd and mode != "w0":
            st.w0 = float(u[k]); k += 1
        st.C = float(u[k]); k += 1
        if mode != "A":
            st.A = float(u[k]); k += 1
        assert k == len(u)
        return st

    def residual_state(self, st: State):
        y, lp = self.prepare(st)
        xp = st.pos_atoms()
        r = [self.idens(xp, y, lp) - st.C]
        if st.odd:
            r.append(self.idens([0.0], y, lp) - st.C)
        if st.m > 1:
            r.append(self.idens(st.xin, y, lp, 1))
        return np.concatenate(r)

    def valid(self, st: State) -> bool:
        xp = st.pos_atoms()
        if np.any(np.diff(np.concatenate([[0.0], xp])) <= 0):
            return False
        wp = st.pos_masses()
        if np.any(wp <= 0) or (st.odd and st.w0 <= 0):
            return False
        return True

    def solve(self, st0: State, mode: str = "A", tol: float = 1e-14, maxit: int = 40,
              fd: float = 1e-7, verbose: bool = False) -> State:
        """Damped Newton with central-difference Jacobian."""
        u = self.pack(st0, mode)
        tmpl = st0

        def F(v):
            return self.residual_state(self.unpack(v, tmpl, mode))

        r = F(u)
        nr = np.max(np.abs(r))
        for it in range(maxit):
            if nr < tol:
                break
            n = len(u)
            J = np.empty((n, n))
            for j in range(n):
                e = np.zeros(n); e[j] = fd
                J[:, j] = (F(u + e) - F(u - e)) / (2 * fd)
            du = np.linalg.solve(J, -r)
            t = 1.0
            while True:
                un = u + t * du
                stn = self.unpack(un, tmpl, mode)
                if self.valid(stn):
                    rn = F(un)
                    nrn = np.max(np.abs(rn))
                    if nrn < nr or t < 1e-3:
                        break
                t *= 0.5
                if t < 1e-6:
                    raise RuntimeError("line search failed")
            u, r, nr = un, rn, nrn
            if verbose:
                print(it, nr, t)
        st = self.unpack(u, tmpl, mode)
        if nr > 1e3 * tol or not self.valid(st):
            raise RuntimeError(f"Newton did not converge: |r|={nr:.3e}, valid={self.valid(st)}")
        st._res = nr
        return st

    # ------------------------------------------------------------------ global KKT check
    def kkt_scan(self, st: State, dx: float = 0.01):
        """Return (max over [0,A] of i(x)-C away from atoms, location, list of local maxima).

        Coarse grid with spacing dx, then every interior local maximum of i on the grid is
        refined by Newton on i'(x) = 0.  Atoms are excluded (there i - C = 0 by construction).
        """
        y, lp = self.prepare(st)
        A = st.A
        n = max(int(math.ceil(A / dx)), 4)
        xs = np.linspace(0.0, A, n + 1)
        g = self.idens(xs, y, lp) - st.C
        atoms = np.concatenate([[0.0] if st.odd else [], st.pos_atoms()])
        cands = []
        for k in range(1, n):
            if g[k] >= g[k - 1] and g[k] >= g[k + 1]:
                cands.append(xs[k])
        # endpoints: x=0 is a stationary point by symmetry; x=A is an atom
        cands.append(0.0)
        out = []
        for x in cands:
            xr = x
            if xr != 0.0:
                for _ in range(30):
                    d1 = self.idens([xr], y, lp, 1)[0]
                    d2 = self.idens([xr], y, lp, 2)[0]
                    if d2 >= 0:
                        break
                    step = -d1 / d2
                    xr = min(max(xr + step, 0.0), A)
                    if abs(step) < 1e-15:
                        break
            val = self.idens([xr], y, lp)[0] - st.C
            dist = np.min(np.abs(atoms - xr))
            out.append((xr, val, dist))
        nonatom = [(x, v) for (x, v, d) in out if d > 1e-6]
        if nonatom:
            xm, vm = max(nonatom, key=lambda t: t[1])
        else:
            xm, vm = float("nan"), -float("inf")
        return vm, xm, out


def binary_state(A: float, ch: Channel) -> State:
    st = State(2, A, np.zeros(0), np.zeros(0), 0.0, 0.0)
    st.C = ch.mutual_info(st)
    return ch.solve(st)
