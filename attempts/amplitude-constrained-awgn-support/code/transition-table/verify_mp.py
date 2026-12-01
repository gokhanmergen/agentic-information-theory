"""High-precision (mpmath) re-computation of transition amplitudes.

For a transition recorded by sweep.py we solve the *augmented* system
    KKT stationarity of the K-point input (as in awgn_caid.py)   and
    birth:  i(0) - C = 0          (even K -> K+1)
    split:  i''(0)   = 0          (odd  K -> K+1)
with A as an extra unknown, in mpmath arithmetic (default 40 digits).  The integrals are
evaluated with the trapezoidal rule on y in [-A-L, A+L] with step h, at two step sizes
(h and 3h/4); the difference between the two is reported as the quadrature-error estimate.
Newton iterations use a fixed double-precision Jacobian (from awgn_caid.py), i.e. a chord
method whose contraction factor is ~1e-8 per step; we iterate to |residual| < 10^-(dps-8).

Usage:
    python verify_mp.py data/transitions_<tag>.json [--idx 0 1 2] [--dps 40] [--h 0.02]
Requires mpmath (pip install mpmath) in addition to numpy/scipy.
"""
from __future__ import annotations

import argparse
import json

import mpmath as mp
import numpy as np

from awgn_caid import Channel, Quad, State


class MPChannel:
    def __init__(self, h, L=14):
        self.h = mp.mpf(h)
        self.L = L

    def setup(self, A, s, q):
        h = self.h
        n = int(mp.ceil((A + self.L) / h))
        self.y = [h * k for k in range(-n, n + 1)]
        c = 1 / mp.sqrt(2 * mp.pi)
        lp = []
        for yy in self.y:
            lp.append(mp.log(c * mp.fsum(qj * mp.exp(-(yy - sj) ** 2 / 2) for sj, qj in zip(s, q))))
        self.lp = lp

    def idens(self, x, deriv=0):
        c = 1 / mp.sqrt(2 * mp.pi)
        tot = []
        for yy, l in zip(self.y, self.lp):
            u = yy - x
            if abs(u) > self.L + 1:
                continue
            ph = c * mp.exp(-u * u / 2)
            if deriv == 0:
                w = ph
            elif deriv == 1:
                w = u * ph
            elif deriv == 2:
                w = (u * u - 1) * ph
            else:
                raise ValueError
            tot.append(w * l)
        val = -self.h * mp.fsum(tot)
        if deriv == 0:
            val -= mp.log(2 * mp.pi * mp.e) / 2
        return val


def atoms_from(u, K):
    """u = (x_1..x_{m-1}, w_1..w_{m-1}, [w0], C, A) -> (A, C, s, q, xin, w0)."""
    m = K // 2
    odd = K % 2 == 1
    k = 0
    xin = u[k:k + m - 1]; k += m - 1
    win = u[k:k + m - 1]; k += m - 1
    w0 = mp.mpf(0)
    if odd:
        w0 = u[k]; k += 1
    C = u[k]; k += 1
    A = u[k]
    wA = (1 - w0) / 2 - mp.fsum(win)
    xp = list(xin) + [A]
    wp = list(win) + [wA]
    s = [-v for v in xp[::-1]] + ([mp.mpf(0)] if odd else []) + xp
    q = wp[::-1] + ([w0] if odd else []) + wp
    return A, C, s, q, xin, w0


def residual_mp(ch: MPChannel, u, K, kind):
    A, C, s, q, xin, w0 = atoms_from(u, K)
    ch.setup(A, s, q)
    xp = list(xin) + [A]
    r = [ch.idens(x) - C for x in xp]
    if K % 2 == 1:
        r.append(ch.idens(mp.mpf(0)) - C)
    r += [ch.idens(x, 1) for x in xin]
    r.append(ch.idens(mp.mpf(0)) - C if kind == "birth" else ch.idens(mp.mpf(0), 2))
    return r


def jac_double(st: State, kind, h=0.04):
    ch = Channel(Quad(h=h))

    def F(v):
        s2 = ch.unpack(v[:-1], st, "A")
        s2.A = v[-1]
        r = ch.residual_state(s2)
        y, lp = ch.prepare(s2)
        e = ch.idens([0.0], y, lp)[0] - s2.C if kind == "birth" else ch.idens([0.0], y, lp, 2)[0]
        return np.concatenate([r, [e]])

    u0 = np.concatenate([ch.pack(st, "A"), [st.A]])
    n = len(u0)
    J = np.empty((n, n))
    for j in range(n):
        e = np.zeros(n); e[j] = 1e-6
        J[:, j] = (F(u0 + e) - F(u0 - e)) / 2e-6
    return u0, np.linalg.inv(J)


def refine(tr, dps, h, maxit=40):
    mp.mp.dps = dps
    hp_format = "state_at_transition" in tr      # output of hp_sweep.py (strings, 30 digits)
    stj = tr["state_at_transition"] if hp_format else tr["state"]
    K = stj["K"]
    xin = np.array([float(v) for v in stj["pos_atoms"][:-1]])
    win = np.array([float(v) for v in stj["pos_masses"][:-1]])
    st = State(K, float(stj["A"]), xin, win, float(stj["w0"] or 0.0), float(stj["C_nats"]))
    u0, Jinv = jac_double(st, tr["type"])
    u = [mp.mpf(float(v)) for v in u0]
    if hp_format:  # start from the 30-digit high-precision solution
        m = K // 2
        u = ([mp.mpf(v) for v in stj["pos_atoms"][:m - 1]] + [mp.mpf(v) for v in stj["pos_masses"][:m - 1]]
             + ([mp.mpf(stj["w0"])] if K % 2 else []) + [mp.mpf(stj["C_nats"]), mp.mpf(stj["A"])])
    ch = MPChannel(h)
    hist = []
    for it in range(maxit):
        r = residual_mp(ch, u, K, tr["type"])
        nr = max(abs(v) for v in r)
        hist.append(float(nr))
        if nr < mp.mpf(10) ** (-(dps - 8)):
            break
        rd = np.array([float(v) for v in r])
        du = -Jinv @ rd
        # chord step in mp: du computed in double from the mp residual (relative accuracy 1e-8)
        u = [ui + mp.mpf(float(d)) for ui, d in zip(u, du)]
    return u, hist


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("json")
    ap.add_argument("--idx", type=int, nargs="*")
    ap.add_argument("--dps", type=int, default=40)
    ap.add_argument("--h", type=float, default=0.02)
    a = ap.parse_args()
    trs = [t for t in json.load(open(a.json)) if t["type"] in ("birth", "split")]
    idx = a.idx if a.idx else range(len(trs))
    for i in idx:
        tr = trs[i]
        u1, h1 = refine(tr, a.dps, a.h)
        u2, h2 = refine(tr, a.dps, 0.75 * a.h)
        A1, A2 = u1[-1], u2[-1]
        print(f"{tr['type']:5s} K {tr['K_from']}->{tr['K_to']}  A*(h={a.h}) = {mp.nstr(A1, 25)}  "
              f"A*(h={0.75*a.h:g}) = {mp.nstr(A2, 25)}  |diff| = {mp.nstr(abs(A1-A2), 3)}  "
              f"input = {mp.nstr(mp.mpf(str(tr.get('A_star', tr.get('A')))), 25)}  "
              f"|mp-input| = {mp.nstr(abs(A2 - mp.mpf(str(tr.get('A_star', tr.get('A'))))), 3)}  "
              f"res_hist = {[f'{v:.0e}' for v in h2]}", flush=True)


if __name__ == "__main__":
    main()
