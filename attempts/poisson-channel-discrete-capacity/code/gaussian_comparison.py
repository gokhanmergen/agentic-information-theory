"""Amplitude-constrained AWGN optimizers at the same width as the Poisson ones.

Unit-variance Gaussian noise, input location r in [0, S].  To reuse the solver
of kkt_newton_continuation.py unchanged, the input is parametrised by
x = r^2/4 (lam0 = 0, A = S^2/4), so the solver's r = 2 sqrt(x) is exactly the
Gaussian location.  The output is discretised on a grid of step dy = 0.02 over
[-12, S + 12]; each row is normalised (a fine-quantised AWGN channel).
Continuation in S with the same insertion / global-check logic.

Usage: python3 gaussian_comparison.py SMAX OUTFILE
"""
import json
import sys

import numpy as np

import kkt_newton_continuation as k

LN2 = np.log(2.0)


class GaussChan:
    def __init__(self, A, lam0=0.0, dy=0.02):
        self.A, self.lam0 = A, 0.0
        S = 2 * np.sqrt(A)
        self.ys = np.arange(-12.0, S + 12.0 + dy / 2, dy)
        self.dy = dy

    def logW(self, xs):
        r = 2 * np.sqrt(np.maximum(np.asarray(xs, float), 0.0))[:, None]
        lw = -0.5 * (self.ys[None, :] - r) ** 2
        return lw - np.log(np.exp(lw).sum(1, keepdims=True))

    def score_curv(self, xs):
        r = 2 * np.sqrt(np.asarray(xs, float))[:, None]
        d = self.ys[None, :] - r
        s = d * 2 / r
        return s, s * s - 4 / r ** 2 - 4 * d / r ** 3

    idiv = k.Chan.idiv


def run(Smax, out, h=0.03):
    k.Chan = GaussChan                      # solver internals construct channels via k.Chan
    S = 2.0; A = S * S / 4
    ch = GaussChan(A)
    res = k.solve_at(ch, np.array([0.0, A]), np.array([0.5, 0.5]))
    f = open(out, "w")
    while True:
        x, w = res["x"], res["w"]
        Nk, sep = k.kkt_count(ch, res)
        rec = dict(S=S, N=len(x), N_kkt=Nk, C_bits=res["C"] / LN2,
                   gap_bits=(res["upper"] - res["C"]) / LN2, r=(2 * np.sqrt(x)).tolist(), w=w.tolist())
        f.write(json.dumps(rec) + "\n"); f.flush()
        print(f"S={S:8.3f} N={len(x):3d} Nkkt={Nk:3d} C={rec['C_bits']:.10f} gap={rec['gap_bits']:.1e}", flush=True)
        if S >= Smax:
            break
        for fac in (1, 2, 4, 0.5, 8, 0.25):
            Sn = min(S * (1 + h * fac), Smax); An = Sn * Sn / 4
            rr = 2 * np.sqrt(x)
            rn = rr + (Sn - S) * (rr / S) ** 4
            xn = rn ** 2 / 4; xn[0] = 0.0; xn[-1] = An
            chn = GaussChan(An)
            res2 = k.solve_at(chn, xn, w.copy())
            if res2 is not None:
                break
        if res2 is None:
            print("FAILED at", Sn); break
        S, ch, res = Sn, chn, res2
    f.close()


if __name__ == "__main__":
    run(float(sys.argv[1]), sys.argv[2])
