"""Crossovers between adjacent SS layers and the two-layer mixture gain there.

For each k and each pair of layers (s, s+1) whose vertex constants cross at some E* in
[1.01, 30], find E* (bisection on C_s - C_{s+1}), then maximise over lam in [0, 1] the vertex
constant of lam*SS_s + (1-lam)*SS_{s+1}.  W is either constant (pure sqrt(diag) convexity
effect, `W const`) or an interpolated W_{k-1} table.

usage: python3 crossovers.py k [Wtable.json]
"""
import sys
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from channels import layer_weights, vertex_cov, exch_params
import compare


def const(k, E, lam, W):
    dg, rho = exch_params(vertex_cov(k, E, layer_weights(k, E, lam)))
    return np.sqrt(dg) * W(rho), rho


def run(k, W, label):
    Es = np.geomspace(1.01, 30, 300)
    for s in range(1, k - 1):
        f = lambda E: const(k, E, {s: 1.0}, W)[0] - const(k, E, {s + 1: 1.0}, W)[0]
        vals = [f(E) for E in Es]
        for i in range(len(Es) - 1):
            if vals[i] * vals[i + 1] < 0:
                Es_ = brentq(f, Es[i], Es[i + 1], xtol=1e-12)
                Cs, rs = const(k, Es_, {s: 1.0}, W)
                Cs1, rs1 = const(k, Es_, {s + 1: 1.0}, W)
                others = [const(k, Es_, {t: 1.0}, W)[0] for t in range(1, k) if t not in (s, s + 1)]
                g = lambda l: const(k, Es_, {s: l, s + 1: 1 - l}, W)[0]
                r = minimize_scalar(g, bounds=(0, 1), method='bounded', options=dict(xatol=1e-10))
                Cm, rm = const(k, Es_, {s: r.x, s + 1: 1 - r.x}, W)
                ok = (not others) or min(others) > Cs
                print('%s k=%d layers %d/%d: E*=%.6f eps*=%.6f  C=%.6f (rho %.4f / %.4f)  best lam_%d=%.4f '
                      'C_mix=%.6f (rho %.4f)  gain=%.4f%%  [pair is the best pure pair: %s]' % (
                          label, k, s, s + 1, Es_, np.log(Es_), Cs, rs, rs1, s, r.x, Cm, rm,
                          100 * (1 - Cm / Cs), ok))


if __name__ == '__main__':
    k = int(sys.argv[1])
    run(k, lambda r: 1.0, 'W const ')
    if len(sys.argv) > 2:
        W, rng = compare.load_W(sys.argv[2])
        Wc = lambda r: float(W(min(max(r, rng[0]), rng[1])))
        run(k, Wc, 'W table ')
