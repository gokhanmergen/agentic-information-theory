#!/usr/bin/env python3
"""Repetition (diagonal) test on the trials of binary_search.py (Claims 3 and 5 of the attempt file).

For binary-input T, a two-letter law supported on {X1 = X2} is a law on the binary-input channel
T_rep : x -> ((Y1,Y2),(Z1,Z2)); by AGN Thm 3 its dual value is at most
    R(c) = max_q max{ phi_Y(q), phi_Z(q) },
    phi_Y(q) = -kY H(Y^2) - kZ H(Z^2) + bU I(X;Y^2) + 2 a q,  phi_Z likewise with bV I(X;Z^2).
Claim 2 proves R(c) <= 2 B_T(c) at private sum-rate dual points.  This script evaluates
R(c) - 2 B1 on a 200001-point grid (float, no certificate) for trials idx < ntrials of
binary_search.py with the given seed.  Channels and dual points are regenerated from (seed, idx)
with the same random draws as binary_search.run_trial (no JSON needed).

usage: python -I repetition_test.py <ntrials> <seed>
"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gdual as g  # noqa: E402
import binary_search as bs  # noqa: E402


def setup(idx, seed):
    """Replicates the first random draws of binary_search.run_trial."""
    rng = np.random.default_rng([seed, idx])
    fam = bs.FAMILIES[idx % len(bs.FAMILIES)]
    mode = 'sum' if idx % 2 == 0 else 'weighted'
    TY, TZ = bs.sample_channel(rng, fam)
    c5, meta = bs.make_c(rng, mode)
    tied = (idx // 2) % 2 == 0
    a1 = None
    for _ in range(6 if tied else 0):
        a1 = bs.tie_a(TY, TZ, c5)
        if a1 is not None:
            break
        c5, meta = bs.make_c(rng, mode)
    if a1 is None:
        a1 = float(rng.normal(0, 1))
    return fam, mode, TY, TZ, c5, a1


def rep_value(TY, TZ, c5, a1, n=200001):
    kY, kZ, bU, bV, bUV = c5
    TY2 = np.array([np.kron(r, r) for r in TY])
    TZ2 = np.array([np.kron(r, r) for r in TZ])
    q = np.linspace(0, 1, n)
    P = np.stack([1 - q, q], -1)
    HY, HZ = g.ent(P @ TY2), g.ent(P @ TZ2)
    base = -kY * HY - kZ * HZ + 2 * a1 * q
    return max((base + bU * (HY - P @ g.ent(TY2))).max(), (base + bV * (HZ - P @ g.ent(TZ2))).max())


def main():
    ntr, seed = int(sys.argv[1]), int(sys.argv[2])
    out = {'sum': [], 'weighted': []}
    for idx in range(ntr):
        fam, mode, TY, TZ, c5, a1 = setup(idx, seed)
        B1, _ = g.B1_binary(TY, TZ, (*c5, np.array([0.0, a1])))
        out[mode].append(rep_value(TY, TZ, c5, a1) - 2 * B1)
    for k, v in out.items():
        v = np.array(v)
        print(f"{k:8s}: {v.size} trials; max (R - 2 B1) = {v.max():+.3e} nats; "
              f"#(> 1e-9) = {(v > 1e-9).sum()}; median {np.median(v):+.3e}")


if __name__ == '__main__':
    main()
