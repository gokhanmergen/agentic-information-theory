"""Vertex vs. lower-dimensional faces, with computed W tables.

usage: python3 faces_check.py k E lam_1,...,lam_{k-1} Wtab_d1.json,Wtab_d2.json,...
       (one table per d = 2..k-1, in increasing d; use '-' for a missing table, which falls
        back to the conservative bound W_d <= d V1 on faces)
The vertex value uses the d = k-1 table (required).  A face with support size r >= 2 is
reported as dominated if its (conservatively bounded) value is below the vertex value.
"""
import sys
import numpy as np
from channels import layer_weights, vertex_cov, exch_params
from faces import face_value_W, V1
from compare import load_W

k = int(sys.argv[1]); E = float(sys.argv[2])
lam = {s + 1: float(x) for s, x in enumerate(sys.argv[3].split(','))}
paths = sys.argv[4].split(',')
tabs = {}
for d, p in zip(range(2, k), paths):
    tabs[d] = (None, (0, 0)) if p == '-' else load_W(p)
mus = layer_weights(k, E, lam)
dg, rho = exch_params(vertex_cov(k, E, mus))
Wv, rv = tabs[k - 1]
vert = np.sqrt(dg) * float(Wv(rho))
print('k=%d E=%.4f lam=%s vertex: diag=%.6f rho=%.5f value=%.6f' % (k, E, sys.argv[3], dg, rho, vert))
for r in range(2, k):
    d = k - r
    Wd, rd = tabs[d] if d >= 2 else (None, (0, 0))
    val, p = face_value_W(k, E, mus, r, Wd, rd)
    print('  support size r=%d (d=%d): max value=%.6f at P0=%s  ratio to vertex=%.4f  dominated=%s'
          % (r, d, val, np.round(p, 4), val / vert, val < vert))
