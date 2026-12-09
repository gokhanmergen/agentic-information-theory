#!/usr/bin/env python3
"""Second zero family of the complete-BKM gap: sigma = sum_k q_k |k><k| x sigma_k (classical on R,
block-diagonal w.r.t. H = Z), X = L sigma with L = (Z - c) x I, c = Tr(Z sigma_R).  Then
(id x M)(X) = L (id x M)(sigma) commutes with (id x M)(sigma) for every channel M, so the gap vanishes,
and so does its first variation.  Print the top transverse-Hessian eigenvalue.  Usage: p nbases seed"""
import sys
import numpy as np
import hessian as H

p = float(sys.argv[1]); nb = int(sys.argv[2]); seed = int(sys.argv[3])
rng = np.random.default_rng(seed)
K = H.kraus(p)
basis = H.herm_basis(4)
Z = H.PZ


def qubit(r, th, ph):
    n = r * np.array([np.sin(th) * np.cos(ph), np.sin(th) * np.sin(ph), np.cos(th)])
    return (H.I2 + n[0] * H.PX + n[1] * H.PY + n[2] * H.PZ) / 2


worst = -np.inf
for t in range(nb):
    q0 = rng.uniform(0.05, 0.95)
    s0 = qubit(rng.choice([0.0, rng.uniform(0, 0.95)]), 0.0, 0.0)
    s1 = qubit(rng.uniform(0, 0.95), rng.uniform(0, np.pi), 0.0)
    P0 = np.diag([1, 0]).astype(complex); P1 = np.diag([0, 1]).astype(complex)
    sigma = q0 * np.kron(P0, s0) + (1 - q0) * np.kron(P1, s1)
    c = q0 - (1 - q0)
    L = np.kron(Z - c * H.I2, H.I2)
    X = L @ sigma
    assert abs(np.trace(X)) < 1e-12 and np.allclose(X, X.conj().T)
    base = H.dJ(sigma, X, K, 2)
    Qm = H.qform_exact(sigma, X, K, 2, basis)
    ev = np.linalg.eigvalsh(Qm)
    r = ev[-1] / np.max(np.abs(ev))
    worst = max(worst, r)
    print(f"p={p} q0={q0:.3f} base_gap={base:.1e} top/scale={r:.2e} top={ev[-1]:.2e}")
    sys.stdout.flush()
print("max top/scale:", worst)
