#!/usr/bin/env python3
"""Random product base points with a qutrit reference (dR = 3): top transverse-Hessian
eigenvalue of the complete-BKM gap at a given p.  Usage: scan_dR3.py p nbases seed"""
import sys
import numpy as np
import hessian as H

p = float(sys.argv[1]); nb = int(sys.argv[2]); seed = int(sys.argv[3])
rng = np.random.default_rng(seed)
K = H.kraus(p)
basis = H.herm_basis(6)
worst = -np.inf
for t in range(nb):
    tl = rng.dirichlet(np.ones(3) * rng.choice([0.3, 1.0, 3.0]))
    tl = np.clip(tl, 1e-3, None); tl /= tl.sum()
    tau = np.diag(tl).astype(complex)
    rw = rng.choice([0.0, rng.uniform(0, 0.95)])
    om = (H.I2 + rw * H.PZ) / 2
    A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)); Hm = A + A.conj().T
    Hm -= np.trace(Hm) / 3 * np.eye(3)
    sigma, X = np.kron(tau, om), np.kron(Hm, om)
    Qm = H.qform_exact(sigma, X, K, 3, basis)
    ev = np.linalg.eigvalsh(Qm)
    r = ev[-1] / np.max(np.abs(ev))
    worst = max(worst, r)
    print(f"p={p} tau={np.round(tl,3)} rw={rw:.3f} top/scale={r:.2e}")
    sys.stdout.flush()
print("max top/scale:", worst)
