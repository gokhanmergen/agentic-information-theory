#!/usr/bin/env python3
"""Sign of the top transverse-Hessian eigenvalue (dR = 2) at p = 0.2356 > p_* over a grid of
base points tau = (I + rt Z)/2, omega = (I + rw Z)/2, H = cos(th) X + sin(th) Z.
Prints the top eigenvalue relative to the spectral scale; positive => c.l.n. fails at p."""
import sys
import numpy as np
import hessian as H

p = float(sys.argv[1]) if len(sys.argv) > 1 else 0.2356
worst = -np.inf
for rt in [0.0, 0.01, 0.1, 0.3, 0.5, 0.7, 0.9, 0.99]:
    for rw in [0.0, 0.3, 0.6, 0.9, 0.99]:
        for th in np.linspace(0, np.pi / 2, 5):
            ev, _, _ = H.lam_max_exact(p, rt, rw, th)
            r = ev[-1] / np.max(np.abs(ev))
            worst = max(worst, r)
            print(f"p={p} rt={rt} rw={rw} th={th:.3f} top/scale={r:.2e} top={ev[-1]:.2e}")
            sys.stdout.flush()
print("max top/scale:", worst)
