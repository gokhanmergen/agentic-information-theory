"""Pairs test: max coherent information of N1 (x) N2 over all 4-dim inputs.
N1 in the depolarizing 'unknown window' p in (0.1893, 0.25) (non-AD, Q1 = 0);
N2 antidegradable (amplitude damping g >= 1/2, depolarizing p >= 1/4, a non-unital
AD channel), or another unknown-window depolarizing channel.  float64, BFGS, 24 random
restarts + structured starts (maximally entangled across the two inputs, I/4)."""
import numpy as np
from product_coherent_info import dep, ampdamp, pauli, tensor_kraus, q1, coh_info

phi = np.zeros((4, 4), complex); v = np.array([1, 0, 0, 1]) / np.sqrt(2); phi = np.outer(v, v.conj())
starts = [np.eye(4) / 4, 0.5 * phi + 0.5 * np.eye(4) / 4]
N2s = {"ampdamp(0.5)": ampdamp(0.5), "ampdamp(0.6)": ampdamp(0.6), "ampdamp(0.8)": ampdamp(0.8),
       "dep(0.25)": dep(0.25), "dep(0.3)": dep(0.3),
       "pauli(0.05,0.05,0.4) [AD? see note]": pauli(0.05, 0.05, 0.4)}
for p in (0.19, 0.21, 0.23, 0.245):
    for name, K2 in list(N2s.items()) + [(f"dep({q})", dep(q)) for q in (0.19, 0.23)]:
        val, rho = q1(tensor_kraus(dep(p), K2), 4, restarts=24, seed=1, extra_starts=starts)
        print(f"dep({p}) x {name:38s}: max I_c = {val:+.3e}", flush=True)
