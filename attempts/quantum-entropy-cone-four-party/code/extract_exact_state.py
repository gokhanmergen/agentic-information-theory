#!/usr/bin/env python3
"""
Extract the exact analytical form of viol_F3_dims_3_3_3_3_2.npy (and viol_F4_dims_4_4_2_2_2.npy)
by rotating into the single-party eigenbases!
"""
import numpy as np
from inspect_states import brute_force_entropy_vec
from analyze_sigma4 import NAMES

def canonicalize_local_bases(psi):
    """Rotate each party into the eigenbasis of its 1-party reduced density matrix."""
    dims = psi.shape
    psi_rot = psi.copy()
    for p in range(5):
        axes = (p,) + tuple(i for i in range(5) if i != p)
        M = np.transpose(psi_rot, axes).reshape(dims[p], -1)
        rho = M @ M.conj().T
        evals, U = np.linalg.eigh(rho)
        idx = np.argsort(evals)[::-1]
        U = U[:, idx]
        # Apply U^\dagger on party p
        psi_rot = np.tensordot(U.conj().T, psi_rot, axes=([1], [p]))
        # tensordot puts new axis at 0; move it back to p
        psi_rot = np.moveaxis(psi_rot, 0, p)
    return psi_rot

def inspect_one(path):
    print(f"\n================ {path.split('/')[-1]} ================")
    psi = np.load(path)
    S, spectra = brute_force_entropy_vec(psi)
    print("Single-party spectra:")
    for i, name in enumerate(['A', 'B', 'C', 'D', 'ABCD']):
        ev = spectra[name]
        print(f"  {name:4s}: {[round(float(x), 7) for x in ev]}  (x14: {[round(float(x)*14, 4) for x in ev]})")
    psi_c = canonicalize_local_bases(psi)
    # Count amplitudes above 1e-4
    nz = [(idx, psi_c[idx]) for idx in np.ndindex(psi_c.shape) if abs(psi_c[idx]) > 1e-4]
    print(f"Nonzero amplitudes in local eigenbasis: {len(nz)}")
    for idx, val in sorted(nz, key=lambda kv: -abs(kv[1])):
        print(f"  |{''.join(map(str, idx))}> : |a|^2 = {abs(val)**2:.6f} (x14={abs(val)**2*14:.4f})  a = {val.real:+.5f}{val.imag:+.5f}j")

inspect_one("attempts/quantum-entropy-cone-four-party/code/viol_F3_dims_3_3_3_3_2.npy")
inspect_one("attempts/quantum-entropy-cone-four-party/code/viol_F4_dims_4_4_2_2_2.npy")
inspect_one("attempts/quantum-entropy-cone-four-party/code/viol_F3_dims_3_3_2_2_2.npy")
