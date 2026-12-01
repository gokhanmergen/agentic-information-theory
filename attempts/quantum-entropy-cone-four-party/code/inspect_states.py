#!/usr/bin/env python3
"""
Independent, brute-force verification and spectral dissection of the F_1..F_4-violating
5-party pure quantum states!
- Computes all 15 reduced density matrices directly via einsum partial trace (no complement shortcut!).
- Re-checks F_1, F_2, F_3, F_4 >= 0 on ALL 46 rays of Sigma_4^stab and ALL 120 S_5-perms of all 41 rays of Gamma_4.
- Prints exact marginal spectra, ranks, entropy vectors, and Schmidt structures!
"""
import glob
import itertools
import numpy as np
from analyze_sigma4 import SUBSETS, NAMES, IDX
from analyze_cones_deep import build_gamma4_ineqs, permute_ray_s5
from analyze_sigma4 import double_description_cone

def brute_force_entropy_vec(psi):
    """
    Completely independent computation of all 15 marginal entropies S(rho_S)
    for S nonempty subset of {0,1,2,3}, from a 5-party pure state psi of shape (d0,d1,d2,d3,d4).
    Also returns S(E) and spectra of all 15 marginals.
    """
    psi = psi / np.linalg.norm(psi)
    dims = psi.shape
    S_vec = np.zeros(15)
    spectra = {}
    for k, s in enumerate(SUBSETS):
        keep = tuple(sorted(s))
        trace_out = tuple(i for i in range(5) if i not in keep)
        axes = keep + trace_out
        d_keep = int(np.prod([dims[i] for i in keep]))
        d_tr = int(np.prod([dims[i] for i in trace_out]))
        M = np.transpose(psi, axes).reshape(d_keep, d_tr)
        rho = M @ M.conj().T
        evals = np.linalg.eigvalsh(rho)
        evals = np.sort(np.maximum(evals, 0.0))[::-1]
        pos = evals[evals > 1e-13]
        S_vec[k] = float(-np.sum(pos * np.log2(pos)))
        spectra[NAMES[k]] = pos
    # Also verify pure-state symmetry S(ABCD) == S(E)
    M_E = np.transpose(psi, (4, 0, 1, 2, 3)).reshape(dims[4], -1)
    ev_E = np.sort(np.maximum(np.linalg.eigvalsh(M_E @ M_E.conj().T), 0.0))[::-1]
    ev_E = ev_E[ev_E > 1e-13]
    S_E = float(-np.sum(ev_E * np.log2(ev_E)))
    assert abs(S_vec[14] - S_E) < 1e-12, f"Pure state mismatch: S(ABCD)={S_vec[14]} vs S(E)={S_E}"
    return S_vec, spectra

def main():
    data = np.load("attempts/quantum-entropy-cone-four-party/code/cone_facets.npz")
    A_sig4 = data["A_sig4"]
    A_ing = data["A_ing"]
    A_zy = data["A_zy"]
    new_facets = data["new_facets"]
    rays_stab = data["rays_stab"]
    s5_vamos = data["s5_vamos"]

    # Independent check of new_facets on rays_stab and ALL S_5(Gamma_4)
    A_gam4 = build_gamma4_ineqs()
    rays_gam4 = double_description_cone(A_gam4)
    for f in new_facets:
        assert np.all(rays_stab @ f >= 0), "Facet violated on Sigma_4^stab!"
        assert np.all(s5_vamos @ f >= 0), "Facet violated on S_5(Vamos)!"
    # Check ALL 120 S_5 perms of ALL 41 Gamma_4 rays!
    s5_gam4 = set()
    for r in rays_gam4:
        for p in itertools.permutations(range(5)):
            s5_gam4.add(tuple(permute_ray_s5(r, p).tolist()))
    M_gam = np.array(list(s5_gam4), dtype=int)
    min_on_all_gam = int(np.min(M_gam @ new_facets.T))
    print(f"INDEPENDENT CHECK: min of ALL 210 new facets on ALL {len(M_gam)} rays of S_5(Gamma_4) = {min_on_all_gam}")
    assert min_on_all_gam >= 0

    # Inspect saved states
    saved = sorted(glob.glob("attempts/quantum-entropy-cone-four-party/code/viol_F*.npy"))
    for path in saved:
        psi = np.load(path)
        S, spectra = brute_force_entropy_vec(psi)
        nf_vals = new_facets @ S
        best_nf_idx = int(np.argmin(nf_vals))
        best_nf = float(nf_vals[best_nf_idx])
        min_sw = float(np.min(A_sig4 @ S))
        min_ing = float(np.min(A_ing @ S))
        min_zy = float(np.min(A_zy @ S))
        print(f"\n=== {path.split('/')[-1]} (shape={psi.shape}) ===")
        print(f"  min SSA/WM   = {min_sw:+.2e}")
        print(f"  min S5-Ing   = {min_ing:+.10f}")
        print(f"  min S5-ZY    = {min_zy:+.10f}")
        print(f"  min NewFacet = {best_nf:+.10f}")
        print(f"  S_vec = {[round(float(x), 6) for x in S]}")
        if "F3_dims_3_3_3_3_2" in path or "F3_dims_3_3_2_2_2" in path or "F4_dims_3_3_3_3_3" in path or "F1_dims_3_3_3_3_3" in path:
            print("  Marginal spectra (nonzero eigenvalues):")
            for name in NAMES:
                ev = spectra[name]
                print(f"    {name:4s} (rk={len(ev):2d}, S={S[NAMES.index(name)]:.6f}): {[round(float(x), 6) for x in ev]}")

if __name__ == '__main__':
    main()
