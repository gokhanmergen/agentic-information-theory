#!/usr/bin/env python3
"""
Search over 5-party pure states |psi>_{ABCDE} to minimize:
  1. Each of the 4 S_5-classes of NEW separating facets F_1, F_2, F_3, F_4
     of Sigma_4^{stab+Gamma4} = conv(Sigma_4^stab U S_5(Gamma_4))!
     (Remember: F_k >= 0 on ALL stabilizer states AND ALL S_5-permutations of Gamma_4!
      So ANY state with F_k(S(rho)) < 0 is PROVABLY outside conv(Stab U S_5(Gamma_4))!!)
  2. Direct distance/direction toward Ray I and Ray II (and Linden-Winter violation)!
  3. Express F_1, F_2, F_3, F_4 in clean human-readable entropy / mutual information form!
"""
import time
import itertools
import numpy as np
from analyze_sigma4 import SUBSETS, IDX, NAMES
from check_cones_and_zy import U5
from optimize_quantum_states import optimize_functional, entropy_and_grad

def format_facet(v):
    terms = []
    for c, name in zip(v, NAMES):
        c = int(c)
        if c == 0:
            continue
        if c == 1:
            terms.append(f"+ S({name})")
        elif c == -1:
            terms.append(f"- S({name})")
        elif c > 0:
            terms.append(f"+ {c} S({name})")
        else:
            terms.append(f"- {-c} S({name})")
    s = " ".join(terms)
    return s[2:] if s.startswith("+ ") else s

def main():
    data = np.load("attempts/quantum-entropy-cone-four-party/code/cone_facets.npz")
    new_facets = data["new_facets"]
    A_sig4 = data["A_sig4"]
    A_ing = data["A_ing"]
    A_zy = data["A_zy"]
    rayI_orb = data["rayI_orb"]
    rayII_orb = data["rayII_orb"]
    rays_stab = data["rays_stab"]
    s5_vamos = data["s5_vamos"]

    # Group new_facets by S_5 orbit
    perm_mats = []
    for p in itertools.permutations(range(5)):
        M = np.zeros((15, 15), dtype=int)
        for j, s in enumerate(SUBSETS):
            ps = frozenset(p[x] for x in s)
            if 4 in ps:
                ps = U5 - ps
            M[j, IDX[ps]] = 1
        perm_mats.append(M)

    f_classes = {}
    for f in new_facets:
        orb = {tuple((f @ M).tolist()) for M in perm_mats}
        rep = min(orb)
        f_classes.setdefault(rep, []).append(f)

    reps = []
    print("=== THE 4 S_5-CLASSES OF SEPARATING FACETS OF conv(Stab U S_5(Gamma_4)) ===")
    for ci, (rep, mems) in enumerate(sorted(f_classes.items(), key=lambda kv: (len(kv[1]), sum(abs(x) for x in kv[0])))):
        f = mems[0]
        reps.append((ci + 1, len(mems), f))
        print(f"\nF_{ci+1} (|S_5 orbit| = {len(mems)}):")
        print(f"  vec = {list(f)}")
        print(f"  expr: {format_facet(f)} >= 0")
        print(f"  min on Ray I  = {int(np.min(rayI_orb @ f))}, max on Ray I  = {int(np.max(rayI_orb @ f))}")
        print(f"  min on Ray II = {int(np.min(rayII_orb @ f))}, max on Ray II = {int(np.max(rayII_orb @ f))}")
        print(f"  min on Stab   = {int(np.min(rays_stab @ f))}, min on S5(Vamos) = {int(np.min(s5_vamos @ f))}")

    # Now optimize F_1, F_2, F_3, F_4 across dimensions!
    # Note: because F_k is NOT symmetric across all 5 parties (some parties have larger roles),
    # we test BOTH symmetric dims (2,2,2,2,2), (3,3,3,3,3), (4,4,4,4,4) AND asymmetric dims aligned with Ray I / Ray II!
    dim_sets = [
        (2,2,2,2,2),
        (3,3,2,2,2),
        (2,3,2,3,2),
        (3,3,3,3,2),
        (3,3,3,3,3),
        (4,4,2,2,2),
        (4,4,4,4,2),
    ]
    print("\n=== SEARCHING FOR QUANTUM VIOLATIONS OF F_1, F_2, F_3, F_4 ===")
    for ci, sz, f in reps:
        print(f"\n--- Optimizing F_{ci} (|orbit|={sz}) ---")
        f_float = f.astype(np.float64)
        for dims in dim_sets:
            t0 = time.time()
            D = int(np.prod(dims))
            n_rep = 30 if D <= 100 else (15 if D <= 250 else 8)
            val, psi, S = optimize_functional(f_float, dims, n_restarts=n_rep, use_complex=True, maxiter=400, seed=1000*ci + D)
            dt = time.time() - t0
            min_ing = float(np.min(A_ing @ S))
            min_zy = float(np.min(A_zy @ S))
            print(f"  dims={str(dims):16s} | min F_{ci} = {val:+.8f} | min_Ing={min_ing:+.6f} | min_ZY={min_zy:+.6f} | {dt:.2f}s")
            if val < -1e-5:
                print(f"  *** POTENTIAL BREAKTHROUGH VIOLATION OF F_{ci}!! val={val:.10f} ***")
                np.save(f"attempts/quantum-entropy-cone-four-party/code/viol_F{ci}_dims_{'_'.join(map(str,dims))}.npy", psi)

if __name__ == '__main__':
    main()
