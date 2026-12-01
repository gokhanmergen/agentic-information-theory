#!/usr/bin/env python3
"""
Compute the exact facets of Sigma_4^{stab+class} = cone(Sigma_4^stab cup S_5(Gamma_4))!
Since every non-Vamos extreme ray of Gamma_4 is already in Sigma_4^stab,
the generators are just the 46 extreme rays of Sigma_4^stab + 30 S_5-images of Vamos!
Any quantum state violating one of these facets is PROVABLY outside
conv(Stabilizer cup S_5(Gamma_4)) — i.e. genuinely quantum, non-stabilizer, non-classical-mixture!
"""
import itertools
import numpy as np
from analyze_sigma4 import (
    SUBSETS, IDX, build_ssa_wm_inequalities, remove_redundant_ineqs,
    double_description_cone, s5_orbit_rep
)
from check_cones_and_zy import U5, build_s5_ingleton, build_s5_zy
from analyze_cones_deep import build_gamma4_ineqs, permute_ray_s5, check_in_cone

def main():
    rows_sw = build_ssa_wm_inequalities()
    A_all = np.array(list(rows_sw.keys()), dtype=int)
    A_sig4 = A_all[remove_redundant_ineqs(A_all)]
    rays76 = double_description_cone(A_sig4)

    A_ing = np.array(list(build_s5_ingleton().keys()), dtype=int)
    A_zy = np.array(list(build_s5_zy().keys()), dtype=int)

    A_stab_all = np.vstack([A_sig4, A_ing])
    A_stab = A_stab_all[remove_redundant_ineqs(A_stab_all)]
    rays_stab = double_description_cone(A_stab)

    A_gam4 = build_gamma4_ineqs()
    rays_gam4 = double_description_cone(A_gam4)
    vamos_rays = [r for r in rays_gam4 if np.min(A_ing @ r) < 0]

    # S_5 orbit of Vamos
    s5_vamos_set = set()
    for r in vamos_rays:
        for p in itertools.permutations(range(5)):
            s5_vamos_set.add(tuple(permute_ray_s5(r, p).tolist()))
    s5_vamos = np.array(list(s5_vamos_set), dtype=int)
    print(f"|S_5(Vamos)| = {len(s5_vamos)}")

    # Verify all non-Vamos rays of S_5(Gamma_4) are already in Sigma_4^stab
    for r in rays_gam4:
        if np.min(A_ing @ r) >= 0:
            assert np.all(A_stab @ r >= 0)
    print("Verified: every non-Vamos ray of Gamma_4 is inside Sigma_4^stab!")

    # Remove redundant generators from rays_stab U s5_vamos
    gens_all = np.vstack([rays_stab, s5_vamos])
    keep_g = remove_redundant_ineqs(gens_all)
    gens = gens_all[keep_g]
    print(f"Extreme rays of Sigma_4^(stab+Gamma4): {len(gens)} (from {len(gens_all)})")
    n_stab_kept = sum(1 for i in keep_g if i < len(rays_stab))
    n_vam_kept = sum(1 for i in keep_g if i >= len(rays_stab))
    print(f"  kept from Stab: {n_stab_kept}/{len(rays_stab)}, kept from Vamos: {n_vam_kept}/{len(s5_vamos)}")

    # Compute exact facets via dual DD on {y : gens @ y >= 0}
    print("Running exact dual DD for facets of Sigma_4^(stab+Gamma4)...")
    facets = double_description_cone(gens)
    print(f"Total facets of Sigma_4^(stab+Gamma4): {len(facets)}")

    sw_set = {tuple(r.tolist()) for r in A_sig4}
    zy_set = {tuple(r.tolist()) for r in A_zy}
    new_facets = [f for f in facets if tuple(f.tolist()) not in sw_set]
    print(f"  SSA/WM facets: {len(facets) - len(new_facets)}, NEW separating facets: {len(new_facets)}")

    # Build S_5 permutation matrices to classify new facets
    perm_mats = []
    for p in itertools.permutations(range(5)):
        M = np.zeros((15, 15), dtype=int)
        for j, s in enumerate(SUBSETS):
            ps = frozenset(p[x] for x in s)
            if 4 in ps:
                ps = U5 - ps
            M[j, IDX[ps]] = 1
        perm_mats.append(M)

    def facet_orbit_rep(f):
        orb = {tuple((f @ M).tolist()) for M in perm_mats}
        return min(orb), len(orb)

    rayI = np.array([3,3,2,2, 4,3,3,3,3,4, 4,4,3,3, 2])
    rayII = np.array([3,3,3,3, 4,4,4,4,4,6, 5,5,5,5, 2])
    rayI_orb = np.array([r for r in rays76 if s5_orbit_rep(r)[1] == s5_orbit_rep(rayI)[1]], dtype=int)
    rayII_orb = np.array([r for r in rays76 if s5_orbit_rep(r)[1] == s5_orbit_rep(rayII)[1]], dtype=int)

    f_classes = {}
    for f in new_facets:
        rep, _ = facet_orbit_rep(f)
        f_classes.setdefault(rep, []).append(f)

    print(f"\nS_5 classes of NEW facets separating Ray I / Ray II from conv(Stab U S_5(Gamma_4)): {len(f_classes)}")
    for ci, (rep, mems) in enumerate(sorted(f_classes.items(), key=lambda kv: (len(kv[1]), sum(abs(x) for x in kv[0])))):
        f = mems[0]
        mI = int(np.min(rayI_orb @ f))
        mII = int(np.min(rayII_orb @ f))
        mV = int(np.min(s5_vamos @ f))
        mStab = int(np.min(rays_stab @ f))
        print(f"  NewFacet-Class {ci+1}: |S5|={len(mems):3d} | min(RayI)={mI:3d} | min(RayII)={mII:3d} | min(Vamos)={mV:3d} | min(Stab)={mStab:3d}")
        print(f"    vec = {list(f)}")

    # Save facets to npz for fast C++/Python optimization!
    np.savez(
        "attempts/quantum-entropy-cone-four-party/code/cone_facets.npz",
        A_sig4=A_sig4,
        A_ing=A_ing,
        A_zy=A_zy,
        new_facets=np.array(new_facets, dtype=int),
        rayI=rayI,
        rayII=rayII,
        rayI_orb=rayI_orb,
        rayII_orb=rayII_orb,
        rays_stab=rays_stab,
        s5_vamos=s5_vamos,
    )
    print("\nSaved cone_facets.npz successfully!")

if __name__ == '__main__':
    main()
