#!/usr/bin/env python3
"""
Deep polyhedral analysis of subcones of Sigma_4:
1. Check monotonicity of Ray I and Ray II on every 4-party subset of {A,B,C,D,E}.
2. Compare Vamos matroid ray (the unique Ingleton-violating extreme ray of classical Gamma_4)
   with Ray I and Ray II!
3. Compute the exact extreme rays of Sigma_4^ZY = Sigma_4 cap {all 60 S_5-ZY >= 0}!
4. Compute the exact facets of conv(Sigma_4^stab cup S_5(Gamma_4)) and conv(36 realizable rays)!
5. Check all 60 S_5-ZY inequalities and ALL Matus / DFZ classical non-Shannon inequalities on Sigma_4!
"""
import itertools
import numpy as np
from scipy.optimize import linprog
from analyze_sigma4 import (
    SUBSETS, IDX, build_ssa_wm_inequalities, remove_redundant_ineqs,
    double_description_cone, s5_orbit_rep
)
from check_cones_and_zy import (
    U5, s5_subset_vec, s5_MI, s5_CMI, build_s5_ingleton, build_s5_zy
)

def build_gamma4_ineqs():
    """Classical Shannon cone Gamma_4 on {A,B,C,D}: SSA + monotonicity h(S) <= h(S u {i})."""
    rows = {}
    all_subs = [frozenset(s) for k in range(5) for s in itertools.combinations(range(4), k)]
    for S in all_subs:
        for T in all_subs:
            v = s5_subset_vec(S) + s5_subset_vec(T) - s5_subset_vec(S | T) - s5_subset_vec(S & T)
            if np.any(v):
                g = np.gcd.reduce(np.abs(v))
                v = v // g
                rows[tuple(v.tolist())] = 'SSA'
        for i in range(4):
            if i not in S:
                v = s5_subset_vec(S | frozenset([i])) - s5_subset_vec(S)
                if np.any(v):
                    rows[tuple(v.tolist())] = 'MONO'
    A = np.array(list(rows.keys()), dtype=int)
    keep = remove_redundant_ineqs(A)
    return A[keep]

def permute_ray_s5(ray, perm):
    """Apply S_5 permutation perm (tuple of length 5) to ray in R^15."""
    h = {frozenset(): 0}
    for s, val in zip(SUBSETS, ray):
        h[s] = int(val)
    for k in range(6):
        for s in itertools.combinations(range(5), k):
            fs = frozenset(s)
            if fs not in h:
                h[fs] = h[U5 - fs]
    return np.array([h[frozenset(perm[x] for x in s)] for s in SUBSETS], dtype=int)

def check_in_cone(ray, generators):
    """Check if ray in cone(generators), i.e., exists c >= 0 with generators.T @ c == ray."""
    # Solve min 0 s.t. G^T c = ray, c >= 0
    G = generators.astype(float)
    n = G.shape[0]
    res = linprog(np.zeros(n), A_eq=G.T, b_eq=ray.astype(float), bounds=(0, None), method='highs')
    return res.success

def main():
    rows_sw = build_ssa_wm_inequalities()
    A_all = np.array(list(rows_sw.keys()), dtype=int)
    keep = remove_redundant_ineqs(A_all)
    A_sig4 = A_all[keep]
    rays76 = double_description_cone(A_sig4)

    A_ing = np.array(list(build_s5_ingleton().keys()), dtype=int)
    A_zy = np.array(list(build_s5_zy().keys()), dtype=int)

    # 1. Classical Gamma_4 extreme rays!
    A_gam4 = build_gamma4_ineqs()
    print(f"Non-redundant facets of classical Gamma_4: {len(A_gam4)}")
    rays_gam4 = double_description_cone(A_gam4)
    print(f"Total extreme rays of classical Gamma_4: {len(rays_gam4)}")

    # Find Vamos rays (those violating Ingleton in Gamma_4)
    vamos_rays = [r for r in rays_gam4 if np.min(A_ing @ r) < 0]
    print(f"Extreme rays of Gamma_4 violating S_5-Ingleton (Vamos class): {len(vamos_rays)}")
    v0 = vamos_rays[0]
    print(f"  Vamos rep: {list(v0)}")
    print(f"  Vamos min S_5-Ing: {np.min(A_ing @ v0)}, min S_5-ZY: {np.min(A_zy @ v0)}")

    # Check if Ray I or Ray II is in S_5(Gamma_4)!
    rayI = np.array([3,3,2,2, 4,3,3,3,3,4, 4,4,3,3, 2])
    rayII = np.array([3,3,3,3, 4,4,4,4,4,6, 5,5,5,5, 2])

    for name, r in [("Ray I", rayI), ("Ray II", rayII)]:
        mono_in_some_perm = False
        for p in itertools.permutations(range(5)):
            rp = permute_ray_s5(r, p)
            if np.all(A_gam4 @ rp >= 0):
                mono_in_some_perm = True
                print(f"{name} IS in Gamma_4 under perm {p}: {list(rp)}")
                break
        if not mono_in_some_perm:
            print(f"{name} is NOT in pi(Gamma_4) for ANY pi in S_5!")

    # Check if Vamos ray is in Sigma_4, and decompose Vamos ray in Sigma_4!
    print(f"\nVamos ray satisfies Sigma_4? {np.all(A_sig4 @ v0 >= 0)}")
    # Check if Vamos ray is in conv(Sigma_4^stab) -> no, violates Ingleton!
    # Check how Vamos ray relates to Ray I and Ray II!
    # Express Vamos ray as positive combo of 76 rays (find sparsest/LP)
    # Specifically, what is the maximum weight of Ray I / Ray II needed?
    # Even simpler: check if Ray I or Ray II is in conv(Sigma_4^stab cup S_5(Gamma_4))!
    A_stab_all = np.vstack([A_sig4, A_ing])
    A_stab = A_stab_all[remove_redundant_ineqs(A_stab_all)]
    rays_stab = double_description_cone(A_stab)

    # All S_5 images of Gamma_4 extreme rays
    s5_gam4_set = set()
    for r in rays_gam4:
        for p in itertools.permutations(range(5)):
            s5_gam4_set.add(tuple(permute_ray_s5(r, p).tolist()))
    s5_gam4_rays = np.array(list(s5_gam4_set), dtype=int)
    print(f"Total distinct rays in S_5(extr(Gamma_4)): {len(s5_gam4_rays)}")

    all_stab_and_gam = np.vstack([rays_stab, s5_gam4_rays])
    print(f"Ray I in conv(Sigma_4^stab cup S_5(Gamma_4))?  {check_in_cone(rayI, all_stab_and_gam)}")
    print(f"Ray II in conv(Sigma_4^stab cup S_5(Gamma_4))? {check_in_cone(rayII, all_stab_and_gam)}")

    # Check decomposition of Vamos ray in terms of the 76 rays of Sigma_4!
    # Specifically check Vamos - Ray I or Ray I + Bell pairs = Vamos!
    print("\n=== CHECKING RELATION BETWEEN VAMOS, RAY I, AND RAY II ===")
    # Vamos has S_5-singletons (2,2,2,2,4)! Wait: S(ABCD)=4 -> S(E)=4!
    # Ray I has S_5-singletons (3,3,2,2,2)!
    # Ray II has S_5-singletons (3,3,3,3,2)!
    # Find minimum of (c_RayI, c_RayII) or check exact decomposition of Vamos in Sigma_4!
    is_rayI = np.array([s5_orbit_rep(r)[1] == s5_orbit_rep(rayI)[1] for r in rays76])
    is_rayII = np.array([s5_orbit_rep(r)[1] == s5_orbit_rep(rayII)[1] for r in rays76])
    # Check if Vamos is in cone(rays76 without Ray II) and cone(rays76 without Ray I)!
    print(f"Vamos in cone(36 realizable + Ray I)?  {check_in_cone(v0, rays76[~is_rayII])}")
    print(f"Vamos in cone(36 realizable + Ray II)? {check_in_cone(v0, rays76[~is_rayI])}")
    # Find explicit decomposition of Vamos in cone(36 realizable + Ray I)
    G1 = rays76[~is_rayII]
    res = linprog(np.ones(len(G1)), A_eq=G1.T.astype(float), b_eq=v0.astype(float), bounds=(0, None), method='highs')
    if res.success:
        print("Explicit decomposition of Vamos using 36 realizable + Ray I:")
        for idx, c in enumerate(res.x):
            if c > 1e-9:
                tag = "RAY_I" if s5_orbit_rep(G1[idx])[1] == s5_orbit_rep(rayI)[1] else "REALIZ"
                print(f"  {c:.4f} * [{tag}] {list(G1[idx])}")

    # Check Ray I vs Vamos + Bell pairs? No, Vamos is INSIDE Sigma_4, so Vamos = sum of extreme rays of Sigma_4!
    # Wait: that means Vamos = 1*RayI + (some realizable rays)!!
    # Let's also check if Vamos is in cone(36 realizable + Ray II)!
    G2 = rays76[~is_rayI]
    res2 = linprog(np.ones(len(G2)), A_eq=G2.T.astype(float), b_eq=v0.astype(float), bounds=(0, None), method='highs')
    if res2.success:
        print("Explicit decomposition of Vamos using 36 realizable + Ray II:")
        for idx, c in enumerate(res2.x):
            if c > 1e-9:
                tag = "RAY_II" if s5_orbit_rep(G2[idx])[1] == s5_orbit_rep(rayII)[1] else "REALIZ"
                print(f"  {c:.4f} * [{tag}] {list(G2[idx])}")

    # NOW: Compute the EXACT non-redundant facets of Sigma_4^ZY = Sigma_4 cap {all 60 S_5-ZY >= 0}!
    print("\n=== ANALYZING Sigma_4^ZY = Sigma_4 cap {all 60 S_5-ZY >= 0} ===")
    A_zy_all = np.vstack([A_sig4, A_zy])
    keep_zy = remove_redundant_ineqs(A_zy_all)
    n_sw_zy = sum(1 for i in keep_zy if i < len(A_sig4))
    n_zy_kept = sum(1 for i in keep_zy if i >= len(A_sig4))
    print(f"Non-redundant facets of Sigma_4^ZY: {len(keep_zy)} (SSA/WM={n_sw_zy}, S_5-ZY={n_zy_kept})")

    # Check if we can compute the extreme rays of Sigma_4^ZY or how many it has!
    # Wait: 100 facets in R^15 might have more rays, let's check if a quick test works or how fast DD is!
    # First let's compute the exact facets of cone(36 realizable rays) via dual DD!
    # Wait: the dual of cone(36 rays) is {y : R y >= 0} where R is 36 x 15! That has ONLY 36 inequalities!
    print("\n=== EXACT FACETS OF Sigma_4^known36 = cone(36 realizable extreme rays of Sigma_4) ===")
    rays36 = rays76[~is_rayI & ~is_rayII]
    assert len(rays36) == 36
    # Wait: to get facets of cone(rays36), run DD on {y : rays36 @ y >= 0}!
    # First remove redundant rays (none, they are extreme rays of Sigma_4!).
    facets36 = double_description_cone(rays36)
    print(f"Total facets of cone(36 realizable rays): {len(facets36)}")
    # Classify facets36 into S_5 classes!
    # First check which facets are already SSA/WM or S_5-Ingleton!
    sw_set = {tuple(r.tolist()) for r in A_sig4}
    ing_set = {tuple(r.tolist()) for r in A_ing}
    zy_set = {tuple(r.tolist()) for r in A_zy}
    n_is_sw = sum(1 for f in facets36 if tuple(f.tolist()) in sw_set)
    n_is_ing = sum(1 for f in facets36 if tuple(f.tolist()) in ing_set)
    n_is_zy = sum(1 for f in facets36 if tuple(f.tolist()) in zy_set)
    print(f"  Matches: SSA/WM={n_is_sw}, S_5-Ingleton={n_is_ing}, S_5-ZY={n_is_zy}, OTHER={len(facets36)-n_is_sw-n_is_ing-n_is_zy}")

    # Group OTHER facets by their action on Ray I, Ray II, and Vamos!
    other_facets = [f for f in facets36 if tuple(f.tolist()) not in sw_set and tuple(f.tolist()) not in ing_set]
    print(f"\nNon-(SSA/WM/Ingleton) facets of cone(36 rays): {len(other_facets)}")
    # Group by (min on RayI orbit, min on RayII orbit, min on Stab-Class5, min on Vamos, L1 norm)
    # Better: group by S_5 orbit of the facet!
    def facet_s5_rep(f):
        # Dual action: (pi*f) . h = f . (pi^-1 h)
        orb = set()
        for p in itertools.permutations(range(5)):
            # compute vector fp such that fp . e_i = f . permute(e_i, p)
            # Wait: quicker to just express f on all subsets or apply perm matrix
            pass
        return tuple(sorted(int(np.dot(f, r)) for r in rays76))

    # Actually let's build the 120 S_5 permutation matrices on R^15 once!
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

    f_classes = {}
    for f in other_facets:
        rep, sz = facet_orbit_rep(f)
        f_classes.setdefault(rep, []).append(f)

    print(f"S_5 classes of NEW facets of cone(36 rays): {len(f_classes)}")
    rayI_orb = rays76[is_rayI]
    rayII_orb = rays76[is_rayII]
    stab5_rays = np.array([r for r in rays_stab if not any(np.array_equal(r, x) for x in rays76)], dtype=int)
    for ci, (rep, mems) in enumerate(sorted(f_classes.items(), key=lambda kv: (len(kv[1]), sum(abs(x) for x in kv[0])))):
        f = mems[0]
        mI = int(np.min(rayI_orb @ f))
        mII = int(np.min(rayII_orb @ f))
        mS5 = int(np.min(stab5_rays @ f))
        mV = int(np.min(s5_gam4_rays @ f))
        print(f"  Facet-Class {ci+1}: |S5|={len(mems):3d} | min(RayI)={mI:3d} | min(RayII)={mII:3d} | min(Stab5)={mS5:3d} | min(S5-Gamma4)={mV:3d}")
        print(f"    rep = {list(f)}")

if __name__ == '__main__':
    main()
