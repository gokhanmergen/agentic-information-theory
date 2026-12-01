#!/usr/bin/env python3
"""
1. Dissect |Psi_14> completely:
   - Which exact S_5-Ingleton and F_k inequalities does it violate?
   - Does it satisfy ALL 6 S_4-Ingleton inequalities (where E of dim 2 is excluded)?
   - Check the Ingleton score Ing(X,Y;Z,W) / S(XYZW) for the violated permutation!
   - Generalize |Psi_14> to the 2-parameter family with weights (w, u) and check optimal w/u!
2. Check whether viol_F1, viol_F2, viol_F3, viol_F4 at (3,3,3,3,3) are genuinely coherent
   (or also distance-3 classical lifts), and compute their exact S_4 vs S_5 Ingleton values!
3. Test the Rank-2 Conjecture: can ANY (dA, dB, dC, dD, 2) state violate S_4-Ingleton (excluding E)?
"""
import itertools
import numpy as np
from analyze_sigma4 import SUBSETS, NAMES, IDX
from check_cones_and_zy import U5, build_s5_ingleton, build_s5_zy
from inspect_states import brute_force_entropy_vec
from optimize_quantum_states import optimize_functional, make_ingleton_vec

def main():
    data = np.load("attempts/quantum-entropy-cone-four-party/code/cone_facets.npz")
    A_ing = data["A_ing"]
    A_zy = data["A_zy"]
    new_facets = data["new_facets"]
    ing_dict = build_s5_ingleton()
    ing_keys = list(ing_dict.keys())
    ing_perms = list(ing_dict.values())

    # 1. Exact |Psi_14>
    psi14 = np.zeros((3,3,3,2,2), dtype=float)
    s3 = np.sqrt(3.0)
    psi14[0,0,0,1,1] = s3
    psi14[1,0,1,0,0] = s3
    psi14[2,1,2,1,1] = s3
    psi14[0,1,0,0,0] = s3
    psi14[2,2,0,0,1] = 1.0
    psi14[1,2,0,1,0] = 1.0
    psi14 /= np.sqrt(14.0)

    S, spectra = brute_force_entropy_vec(psi14)
    print("=== |Psi_14> ANALYSIS ===")
    # Print ALL violated S_5-Ingleton inequalities
    for idx, (k, p) in enumerate(zip(ing_keys, ing_perms)):
        val = float(np.dot(k, S))
        if val < 1e-6:
            excl = (set(range(5)) - set(p)).pop()
            s_excl = S[14] if excl == 4 else S[excl]
            pnames = ''.join('ABCDE'[x] for x in p)
            print(f"  Ing({pnames[:2]};{pnames[2:]}) [excl={'ABCDE'[excl]}, S_excl={s_excl:.6f}] = {val:+.10f} | score = {val/s_excl:+.8f}")

    # Check S_4-Ingleton specifically (excl == 4, i.e., E)
    s4_ings = [float(np.dot(k, S)) for k, p in zip(ing_keys, ing_perms) if 4 not in p]
    print(f"  Min S_4-Ingleton (excl E, d_E=2) on |Psi_14>: {min(s4_ings):+.10f}")

    # Check which of F_1..F_4 are violated by |Psi_14>!
    rayI_orb = data["rayI_orb"]
    rayII_orb = data["rayII_orb"]
    print("  Violated separating facets (of conv(Stab U S_5(Gamma_4))) on |Psi_14>:")
    by_class = {}
    for fi, f in enumerate(new_facets):
        val = float(f @ S)
        if val < -1e-6:
            sig = (int(np.min(rayI_orb @ f)), int(np.min(rayII_orb @ f)), int(np.sum(np.abs(f))))
            by_class.setdefault(sig, []).append((val, f))
    for sig, lst in sorted(by_class.items()):
        lst.sort(key=lambda x: x[0])
        print(f"    Facet class {sig}: {len(lst)} violated, min = {lst[0][0]:+.10f}")
        print(f"      example vec = {list(lst[0][1])}")

    # 2. Check the 1-parameter family |Psi(t)> with weights w = (1 - 2t)/4, u = t (for t in (0, 1/2)):
    print("\n=== 1-PARAMETER FAMILY |Psi(t)> (weights w,w,w,w,u,u with 4w+2u=1) ===")
    for t in [0.02, 0.05, 1/14, 0.1, 1/6, 0.25]:
        u = t
        w = (1.0 - 2*u) / 4.0
        psi_t = np.zeros((3,3,3,2,2))
        sw, su = np.sqrt(w), np.sqrt(u)
        psi_t[0,0,0,1,1] = sw
        psi_t[1,0,1,0,0] = sw
        psi_t[2,1,2,1,1] = sw
        psi_t[0,1,0,0,0] = sw
        psi_t[2,2,0,0,1] = su
        psi_t[1,2,0,1,0] = su
        St, _ = brute_force_entropy_vec(psi_t)
        print(f"  u={u:.5f} (w/u={w/u:5.2f}): min_Ing={np.min(A_ing @ St):+.8f}, min_NF={np.min(new_facets @ St):+.8f}, min_ZY={np.min(A_zy @ St):+.8f}")

    # 3. Check if viol_F1, viol_F2, viol_F3, viol_F4 at (3,3,3,3,3) have coherent vs classical spectra!
    print("\n=== CHECKING (3,3,3,3,3) STATES: DISTANCE-3 LIFT OR GENUINELY COHERENT? ===")
    # Check if there exists a valid H_tot such that S(i), S(ij) form a classical D_3(Gamma_5) vector!
    # Wait: even more directly, check how many nonzero amplitudes in local eigenbasis and check S(ABC) vs H_tot!
    from check_dist3_lift import build_gamma5_d3, IDX5, SUBS5
    from scipy.optimize import linprog
    A_ub, b_ub, A_eq, b_eq = build_gamma5_d3()
    for fname in ["viol_F1_dims_3_3_3_3_3.npy", "viol_F2_dims_3_3_3_3_3.npy",
                  "viol_F3_dims_3_3_3_3_3.npy", "viol_F4_dims_3_3_3_3_3.npy",
                  "viol_F4_dims_4_4_2_2_2.npy"]:
        psi = np.load(f"attempts/quantum-entropy-cone-four-party/code/{fname}")
        S, _ = brute_force_entropy_vec(psi)
        # Check if there exists H in D_3(Gamma_5) (unnormalized, i.e. H_tot free!) matching all 15 coords of S!
        # Remove normalization row from A_eq
        A_eq_free = A_eq[:-1]
        b_eq_free = b_eq[:-1]
        # Add 15 equality constraints H(small(k)) = S[k]
        eq_s = []
        rhs_s = []
        for k, s in enumerate(SUBSETS):
            t = s if len(s) <= 2 else (U5 - s)
            row = np.zeros(31)
            row[IDX5[t]] = 1.0
            eq_s.append(row)
            rhs_s.append(S[k])
        res = linprog(np.zeros(31), A_ub=A_ub, b_ub=b_ub,
                      A_eq=np.vstack([A_eq_free, np.array(eq_s)]),
                      b_eq=np.concatenate([b_eq_free, np.array(rhs_s)]),
                      bounds=(0, None), method='highs')
        # Also compute min violated Ingleton & its score!
        ing_vals = [float(np.dot(k, S)) for k in ing_keys]
        bi = int(np.argmin(ing_vals))
        p = ing_perms[bi]
        excl = (set(range(5)) - set(p)).pop()
        s_excl = S[14] if excl == 4 else S[excl]
        print(f"  {fname:30s}: in D_3(Gamma_5)? {str(res.success):5s} | min_Ing={ing_vals[bi]:+.6f} (score={ing_vals[bi]/s_excl:+.6f}) | min_NF={np.min(new_facets@S):+.6f}")

    # 4. Stress-test the Rank-2 Conjecture: can ANY (dA, dB, dC, dD, 2) state violate S_4-Ingleton (excluding E)?
    print("\n=== STRESS-TESTING RANK-2 CONJECTURE: min Ing(A,B;C,D) with d_E = 2 ===")
    v_ing = make_ingleton_vec()
    for dims in [(2,2,2,2,2), (3,3,2,2,2), (3,3,3,3,2), (4,4,2,2,2), (4,4,3,3,2), (4,4,4,4,2)]:
        D = int(np.prod(dims))
        n_rep = 60 if D <= 120 else (30 if D <= 300 else 15)
        val, _, _ = optimize_functional(v_ing, dims, n_restarts=n_rep, use_complex=True, maxiter=500, seed=999+D)
        print(f"  dims={str(dims):16s} (d_E=2): min Ing(A,B;C,D) = {val:+.10f}")

if __name__ == '__main__':
    main()
