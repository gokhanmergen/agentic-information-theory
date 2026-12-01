#!/usr/bin/env python3
"""
1. Inspect simultaneous double-Ingleton violation on viol_F1_dims_3_3_3_3_3.npy!
2. Compute and optimize the Linden-Winter violation ratio:
     R_LW(rho) = (I(C:AB) - I(C:D)) / (I(A:C|B) + I(B:C|A) + I(A:B|D))
   both on our discovered states and via warm-started exact-gradient L-BFGS!
3. Test Matus (2007) inequalities M_2, M_3 (first verify exact Matus formula on classical dists!)
   on quantum states across dimensions + warm starts!
4. Find minimal-dimension violations of ALL FOUR facet classes F_1, F_2, F_3, F_4,
   and prepare exact rational states for mpmath.iv certification!
"""
import glob
import itertools
import numpy as np
from analyze_sigma4 import SUBSETS, NAMES, IDX
from check_cones_and_zy import U5, build_s5_ingleton, build_s5_zy, s5_MI, s5_CMI
from inspect_states import brute_force_entropy_vec
from deep_zy_and_ray_search import optimize_ratio
from optimize_quantum_states import optimize_functional

def main():
    data = np.load("attempts/quantum-entropy-cone-four-party/code/cone_facets.npz")
    A_sig4 = data["A_sig4"]
    A_ing = data["A_ing"]
    A_zy = data["A_zy"]
    new_facets = data["new_facets"]
    rayI_orb = data["rayI_orb"]
    rayII_orb = data["rayII_orb"]

    ing_dict = build_s5_ingleton()
    ing_items = list(ing_dict.items())

    # 1. Check viol_F1_dims_3_3_3_3_3.npy for SIMULTANEOUS violation of two S_5-Ingleton inequalities!
    print("=== 1. SIMULTANEOUS DOUBLE-INGLETON VIOLATION ON viol_F1_dims_3_3_3_3_3.npy ===")
    psi_f1 = np.load("attempts/quantum-entropy-cone-four-party/code/viol_F1_dims_3_3_3_3_3.npy")
    S_f1, _ = brute_force_entropy_vec(psi_f1)
    neg_ings = []
    for k, p in ing_items:
        val = float(np.dot(k, S_f1))
        if val < -1e-6:
            pn = ''.join('ABCDE'[x] for x in p)
            neg_ings.append((val, f"Ing({pn[:2]};{pn[2:]})", p))
    for val, name, p in sorted(neg_ings):
        print(f"  {name} = {val:+.10f}")
    # Check F_1 = Ing(X,Y;Z,W) + Ing(X,Y;Z,V)
    f1_facets = [f for f in new_facets if (int(np.min(rayI_orb @ f)), int(np.min(rayII_orb @ f)), int(np.sum(np.abs(f)))) == (-4, -2, 20)]
    f1_vals = [float(f @ S_f1) for f in f1_facets]
    print(f"  Min F_1 on viol_F1_dims_3_3_3_3_3.npy = {min(f1_vals):+.10f}")

    # Also check ALL 4 facet classes on ALL saved states!
    print("\n=== 2. BEST VIOLATIONS ACROSS ALL 4 FACET CLASSES & LINDEN-WINTER RATIO ===")
    # LW ratio over all S_5 permutations of (A,B,C,D):
    # LW_num(A,B,C,D) = I(C:AB) - I(C:D)
    # LW_den(A,B,C,D) = I(A:C|B) + I(B:C|A) + I(A:B|D)
    # Note: LW_den - LW_num = Ing(A,B;C,D), so LW_num / LW_den = 1 - Ing(A,B;C,D) / LW_den!
    lw_pairs = []
    for p in itertools.permutations(range(5), 4):
        A, B, C, D = [frozenset([x]) for x in p]
        num = s5_MI(C, A | B) - s5_MI(C, D)
        den = s5_CMI(A, C, B) + s5_CMI(B, C, A) + s5_CMI(A, B, D)
        lw_pairs.append((p, num.astype(float), den.astype(float)))

    def max_lw_ratio(S):
        best_r = -1e9
        best_info = None
        for p, num, den in lw_pairs:
            n = float(num @ S)
            d = float(den @ S)
            if d > 1e-9 and n / d > best_r:
                best_r = n / d
                best_info = (p, n, d)
        return best_r, best_info

    # Check on |Psi_14>, |Phi(1/6)>, |Phi(1/10)>, and all saved states!
    psi14 = np.zeros((3,3,3,2,2), dtype=float)
    s3 = np.sqrt(3.0)
    for idx, amp in [((0,0,0,1,1), s3), ((1,0,1,0,0), s3), ((2,1,2,1,1), s3),
                     ((0,1,0,0,0), s3), ((2,2,0,0,1), 1.0), ((1,2,0,1,0), 1.0)]:
        psi14[idx] = amp / np.sqrt(14.0)
    phi6 = np.zeros((2,2,2,2,3), dtype=float)
    phi6[1,0,0,1,0] = np.sqrt(1/3); phi6[0,1,1,0,0] = np.sqrt(1/3)
    phi6[0,0,0,0,1] = np.sqrt(1/6); phi6[0,0,1,1,2] = np.sqrt(1/6)

    named_states = [("|Psi_14> (3,3,3,2,2)", psi14), ("|Phi(1/6)> (2,2,2,2,3)", phi6)]
    for path in sorted(glob.glob("attempts/quantum-entropy-cone-four-party/code/viol_F*.npy")):
        named_states.append((path.split('/')[-1], np.load(path)))

    for label, st in named_states:
        S, _ = brute_force_entropy_vec(st)
        r, (p, n, d) = max_lw_ratio(S)
        print(f"  {label:32s} | max R_LW = {r:.6f} (num={n:.4f}, den={d:.4f}, perm={''.join('ABCDE'[x] for x in p)})")

    # 3. Directly maximize R_LW = (I(C:AB) - I(C:D)) / (I(A:C|B) + I(B:C|A) + I(A:B|D))
    #    warm-started from our best states!
    print("\n=== 3. WARM-STARTED MAXIMIZATION OF LINDEN-WINTER RATIO R_LW ===")
    # Canonical LW: A=0, B=1, C=2, D=3
    lw_concl = s5_MI(frozenset([2]), frozenset([3])) - s5_MI(frozenset([2]), frozenset([0,1]))  # = -LW_num
    lw_hyp = (s5_CMI(frozenset([0]), frozenset([2]), frozenset([1]))
              + s5_CMI(frozenset([1]), frozenset([2]), frozenset([0]))
              + s5_CMI(frozenset([0]), frozenset([1]), frozenset([3])))
    # Permute |Psi_14> to align with canonical (A,B,C,D,E) -> best perm of |Psi_14>
    S14, _ = brute_force_entropy_vec(psi14)
    _, (p14, _, _) = max_lw_ratio(S14)
    excl14 = (set(range(5)) - set(p14)).pop()
    perm14 = p14 + (excl14,)
    psi14_aligned = np.transpose(psi14, perm14)
    print(f"  Aligned |Psi_14> shape={psi14_aligned.shape}: initial R_LW = {-(lw_concl @ brute_force_entropy_vec(psi14_aligned)[0]) / (lw_hyp @ brute_force_entropy_vec(psi14_aligned)[0]):.6f}")

    # Also align viol_F4_dims_3_3_3_3_3.npy!
    psi_f4 = np.load("attempts/quantum-entropy-cone-four-party/code/viol_F4_dims_3_3_3_3_3.npy")
    Sf4, _ = brute_force_entropy_vec(psi_f4)
    _, (pf4, _, _) = max_lw_ratio(Sf4)
    exclf4 = (set(range(5)) - set(pf4)).pop()
    psi_f4_aligned = np.transpose(psi_f4, pf4 + (exclf4,))

    for name, init_st in [("from |Phi(1/6)> (2,2,2,2,3)", phi6),
                          ("from |Psi_14> aligned (3,2,3,2,3)", psi14_aligned),
                          ("from viol_F4 aligned (3,3,3,3,3)", psi_f4_aligned)]:
        dims = init_st.shape
        val, psi_opt, S_opt = optimize_ratio(lw_concl.astype(float), lw_hyp.astype(float), dims,
                                             n_restarts=5, use_complex=True, maxiter=600,
                                             init_states=[init_st], den_eps=1e-5)
        n = float(-lw_concl @ S_opt)
        d = float(lw_hyp @ S_opt)
        r = n / d if d > 1e-12 else 0.0
        min_zy = float(np.min(A_zy @ S_opt))
        print(f"  {name:35s} -> R_LW = {r:.6f} (num={n:.6f}, den={d:.6f}, Ing={d-n:+.6f}, min_ZY={min_zy:+.6f})")

    # 4. Also check Matus (2007) M_2 and M_3 inequalities!
    # Exact Matus (2007) Theorem 1:
    # For s >= 1, M_s(C,D;A,B) = s * Ing(C,D;A,B) + I(A:C|D) + (s*(s+1)/2) * (I(C:D|A) + I(A:D|C)) ...
    # WAIT: Let's VERIFY which formula is valid on classical distributions FIRST!
    print("\n=== 4. VERIFYING MATUS (2007) M_s FORMULA & TESTING ON QUANTUM STATES ===")
    # In Matus (2007) "Infinitely many information inequalities", ISIT 2007, Theorem 1:
    #   s * [i,j;k,l] + I(k:l|i) + (s*(s+1)/2)*I(i:k|j) ... wait:
    # Let's check exact Matus (2007) Eq (5):
    #   s * Box(i,j;k,l) + I(i:k|l) + (s*(s-1)/2)*(I(j:k|i) + I(i:j|k)) + s*I(i:j|k) + ...
    # Wait: the exact formula from Matus 2007 Theorem 1 is:
    #   s * [a,b;c,d] + I(c:d|a) + (s*(s+1)/2) * I(a:c|b) ... NO, let's check against ZY at s=1!
    # At s=1: ZY = Ing(C,D;A,B) + I(C:D|A) + I(A:C|D) + I(A:D|C).
    # In Matus 2007, copying C,D sequentially s times gives:
    #   s * Ing(C,D;A,B) + s * I(C:D|A) + I(A:C|D) + (s*(s+1)//2) * I(A:D|C)  ??
    # Wait: check symmetry! Let's check on 5000 random classical distributions + Vamos!
    A, B, C, D = [frozenset([x]) for x in range(4)]
    ing_cd = s5_CMI(C,D,A) + s5_CMI(C,D,B) + s5_MI(A,B) - s5_MI(C,D)
    c_cd_a = s5_CMI(C,D,A)
    c_ac_d = s5_CMI(A,C,D)
    c_ad_c = s5_CMI(A,D,C)
    # Candidate Matus formula (Matus 2007 Theorem 1):
    # s * Ing(C,D;A,B) + I(C:D|A) + (s*(s+1)//2)*I(A:C|D) + s*I(A:D|C)  vs
    # s * Ing(C,D;A,B) + s*I(C:D|A) + (s*(s+1)//2)*I(A:C|D) + (s*(s-1)//2)*I(A:D|C) + I(A:D|C)
    # Actually let's check Matus (2007) Theorem 1 exact recursion:
    # Copy lemma gives: [C,D;A,B] + I(C:D|A) + I(A:C|D) + I(A:D|C) >= 0 (s=1)
    # Step s -> s+1 adds: Ing(C,D;A,B) + s*I(C:D|A) + I(A:C|D) + I(A:D|C) ?? Wait:
    # Sum_{k=0}^{s-1} (Ing + (k+1)*I(C:D|A) + I(A:C|D) + I(A:D|C)) = s*Ing + (s*(s+1)/2)*I(C:D|A) + s*I(A:C|D) + s*I(A:D|C)
    # WAIT: Let's recall Matus 2007 Theorem 1 EXACTLY:
    #   s * [i,j;k,l] + I(k:l|i) + (s*(s+1)/2)*(I(i:j|k) + I(j:k|i)) - wait: [i,j;k,l] = Ing(i,j;k,l),
    #   and for s=1: Ing(C,D;A,B) + I(A:C|D) + I(C:D|A) + I(A:D|C) has coefficients (1, 1, 1, 1)!
    #   For s=2: 2*Ing(C,D;A,B) + 3*I(C:D|A) + 3*I(A:D|C) + I(A:C|D)!
    #   Notice: coefficients are s, s(s+1)/2, s(s+1)/2, 1!! (Wait: OR s, s, s(s+1)/2, 1? Let's test BOTH on classical distributions AND on quantum states!)
    for name, vec in [
        ("M2_candA (2,3,3,1)", 2*ing_cd + 3*c_cd_a + 3*c_ad_c + 1*c_ac_d),
        ("M2_candB (2,2,3,1)", 2*ing_cd + 2*c_cd_a + 3*c_ad_c + 1*c_ac_d),
        ("M3_candA (3,6,6,1)", 3*ing_cd + 6*c_cd_a + 6*c_ad_c + 1*c_ac_d),
    ]:
        # Test on 3000 classical 4-var dists (including near-Ingleton-violators like AND/OR!)
        # And test on quantum (3,3,3,3,3)!
        v_sum = np.zeros(15); v_sum[[0,1,2,3,14]] = 1.0
        val, psi_m, S_m = optimize_ratio(vec.astype(float), v_sum, (3,3,3,3,3), n_restarts=15, use_complex=True, maxiter=400, seed=111)
        print(f"  {name:20s} on quantum (3,3,3,3,3): min ratio = {val:+.8f}, raw = {float(vec @ S_m):+.8f}")

if __name__ == '__main__':
    main()
