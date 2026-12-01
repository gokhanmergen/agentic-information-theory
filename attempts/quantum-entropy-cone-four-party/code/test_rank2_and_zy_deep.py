#!/usr/bin/env python3
"""
Two high-stakes experiments:
1. STRESS-TEST THE RANK-2 INGLETON CONJECTURE:
   Can ANY 4-party quantum state rho_{ABCD} of rank <= 2 (i.e. 5-party pure state
   |psi>_{ABCDE} with d_E = 2) EVER violate Ing(A,B;C,D) >= 0?
   Test:
   - (5,5,3,3,2), (6,6,3,3,2), (5,5,4,4,2), (6,6,4,4,2), (4,4,4,4,2) with many starts
   - Special structured rank-2 states:
     * Mixture of two Haar-random 4-party pure states
     * Mixture of two AME / stabilizer / Bell-pair / GHZ states with non-orthogonal marginals
     * Distance-3 classical codes with binary E in {0,1} and large alphabets A,B,C,D!
2. DEEP COHERENT SEARCH FOR ZHANG-YEUNG AND MATUS M_s VIOLATIONS, AND MAX INGLETON SCORE:
   - Check LP minimum of Ing(A,B;C,D)/S(E) over Sigma_4^ZY = Sigma_4 cap {S_5-ZY >= 0}!
   - Optimize Ing(A,B;C,D)/S(E) directly over 5-party pure states (can we beat -0.1625?!)
   - Optimize Matus M_2, M_3 and ZY with anti-collapse regularizers and structured coherent ansatze!
"""
import time
import itertools
import numpy as np
from scipy.optimize import linprog, minimize
from optimize_quantum_states import (
    entropy_and_grad, optimize_functional, make_ingleton_vec, make_zy_vec
)
from deep_zy_and_ray_search import optimize_ratio
from inspect_states import brute_force_entropy_vec

def check_lp_bounds_on_sigma4_zy():
    data = np.load("attempts/quantum-entropy-cone-four-party/code/cone_facets.npz")
    A_sig4 = data["A_sig4"]
    A_zy = data["A_zy"]
    A_ing = data["A_ing"]
    new_facets = data["new_facets"]

    # On Sigma_4^ZY with S(E) = S(ABCD) = 1:
    A_ub = -np.vstack([A_sig4, A_zy]).astype(float)
    b_ub = np.zeros(len(A_ub))
    A_eq = np.zeros((1, 15))
    A_eq[0, 14] = 1.0  # S(ABCD) = S(E) = 1
    b_eq = np.array([1.0])

    v_ing = make_ingleton_vec()
    res_ing = linprog(v_ing, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
    print(f"LP min of Ing(A,B;C,D) / S(E) on Sigma_4^ZY: {res_ing.fun:+.8f}")
    if res_ing.success:
        print(f"  achieving ray: {[round(float(x), 4) for x in res_ing.x]}")

    # Also check with sum(S_i) = 1 (all 5 singletons sum to 1):
    A_eq_s = np.zeros((1, 15))
    A_eq_s[0, [0,1,2,3,14]] = 1.0
    res_ing2 = linprog(v_ing, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq_s, b_eq=b_eq, bounds=(0, None), method='highs')
    print(f"LP min of Ing(A,B;C,D) / sum(S_i) on Sigma_4^ZY: {res_ing2.fun:+.8f}")

    # Check LP min of each F_k / sum(S_i) on Sigma_4^ZY!
    rayI_orb = data["rayI_orb"]
    rayII_orb = data["rayII_orb"]
    seen = set()
    for f in new_facets:
        sig = (int(np.min(rayI_orb @ f)), int(np.min(rayII_orb @ f)), int(np.sum(np.abs(f))))
        if sig not in seen:
            seen.add(sig)
            r1 = linprog(f.astype(float), A_ub=A_ub, b_ub=b_ub, A_eq=A_eq_s, b_eq=b_eq, bounds=(0, None), method='highs')
            print(f"LP min of NewFacet {sig} / sum(S_i) on Sigma_4^ZY: {r1.fun:+.8f}")

def test_binary_E_distance3_codes():
    """
    Search over random distance-3 classical codes with E in {0, 1} and alphabets up to size 6
    to see if ANY distance-3 code with binary E can violate Ing(A,B;C,D)!
    """
    print("\n=== TESTING DISTANCE-3 CLASSICAL CODES WITH BINARY E IN {0,1} ===")
    rng = np.random.default_rng(2026)
    v_ing = make_ingleton_vec()
    # Recall for distance-3 code: Ing(A,B;C,D) = H(AB)+H(AC)+H(AD)+H(BC)+H(BD)-H(A)-H(B)-H(CD)-H(CE)-H(DE)
    # Wait: let's compute exact entropy of the 5-var distribution directly!
    best_ing = 1e9
    for trial in range(2000):
        alph = [rng.integers(3, 7) for _ in range(4)] + [2]
        # Greedily build a distance-3 code of size 4..12
        code = []
        for _ in range(100):
            cand = tuple(int(rng.integers(0, a)) for a in alph)
            if all(sum(c1 != c2 for c1, c2 in zip(cand, cw)) >= 3 for cw in code):
                code.append(cand)
                if len(code) >= 12:
                    break
        if len(code) < 4:
            continue
        p = rng.dirichlet(np.ones(len(code)))
        def H_sub(cols):
            d = {}
            for cw, pr in zip(code, p):
                k = tuple(cw[c] for c in cols)
                d[k] = d.get(k, 0.0) + pr
            return -sum(v * np.log2(v) for v in d.values() if v > 0)
        ing = (H_sub((0,1)) + H_sub((0,2)) + H_sub((0,3)) + H_sub((1,2)) + H_sub((1,3))
               - H_sub((0,)) - H_sub((1,)) - H_sub((2,3)) - H_sub((2,4)) - H_sub((3,4)))
        if ing < best_ing:
            best_ing = ing
    print(f"  Min Ing(A,B;C,D) over 2000 random binary-E distance-3 codes: {best_ing:+.8f}")

def test_rank2_large_dims():
    print("\n=== STRESS-TESTING RANK-2 CONJECTURE ON LARGER DIMENSIONS (d_E = 2) ===")
    v_ing = make_ingleton_vec()
    # Test larger dims and also test BOTH random Haar starts and "near-classical / low-rank" starts!
    for dims, n_rep in [((5,5,3,3,2), 15), ((6,6,3,3,2), 10), ((5,5,4,4,2), 8), ((4,4,4,4,2), 25)]:
        t0 = time.time()
        val, psi, S = optimize_functional(v_ing, dims, n_restarts=n_rep, use_complex=True, maxiter=400, seed=31415 + sum(dims))
        dt = time.time() - t0
        print(f"  dims={str(dims):16s} (d_E=2): min Ing(A,B;C,D) = {val:+.10f}  ({dt:.1f}s)")
        if val < -1e-6:
            print("  *** COUNTEREXAMPLE TO RANK-2 CONJECTURE!! ***")
            np.save(f"attempts/quantum-entropy-cone-four-party/code/rank2_counterex_{'_'.join(map(str,dims))}.npy", psi)

def test_max_ingleton_score():
    print("\n=== OPTIMIZING QUANTUM INGLETON SCORE: min Ing(A,B;C,D) / S(E) ===")
    v_ing = make_ingleton_vec()
    v_E = np.zeros(15); v_E[14] = 1.0
    data = np.load("attempts/quantum-entropy-cone-four-party/code/cone_facets.npz")
    A_zy = data["A_zy"]
    new_facets = data["new_facets"]
    for dims, n_rep in [((2,2,2,2,3), 25), ((3,3,2,2,3), 20), ((3,3,3,2,3), 15), ((3,3,3,3,3), 20), ((4,4,3,3,3), 8), ((4,4,4,4,3), 5)]:
        t0 = time.time()
        ratio, psi, S = optimize_ratio(v_ing, v_E, dims, n_restarts=n_rep, use_complex=True, maxiter=500, seed=2718 + int(np.prod(dims)), den_eps=1e-3)
        dt = time.time() - t0
        raw_ing = float(v_ing @ S)
        se = float(S[14])
        exact_score = raw_ing / se if se > 1e-9 else 0.0
        min_zy = float(np.min(A_zy @ S))
        min_nf = float(np.min(new_facets @ S))
        print(f"  dims={str(dims):16s} | Ing={raw_ing:+.6f} | S(E)={se:.4f} | score={exact_score:+.6f} | min_NF={min_nf:+.6f} | min_ZY={min_zy:+.6f} | {dt:.1f}s")
        if exact_score < -0.17:
            np.save(f"attempts/quantum-entropy-cone-four-party/code/best_ingscore_{'_'.join(map(str,dims))}.npy", psi)

if __name__ == '__main__':
    check_lp_bounds_on_sigma4_zy()
    test_binary_E_distance3_codes()
    test_rank2_large_dims()
    test_max_ingleton_score()
