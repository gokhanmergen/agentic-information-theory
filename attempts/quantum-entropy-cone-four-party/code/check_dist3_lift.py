#!/usr/bin/env python3
"""
Test the Distance-3 Classical-to-Quantum Lift!
If p(A,B,C,D,E) is a 5-variable classical distribution supported on a code S with
minimum Hamming distance >= 3, then:
  |Psi_p> = sum_{x in S} sqrt(p(x)) |x_A x_B x_C x_D x_E>
has exact 5-party pure quantum entropy vector:
  S(i) = H_p(i), S(ij) = H_p(ij), S(ijk) = H_p(lm), S(ijkl) = H_p(m).
Here we:
1. Check via LP over the 5-variable classical Shannon cone Gamma_5 intersected with
   {H(T) = H(ABCDE) for all |T| >= 3} whether:
   - Ingleton can be negative (YES! We already found |Psi_14> with -log2(8/7)!)
   - F_1, F_2, F_3, F_4 can be negative (and what their LP minima are!)
   - Zhang-Yeung (ZY) can be negative on D_3(Gamma_5)!!
   - Ray I or Ray II lie in D_3(Gamma_5)!!
2. Also check the exact algebraic proof of |Psi_14>'s violation of F_3 and Ingleton!
"""
import itertools
import numpy as np
from scipy.optimize import linprog
from analyze_sigma4 import SUBSETS, IDX
from check_cones_and_zy import U5

# All 31 nonempty subsets of {0,1,2,3,4}
SUBS5 = [frozenset(s) for k in range(1, 6) for s in itertools.combinations(range(5), k)]
IDX5 = {s: i for i, s in enumerate(SUBS5)}

def vec5(s):
    v = np.zeros(31)
    if len(s) > 0:
        v[IDX5[frozenset(s)]] = 1.0
    return v

def build_gamma5_d3():
    """Build A_ub, b_ub, A_eq, b_eq for D_3(Gamma_5): Gamma_5 with H(T)=H(U5) for |T|>=3."""
    ineqs = []
    # Elementary Shannon inequalities for 5 vars:
    # 1) Monotonicity: H(U5) - H(U5 \ {i}) >= 0 (5) -> actually automatic once H(|T|>=3)=H(U5)
    # 2) Submodularity (elemental SSA): H(i|S) - H(i|S u j) >= 0, i.e., H(S u i) + H(S u j) - H(S) - H(S u i u j) >= 0
    for i, j in itertools.combinations(range(5), 2):
        rest = [k for k in range(5) if k not in (i, j)]
        for r in range(len(rest) + 1):
            for S in itertools.combinations(rest, r):
                S = frozenset(S)
                v = vec5(S | {i}) + vec5(S | {j}) - vec5(S) - vec5(S | {i, j})
                ineqs.append(-v)  # for A_ub x <= 0
    for i in range(5):
        # H(U5) - H(U5 \ {i}) >= 0
        v = vec5(U5) - vec5(U5 - {i})
        ineqs.append(-v)
    A_ub = np.array(ineqs)
    b_ub = np.zeros(len(ineqs))

    # Equality constraints: H(T) = H(U5) for all |T| >= 3
    eqs = []
    for s in SUBS5:
        if 3 <= len(s) <= 4:
            eqs.append(vec5(s) - vec5(U5))
    # Normalization: H(U5) = 1
    eqs.append(vec5(U5))
    A_eq = np.array(eqs)
    b_eq = np.zeros(len(eqs))
    b_eq[-1] = 1.0
    return A_ub, b_ub, A_eq, b_eq

def lift_functional_15_to_31(f15):
    """Map a functional f15 in R^15 (on S_vec) to R^31 (on H_p in D_3) via S(T)=H(T) for |T|<=2, S(T)=H(T^c) for |T|>=3."""
    f31 = np.zeros(31)
    for k, s in enumerate(SUBSETS):
        t = s if len(s) <= 2 else (U5 - s)
        f31[IDX5[t]] += f15[k]
    return f31

def main():
    A_ub, b_ub, A_eq, b_eq = build_gamma5_d3()
    data = np.load("attempts/quantum-entropy-cone-four-party/code/cone_facets.npz")
    A_sig4 = data["A_sig4"]
    A_ing = data["A_ing"]
    A_zy = data["A_zy"]
    new_facets = data["new_facets"]

    # Check if every point in D_3(Gamma_5) automatically satisfies Sigma_4!
    # Wait: for |Psi_p>, S(rho) MUST satisfy Sigma_4! Does D_3(Gamma_5) satisfy Sigma_4?
    min_sw = 1e9
    for row in A_sig4:
        c = lift_functional_15_to_31(row)
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
        min_sw = min(min_sw, res.fun)
    print(f"Min of SSA/WM on D_3(Gamma_5) (with H_tot=1): {min_sw:+.8f}")

    # Min of Ingleton on D_3(Gamma_5)
    c_ing = lift_functional_15_to_31(A_ing[0])
    res_ing = linprog(c_ing, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
    print(f"Min of Ingleton on D_3(Gamma_5) (H_tot=1):    {res_ing.fun:+.8f}")

    # Min of ZHANG-YEUNG on D_3(Gamma_5)!!
    c_zy = lift_functional_15_to_31(A_zy[0])
    res_zy = linprog(c_zy, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
    print(f"Min of ZHANG-YEUNG on D_3(Gamma_5) (H_tot=1): {res_zy.fun:+.8f}")
    if res_zy.fun < -1e-6:
        print("  *** WHOA!! ZY IS NEGATIVE ON D_3(Gamma_5)!! ***")
        H = res_zy.x
        print("  Achieving H in D_3(Gamma_5):")
        for s in SUBS5:
            if len(s) <= 2:
                print(f"    H({''.join('ABCDE'[i] for i in sorted(s))}) = {H[IDX5[s]]:.6f}")

    # Min of the 4 separating facets F_1, F_2, F_3, F_4 on D_3(Gamma_5)!
    # Pick one representative from each of the 4 classes!
    # Quick cluster by min on Ray I, Ray II
    rayI_orb = data["rayI_orb"]
    rayII_orb = data["rayII_orb"]
    seen = set()
    for f in new_facets:
        sig = (int(np.min(rayI_orb @ f)), int(np.min(rayII_orb @ f)), int(np.sum(np.abs(f))))
        if sig not in seen:
            seen.add(sig)
            c = lift_functional_15_to_31(f)
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
            print(f"Min of NewFacet {sig} on D_3(Gamma_5) (H_tot=1): {res.fun:+.8f}")

if __name__ == '__main__':
    main()
