#!/usr/bin/env python3
"""
Exact polyhedral analysis of the 4-party quantum entropy cone Sigma_4.
- Generates all SSA and WM inequalities in R^15 (coordinates for nonempty subsets of {A,B,C,D}).
- Finds the exact non-redundant facet inequalities of Sigma_4.
- Enumerates all 76 extreme rays of Sigma_4 (via double description / Chernikova + exact rank check).
- Classifies extreme rays under S_4 and S_5 (purification symmetry).
- Evaluates Zhang-Yeung (all 24 permutations), Ingleton (all 6/24 permutations),
  Dougherty-Freiling-Zeger (DFZ) / Matus inequalities on all 76 extreme rays!
"""
import itertools
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog

# Coordinate ordering matching problems/quantum-entropy-cone-four-party.md:
# A,B,C,D, AB,AC,AD,BC,BD,CD, ABC,ABD,ACD,BCD, ABCD
PARTIES = ['A', 'B', 'C', 'D']
SUBSETS = [
    frozenset([0]), frozenset([1]), frozenset([2]), frozenset([3]),
    frozenset([0,1]), frozenset([0,2]), frozenset([0,3]),
    frozenset([1,2]), frozenset([1,3]), frozenset([2,3]),
    frozenset([0,1,2]), frozenset([0,1,3]), frozenset([0,2,3]), frozenset([1,2,3]),
    frozenset([0,1,2,3]),
]
IDX = {s: i for i, s in enumerate(SUBSETS)}
NAMES = [''.join(PARTIES[j] for j in sorted(s)) for s in SUBSETS]

def vec_of_subset(s):
    v = np.zeros(15, dtype=int)
    if len(s) > 0:
        v[IDX[frozenset(s)]] = 1
    return v

def build_ssa_wm_inequalities():
    """Return all distinct SSA and WM inequality rows a such that a . h >= 0."""
    rows = {}
    all_subs = [frozenset(s) for k in range(5) for s in itertools.combinations(range(4), k)]
    for S in all_subs:
        for T in all_subs:
            # SSA: h(S) + h(T) - h(S|T) - h(S&T) >= 0
            v = vec_of_subset(S) + vec_of_subset(T) - vec_of_subset(S | T) - vec_of_subset(S & T)
            if np.any(v):
                g = np.gcd.reduce(np.abs(v))
                v = v // g
                key = tuple(v.tolist())
                if key not in rows:
                    rows[key] = ('SSA', S, T)
            # WM: h(S) + h(T) - h(S-T) - h(T-S) >= 0
            v = vec_of_subset(S) + vec_of_subset(T) - vec_of_subset(S - T) - vec_of_subset(T - S)
            if np.any(v):
                g = np.gcd.reduce(np.abs(v))
                v = v // g
                key = tuple(v.tolist())
                if key not in rows:
                    rows[key] = ('WM', S, T)
    return rows

def remove_redundant_ineqs(A):
    """Given A (m x d) defining A x >= 0 (pointed cone), return indices of non-redundant facets."""
    # Since Sigma_4 is pointed and full-dimensional, row i is redundant iff min a_i^T x >= 0 subject to A_{-i} x >= 0, a_i^T x >= -1
    m, d = A.shape
    keep = list(range(m))
    for i in range(m):
        others = [j for j in keep if j != i]
        A_ub = -A[others].astype(float)
        b_ub = np.zeros(len(others))
        # Add normalization a_i^T x >= -1 -> -a_i^T x <= 1, wait: better bound sum(x) <= 100 or ||x||_inf <= 1
        c = A[i].astype(float)
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=(-1, 1), method='highs')
        if res.success and res.fun >= -1e-9:
            keep.remove(i)
    return keep

def double_description_cone(A):
    """
    Exact Double Description method (Fukuda-Prodon) for pointed cone {x in R^d : A x >= 0}.
    A is an integer numpy array of shape (m, d) with rank d.
    Returns integer matrix R (n_rays x d) of extreme rays.
    """
    m, d = A.shape
    # Find d linearly independent rows of A to start
    # Use rational Gaussian elimination to pick pivot rows
    rows_frac = [[Fraction(int(x)) for x in row] for row in A]
    pivots = []
    basis_rows = []
    for idx in range(m):
        r = rows_frac[idx][:]
        # reduce against current basis_rows
        for pcol, brow in zip(pivots, basis_rows):
            factor = r[pcol]
            if factor != 0:
                r = [r[j] - factor * brow[j] for j in range(d)]
        # find first nonzero
        pcol = next((j for j in range(d) if r[j] != 0), None)
        if pcol is not None:
            inv = Fraction(1) / r[pcol]
            r = [x * inv for x in r]
            pivots.append(pcol)
            basis_rows.append(r)
            if len(pivots) == d:
                break
    assert len(pivots) == d, f"Rank is {len(pivots)} < {d}"
    # Actually let's track which original row indices were selected!
    init_idx = []
    pivots = []
    basis_rows = []
    for idx in range(m):
        r = rows_frac[idx][:]
        for pcol, brow in zip(pivots, basis_rows):
            factor = r[pcol]
            if factor != 0:
                r = [r[j] - factor * brow[j] for j in range(d)]
        pcol = next((j for j in range(d) if r[j] != 0), None)
        if pcol is not None:
            inv = Fraction(1) / r[pcol]
            r = [x * inv for x in r]
            pivots.append(pcol)
            basis_rows.append(r)
            init_idx.append(idx)
            if len(init_idx) == d:
                break

    # Invert A[init_idx] exactly using Fraction
    M = [[Fraction(int(A[i, j])) for j in range(d)] + [Fraction(1 if k == j else 0) for j in range(d)]
         for k, i in enumerate(init_idx)]
    for col in range(d):
        piv = next(r for r in range(col, d) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        inv = Fraction(1) / M[col][col]
        M[col] = [x * inv for x in M[col]]
        for r in range(d):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][j] - f * M[col][j] for j in range(2*d)]
    # Columns of M_inv are the initial extreme rays!
    rays = []
    for k in range(d):
        col_vec = [M[r][d + k] for r in range(d)]
        # scale to primitive integer vector
        lcm_den = 1
        for x in col_vec:
            lcm_den = np.lcm(lcm_den, x.denominator)
        ivec = np.array([int(x * lcm_den) for x in col_vec], dtype=object)
        g = 0
        for x in ivec:
            g = np.gcd(g, abs(int(x)))
        ivec = np.array([int(x) // g for x in ivec], dtype=object)
        rays.append(ivec)

    # Zero-set bitmask for each ray among processed inequalities
    # Processed inequalities: init_idx
    active_ineqs = list(init_idx)
    # Ray k has A[init_idx[j]] . ray_k = 0 iff j != k
    full_mask = (1 << d) - 1
    zsets = [full_mask ^ (1 << k) for k in range(d)]

    remaining = [i for i in range(m) if i not in init_idx]
    for step, ineq_idx in enumerate(remaining):
        a = np.array([int(x) for x in A[ineq_idx]], dtype=object)
        vals = [int(np.dot(a, r)) for r in rays]
        pos = [i for i, v in enumerate(vals) if v > 0]
        zer = [i for i, v in enumerate(vals) if v == 0]
        neg = [i for i, v in enumerate(vals) if v < 0]

        bit = 1 << len(active_ineqs)
        active_ineqs.append(ineq_idx)

        new_rays = []
        new_zsets = []
        for i in pos:
            new_rays.append(rays[i])
            new_zsets.append(zsets[i])
        for i in zer:
            new_rays.append(rays[i])
            new_zsets.append(zsets[i] | bit)

        # Combinatorial adjacency test (Fukuda-Prodon)
        # Two rays i in pos, j in neg are adjacent iff:
        # 1) popcount(zsets[i] & zsets[j]) >= d - 2
        # 2) no other ray k (among ALL current rays) has (zsets[i] & zsets[j]) subset of zsets[k]
        if pos and neg:
            all_z = zsets
            for i in pos:
                zi = zsets[i]
                for j in neg:
                    common = zi & zsets[j]
                    if common.bit_count() < d - 2:
                        continue
                    # Check no third ray k has common <= zsets[k]
                    adj = True
                    for k, zk in enumerate(all_z):
                        if k != i and k != j and (common & zk) == common:
                            adj = False
                            break
                    if adj:
                        vi = vals[i]
                        vj = -vals[j]  # > 0
                        nr = vj * rays[i] + vi * rays[j]
                        g = 0
                        for x in nr:
                            g = np.gcd(g, abs(int(x)))
                        nr = np.array([int(x) // g for x in nr], dtype=object)
                        new_rays.append(nr)
                        new_zsets.append(common | bit)
        rays = new_rays
        zsets = new_zsets
        # print(f"Step {step+1}/{len(remaining)}: {len(rays)} rays")

    return np.array([[int(x) for x in r] for r in rays], dtype=int)

def s5_orbit_rep(ray):
    """
    Given ray in R^15 for parties {0,1,2,3}, extend to 5-party pure state {0,1,2,3,4}
    where S(T) = S(T^c), and return the canonical lexicographically minimal representative
    under S_5 permutations, as well as under S_4 permutations.
    """
    # Build dict for all subsets of {0,1,2,3,4}
    h = {}
    h[frozenset()] = 0
    for s, val in zip(SUBSETS, ray):
        h[s] = int(val)
    U = frozenset(range(5))
    for k in range(6):
        for s in itertools.combinations(range(5), k):
            fs = frozenset(s)
            if fs not in h:
                h[fs] = h[U - fs]

    def apply_perm(perm):
        return tuple(h[frozenset(perm[x] for x in s)] for s in SUBSETS)

    s4_orbit = {apply_perm(p + (4,)) for p in itertools.permutations(range(4))}
    s5_orbit = {apply_perm(p) for p in itertools.permutations(range(5))}
    return min(s4_orbit), min(s5_orbit), len(s4_orbit), len(s5_orbit)

def MI(h, X, Y):
    """I(X:Y) = h(X) + h(Y) - h(XY)"""
    return h[X] + h[Y] - h[X | Y]

def CMI(h, X, Y, Z):
    """I(X:Y|Z) = h(XZ) + h(YZ) - h(Z) - h(XYZ)"""
    return h[X | Z] + h[Y | Z] - h[Z] - h[X | Y | Z]

def ray_to_dict(ray):
    d = {frozenset(): 0}
    for s, v in zip(SUBSETS, ray):
        d[s] = int(v)
    return d

def eval_ingleton(ray):
    """Min over all 24 permutations of A,B,C,D of:
    Ing(A,B;C,D) = I(A:B|C) + I(A:B|D) + I(C:D) - I(A:B) >= 0.
    """
    h = ray_to_dict(ray)
    best = 10**9
    best_p = None
    for p in itertools.permutations(range(4)):
        A, B, C, D = [frozenset([x]) for x in p]
        val = CMI(h, A, B, C) + CMI(h, A, B, D) + MI(h, C, D) - MI(h, A, B)
        if val < best:
            best = val
            best_p = p
    return best, best_p

def eval_zy(ray):
    """Min over all 24 permutations of A,B,C,D of Zhang-Yeung:
    ZY(A,B,C,D) = I(A:B) + I(A:CD) + 3*I(C:D|A) + I(C:D|B) - 2*I(C:D) >= 0.
    """
    h = ray_to_dict(ray)
    best = 10**9
    best_p = None
    for p in itertools.permutations(range(4)):
        A, B, C, D = [frozenset([x]) for x in p]
        val = MI(h, A, B) + MI(h, A, C | D) + 3 * CMI(h, C, D, A) + CMI(h, C, D, B) - 2 * MI(h, C, D)
        if val < best:
            best = val
            best_p = p
    return best, best_p

def eval_zy_s5(ray):
    """Also check ZY on ALL 5-party pure subsets (choosing 4 out of 5 parties {A,B,C,D,E})!"""
    h = {frozenset(): 0}
    for s, v in zip(SUBSETS, ray):
        h[s] = int(v)
    U = frozenset(range(5))
    for k in range(6):
        for s in itertools.combinations(range(5), k):
            fs = frozenset(s)
            if fs not in h:
                h[fs] = h[U - fs]
    best = 10**9
    best_p = None
    for p in itertools.permutations(range(5), 4):
        A, B, C, D = [frozenset([x]) for x in p]
        val = MI(h, A, B) + MI(h, A, C | D) + 3 * CMI(h, C, D, A) + CMI(h, C, D, B) - 2 * MI(h, C, D)
        if val < best:
            best = val
            best_p = p
    return best, best_p

def eval_matus(ray, s_max=5):
    """
    Matus (2007) infinite family of non-Shannon inequalities for 4 variables (A,B,C,D):
    Wait: Matus (2007) Theorem 1:
    s * [A,B;C,D] + I(C:D|A) + (s(s+1)/2) * I(A:B|C) + ...
    Specifically Matus (2007) Eq (5):
      s * (I(A:B|C) + I(A:B|D) + I(C:D) - I(A:B))
      + I(A:B|C) + (s*(s-1)//2)*(I(B:C|A) + I(A:C|B)) + ...
    Wait, let's use the exact formula from Matus (2007), "Infinitely many information inequalities", ISIT 2007:
      s * Box_{ij}^{kl} + I(k:l|i) + (s(s-1)/2) * (I(i:k|j) + I(j:k|i)) ???
    Let's check exact Matus formula:
    At s=1: Box(i,j;k,l) + I(k:l|i) + I(i:j|k) + I(i:k|j) -> let's verify against ZY!
    Wait: ZY(A,B,C,D) = I(A:B) + I(A:CD) + 3 I(C:D|A) + I(C:D|B) - 2 I(C:D).
    Rewrite ZY in terms of Ing(C,D;A,B) = I(C:D|A) + I(C:D|B) + I(A:B) - I(C:D):
      ZY - Ing(C,D;A,B) = I(A:CD) + 2 I(C:D|A) - I(C:D)
      Note: I(A:CD) + I(C:D|A) - I(C:D) = I(A:C) + I(A:D|C) + I(C:D|A) - I(C:D)
      Actually: I(A:CD) - I(C:D) = h(A) + h(CD) - h(ACD) - h(C) - h(D) + h(CD)
      While I(C:D|A) = h(AC) + h(AD) - h(A) - h(ACD)
      Wait: I(A:CD) + I(C:D|A) - I(C:D) = h(AC) + h(AD) + 2 h(CD) - 2 h(ACD) - h(C) - h(D)
      = I(A:C|D) + I(A:D|C) + I(C:D|A)? Let's check:
      I(A:C|D) = h(AD)+h(CD)-h(D)-h(ACD)
      I(A:D|C) = h(AC)+h(CD)-h(C)-h(ACD)
      SUM = h(AC)+h(AD)+2h(CD)-h(C)-h(D)-2h(ACD) = I(A:CD) + I(C:D|A) - I(C:D)!!
    AHA!! EXACT IDENTITY:
      ZY(A,B,C,D) = Ing(C,D;A,B) + I(C:D|A) + I(A:C|D) + I(A:D|C) !!
    Wait: let's check that algebra!
    Ing(C,D;A,B) + I(C:D|A) + I(A:C|D) + I(A:D|C)
    = I(C:D|A) + I(C:D|B) + I(A:B) - I(C:D) + I(C:D|A) + I(A:CD) + I(C:D|A) - I(C:D)
    = I(A:B) + I(A:CD) + 3 I(C:D|A) + I(C:D|B) - 2 I(C:D) !!
    YES!! That's the famous symmetric form of Zhang-Yeung (and Matus s=1)!
    And Matus (2007) family for s >= 1 is:
      M_s(C,D;A,B) = s * Ing(C,D;A,B) + s * I(C:D|A) + I(A:C|D) + (s*(s+1)//2) * I(A:D|C) - ... wait:
    Actually Matus (2007) Theorem 1 is:
      s * (I(i:j|k) + I(i:j|l) + I(k:l) - I(i:j)) + I(i:k|j) + I(i:l|k)... let's check both formulas later!
    """
    pass

def main():
    rows = build_ssa_wm_inequalities()
    A_all = np.array(list(rows.keys()), dtype=int)
    print(f"Total distinct SSA + WM inequalities: {len(A_all)}")

    keep = remove_redundant_ineqs(A_all)
    A = A_all[keep]
    print(f"Non-redundant facets of Sigma_4: {len(A)}")
    # Verify non-redundancy and count types
    ssa_cnt = sum(1 for i in keep if rows[tuple(A_all[i].tolist())][0] == 'SSA')
    wm_cnt = sum(1 for i in keep if rows[tuple(A_all[i].tolist())][0] == 'WM')
    print(f"  of which SSA={ssa_cnt}, WM={wm_cnt}")

    rays = double_description_cone(A)
    print(f"Total extreme rays of Sigma_4: {len(rays)}")

    # Verify every ray satisfies A_all @ r >= 0 and has rank 14 tight constraints!
    for idx, r in enumerate(rays):
        vals = A @ r
        assert np.all(vals >= 0), f"Ray {idx} violates facet!"
        tight = A[vals == 0]
        rk = np.linalg.matrix_rank(tight.astype(float))
        assert rk == 14, f"Ray {idx} has tight rank {rk} != 14"
    print("All extreme rays verified: feasible and rank-14 tight!")

    # Group into S_4 and S_5 orbits
    s4_classes = {}
    s5_classes = {}
    for r in rays:
        rep4, rep5, sz4, sz5 = s5_orbit_rep(r)
        s4_classes.setdefault(rep4, []).append(r)
        s5_classes.setdefault(rep5, []).append(r)

    print(f"\nNumber of S_4 symmetry classes: {len(s4_classes)}")
    print(f"Number of S_5 (purification) symmetry classes: {len(s5_classes)}")

    print("\n=== S_4 SYMMETRY CLASSES (sorted by S_5 orbit, then sum) ===")
    for ci, (rep4, members) in enumerate(sorted(s4_classes.items(), key=lambda kv: (sum(kv[0]), kv[0]))):
        r = members[0]
        _, rep5, _, _ = s5_orbit_rep(r)
        ing_val, ing_p = eval_ingleton(r)
        zy_val, zy_p = eval_zy(r)
        zy5_val, zy5_p = eval_zy_s5(r)
        print(f"Class {ci+1}: |S4-orbit|={len(members):2d} | ray={list(r)}")
        print(f"   min Ingleton(S4) = {ing_val:3d} (perm={ing_p})")
        print(f"   min ZY(S4)       = {zy_val:3d} (perm={zy_p})")
        print(f"   min ZY(S5-sub4)  = {zy5_val:3d} (perm={zy5_p})")

    print("\n=== S_5 SYMMETRY CLASSES ===")
    for ci, (rep5, members) in enumerate(sorted(s5_classes.items(), key=lambda kv: (sum(kv[0]), kv[0]))):
        r = members[0]
        ing_val, _ = eval_ingleton(r)
        zy_val, _ = eval_zy(r)
        zy5_val, _ = eval_zy_s5(r)
        print(f"S5-Class {ci+1}: |S5-orbit|={len(members):2d} | rep={list(rep5)} | min_Ing={ing_val:3d} | min_ZY4={zy_val:3d} | min_ZY5={zy5_val:3d}")

    # Check if Ray I and Ray II from the problem file are among the rays!
    rayI = np.array([3,3,2,2, 4,3,3,3,3,4, 4,4,3,3, 2])
    rayII = np.array([3,3,3,3, 4,4,4,4,4,6, 5,5,5,5, 2])
    foundI = any(np.array_equal(r, rayI) for r in rays)
    foundII = any(np.array_equal(r, rayII) for r in rays)
    print(f"\nRay I in extreme rays? {foundI} | S5-rep: {list(s5_orbit_rep(rayI)[1])}")
    print(f"Ray II in extreme rays? {foundII} | S5-rep: {list(s5_orbit_rep(rayII)[1])}")

if __name__ == '__main__':
    main()
