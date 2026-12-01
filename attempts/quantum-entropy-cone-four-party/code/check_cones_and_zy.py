#!/usr/bin/env python3
"""
Analyze:
1. All S_5-Ingleton and S_5-ZY inequalities in R^15.
2. Relationship between:
   - Sigma_4^known = cone(36 realizable extreme rays of Sigma_4)
   - Sigma_4^stab  = Sigma_4 cap {S_5-Ingleton >= 0}
   - Sigma_4^ZY    = Sigma_4 cap {S_5-ZY >= 0}
3. Check S_5-Ingleton and S_5-ZY on classical Ingleton-violating distributions (purified to 5-party pure states)!
"""
import itertools
import numpy as np
from fractions import Fraction
from analyze_sigma4 import (
    SUBSETS, IDX, build_ssa_wm_inequalities, remove_redundant_ineqs,
    double_description_cone, s5_orbit_rep
)

U5 = frozenset(range(5))

def s5_subset_vec(s):
    """Map any subset s of {0,1,2,3,4} to its R^15 vector (using S(T)=S(T^c))."""
    s = frozenset(s)
    if 4 in s:
        s = U5 - s
    v = np.zeros(15, dtype=int)
    if len(s) > 0:
        v[IDX[s]] = 1
    return v

def s5_MI(X, Y):
    return s5_subset_vec(X) + s5_subset_vec(Y) - s5_subset_vec(X | Y)

def s5_CMI(X, Y, Z):
    return s5_subset_vec(X | Z) + s5_subset_vec(Y | Z) - s5_subset_vec(Z) - s5_subset_vec(X | Y | Z)

def build_s5_ingleton():
    rows = {}
    for p in itertools.permutations(range(5), 4):
        A, B, C, D = [frozenset([x]) for x in p]
        v = s5_CMI(A, B, C) + s5_CMI(A, B, D) + s5_MI(C, D) - s5_MI(A, B)
        key = tuple(v.tolist())
        if key not in rows:
            rows[key] = p
    return rows

def build_s5_zy():
    rows = {}
    for p in itertools.permutations(range(5), 4):
        A, B, C, D = [frozenset([x]) for x in p]
        # ZY(A,B,C,D) = I(A:B) + I(A:CD) + 3*I(C:D|A) + I(C:D|B) - 2*I(C:D)
        v = s5_MI(A, B) + s5_MI(A, C | D) + 3 * s5_CMI(C, D, A) + s5_CMI(C, D, B) - 2 * s5_MI(C, D)
        key = tuple(v.tolist())
        if key not in rows:
            rows[key] = p
    return rows

def entropy_vec_from_classical_dist(probs_dict):
    """
    probs_dict maps 4-tuple (a,b,c,d) -> p >= 0, sum p = 1.
    Returns R^15 Shannon entropy vector (in bits).
    """
    vec = np.zeros(15, dtype=float)
    for idx, s in enumerate(SUBSETS):
        marg = {}
        cols = sorted(s)
        for k, p in probs_dict.items():
            if p <= 0:
                continue
            mk = tuple(k[c] for c in cols)
            marg[mk] = marg.get(mk, 0.0) + p
        H = -sum(v * np.log2(v) for v in marg.values() if v > 0)
        vec[idx] = H
    return vec

def main():
    rows_sw = build_ssa_wm_inequalities()
    A_all = np.array(list(rows_sw.keys()), dtype=int)
    keep = remove_redundant_ineqs(A_all)
    A_sig4 = A_all[keep]

    ing_rows = build_s5_ingleton()
    zy_rows = build_s5_zy()
    print(f"Distinct S_5-Ingleton inequalities: {len(ing_rows)}")
    print(f"Distinct S_5-ZY inequalities:       {len(zy_rows)}")

    # Check how many S_4-Ingleton vs S_5-Ingleton!
    ing_s4 = {k: p for k, p in ing_rows.items() if 4 not in p}
    zy_s4 = {k: p for k, p in zy_rows.items() if 4 not in p}
    print(f"  of which S_4-Ingleton: {len(ing_s4)}, purely involving E: {len(ing_rows) - len(ing_s4)}")
    print(f"  of which S_4-ZY:       {len(zy_s4)}, purely involving E: {len(zy_rows) - len(zy_s4)}")

    A_ing = np.array(list(ing_rows.keys()), dtype=int)
    A_zy = np.array(list(zy_rows.keys()), dtype=int)

    # Check S_5-Ingleton and S_5-ZY on the 76 extreme rays of Sigma_4!
    rays76 = double_description_cone(A_sig4)
    realizable_rays = []
    open_rays = []
    for r in rays76:
        if np.min(A_ing @ r) >= 0:
            realizable_rays.append(r)
        else:
            open_rays.append(r)
    realizable_rays = np.array(realizable_rays, dtype=int)
    open_rays = np.array(open_rays, dtype=int)
    print(f"\nAmong 76 rays: {len(realizable_rays)} satisfy all S_5-Ingleton, {len(open_rays)} violate S_5-Ingleton.")
    print(f"Min S_5-ZY on 36 realizable rays: {np.min(A_zy @ realizable_rays.T)}")
    print(f"Min S_5-ZY on 40 open rays:       {np.min(A_zy @ open_rays.T)}")
    print(f"Max (over 40 open rays) of min S_5-ZY: {np.max(np.min(A_zy @ open_rays.T, axis=0))}")

    # Check: is every S_5-Ingleton inequality redundant or non-redundant in Sigma_4^stab?
    A_stab_all = np.vstack([A_sig4, A_ing])
    keep_stab = remove_redundant_ineqs(A_stab_all)
    print(f"\nNon-redundant facets of Sigma_4^stab = Sigma_4 cap S_5-Ingleton: {len(keep_stab)}")
    n_sw_kept = sum(1 for i in keep_stab if i < len(A_sig4))
    n_ing_kept = sum(1 for i in keep_stab if i >= len(A_sig4))
    print(f"  SSA/WM facets kept: {n_sw_kept}/{len(A_sig4)}, S_5-Ingleton facets kept: {n_ing_kept}/{len(A_ing)}")

    # Compute extreme rays of Sigma_4^stab!!
    A_stab = A_stab_all[keep_stab]
    rays_stab = double_description_cone(A_stab)
    print(f"Total extreme rays of Sigma_4^stab: {len(rays_stab)}")

    # Classify rays of Sigma_4^stab under S_5!
    s5_stab = {}
    for r in rays_stab:
        _, rep5, _, _ = s5_orbit_rep(r)
        s5_stab.setdefault(rep5, []).append(r)
    print(f"S_5 classes of Sigma_4^stab extreme rays: {len(s5_stab)}")
    for ci, (rep5, mems) in enumerate(sorted(s5_stab.items(), key=lambda kv: (sum(kv[0]), kv[0]))):
        in_76 = any(np.array_equal(mems[0], x) for x in rays76)
        min_zy = np.min(A_zy @ mems[0])
        print(f"  Stab-Class {ci+1}: |S5|={len(mems):3d} | in_Sigma4_rays={str(in_76):5s} | min_S5_ZY={min_zy:3d} | rep={list(rep5)}")

    # NOW TEST CLASSICAL INGLETON-VIOLATING DISTRIBUTIONS UNDER S_5-ZY!!
    print("\n=== TESTING CLASSICAL INGLETON-VIOLATING DISTRIBUTIONS UNDER S_5-ZY ===")
    # 1) Famous 4-atom / ZY97 / Matus distribution:
    # A = (X, Y), B = (X', Y'), wait: let's test the classic 4-party Ingleton-violating distribution!
    # Classic Matus / Mao-Hassibi / LMRW (2013) 4-variable Ingleton violator:
    # Let Z_1, Z_2 be uniform on {0,1} (or let's construct the exact 4-atom / 2-bit / group distribution):
    # Wait: Matus (2006) "Four-atom" distribution (actually 5-atom or 6-atom):
    # Let (C, D) be two independent bits? No, classic Ingleton violation:
    # Take C, D in {0,1}, A = (C or D), B = (C and D)?? Let's test!
    # Wait: even better, the famous (C, D) independent Bern(p), A = max(C, D), B = min(C, D)? No, A,B determine {C,D}.
    # Wait: the famous Zhang-Yeung (1997) / Matus distribution:
    # Take X, Y i.i.d. Bern(p), A = X*Y (AND), B = X+Y (OR), C = X, D = Y -> wait:
    # Let's test many classical distributions!
    # Distribution 1: X, Y i.i.d. Bern(1/2), A = X AND Y, B = X OR Y, C = X, D = Y
    # Wait: Ingleton(A,B;C,D) or Ingleton(C,D;A,B):
    # If C=X, D=Y, A=X&Y, B=X|Y, then I(C:D)=0, let's check all permutations!
    def test_dist(name, probs):
        h = entropy_vec_from_classical_dist(probs)
        ing_vals = A_ing @ h
        zy_vals = A_zy @ h
        ing_s4_vals = np.array([np.dot(k, h) for k in ing_s4.keys()])
        zy_s4_vals = np.array([np.dot(k, h) for k in zy_s4.keys()])
        min_ing_idx = np.argmin(ing_vals)
        min_zy_idx = np.argmin(zy_vals)
        ing_p = list(ing_rows.values())[min_ing_idx]
        zy_p = list(zy_rows.values())[min_zy_idx]
        print(f"  {name}:")
        print(f"    min S4-Ing = {np.min(ing_s4_vals):+.6f} | min S5-Ing = {np.min(ing_vals):+.6f} (perm={ing_p})")
        print(f"    min S4-ZY  = {np.min(zy_s4_vals):+.6f} | min S5-ZY  = {np.min(zy_vals):+.6f} (perm={zy_p})")
        return h, np.min(zy_vals)

    # Test 1: C,D iid Bern(1/2); A = C&D, B = C|D? Wait: A,B is symmetric in C,D.
    # Better: classic 4-variable Ingleton violator (Matus 2006 / Mao-Hassibi 2009 / LMRW 2013):
    # Let (A, B) be a random edge of K_3? No:
    # Classic Ingleton violator:
    # C, D in {0,1} uniform; let U = (C, D); wait:
    # Take the 4-atom / 6-atom distribution of Matus (2006) "Two constructions on limits of entropy functions":
    # Actually simplest known Ingleton violator (Mao-Hassibi / Dougherty-Freiling-Zeger):
    # Let X, Y be iid uniform in {0,1}. Let Z be Bern(1/2) independent.
    # Wait: simplest is 4 variables on 6 outcomes (Matus):
    # Let's remember the EXACT Mao-Hassibi / LMRW Ingleton violator:
    # A, B uniform on {0,1,2} with A != B (6 outcomes), C = {A,B} (unordered pair), D = ... wait that's 3 vars.
    # Classic Ingleton violator from Zhang-Yeung (1997) / Matus (1995):
    # Let a, b be i.i.d. uniform bits, c = a XOR b? No, linear satisfies Ingleton!
    # Non-linear: X, Y i.i.d. uniform on {0,1}, A = (X, Y) ... no:
    # Take X, Y i.i.d. Bern(p), A = X AND Y, B = X, C = Y, D = X OR Y? Let's test!
    for p in [0.5, 0.3, 0.7]:
        probs = {}
        for x in [0, 1]:
            for y in [0, 1]:
                pr = (p if x else 1-p) * (p if y else 1-p)
                probs[(x & y, x | y, x, y)] = probs.get((x & y, x | y, x, y), 0.0) + pr
        test_dist(f"AND/OR(p={p})", probs)

    # Test 2: Classic 4-party Ingleton violator (Zhang-Yeung 1997 / Matus 2006, 4 variables from S_3 / Fano / PGL(2,3)):
    # Actually, the SIMPLEST known classical Ingleton violator has support size 4? No, 5 or 6!
    # Wait: from Matus / LMRW (2013), Proposition / Example:
    # Let X_1, X_2, X_3 be binary with P(000)=P(011)=P(101)=P(110)=1/4? That's XOR (linear).
    # What about X_1, X_2 uniform in {0,1}, and we take:
    # Let A, B, C, D be defined by a random distribution on 4..8 atoms, or the famous PGL(2,5) / S_4 subgroup!
    # Wait: let's test the famous S_4 subgroup / Matus-Studeny (1995) Ingleton violator!
    # Matus-Studeny (1995) / Zhang-Yeung (1997) 6-atom distribution:
    # Support of (A,B,C,D) is 6 points? Let's do a quick random search over classical distributions on 4..8 atoms!
    rng = np.random.default_rng(42)
    best_ing4 = 10.0
    best_ing5 = 10.0
    best_zy5 = 10.0
    best_zy5_probs = None
    best_ing4_probs = None
    for trial in range(5000):
        k = rng.integers(4, 10)
        # random alphabets of size 2..4
        atoms = [tuple(rng.integers(0, 3, size=4).tolist()) for _ in range(k)]
        w = rng.dirichlet(np.ones(k))
        probs = {}
        for a, wi in zip(atoms, w):
            probs[a] = probs.get(a, 0.0) + float(wi)
        h = entropy_vec_from_classical_dist(probs)
        iv = A_ing @ h
        zv = A_zy @ h
        mi5 = np.min(iv)
        mz5 = np.min(zv)
        mi4 = min(np.dot(k, h) for k in ing_s4.keys())
        if mi4 < best_ing4:
            best_ing4 = mi4
            best_ing4_probs = probs
        if mi5 < best_ing5:
            best_ing5 = mi5
        if mz5 < best_zy5:
            best_zy5 = mz5
            best_zy5_probs = probs
    print(f"\nRandom classical search (5000 trials):")
    print(f"  Best S4-Ing = {best_ing4:+.6f}")
    print(f"  Best S5-Ing = {best_ing5:+.6f}")
    print(f"  Best S5-ZY  = {best_zy5:+.6f}")
    if best_ing4_probs:
        test_dist("Best classical S4-Ing", best_ing4_probs)
    if best_zy5_probs:
        test_dist("Best classical S5-ZY", best_zy5_probs)

if __name__ == '__main__':
    main()
