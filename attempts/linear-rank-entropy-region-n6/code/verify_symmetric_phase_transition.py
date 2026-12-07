#!/usr/bin/env python3
r"""Pure-stdlib exact rational verifier for symmetric slices and 2-CI refutations of cl(L_6).

Uses ONLY Python standard library (json, itertools, fractions.Fraction, math.gcd).
Zero floating-point arithmetic, zero LP solver calls, zero external dependencies.

Verifies from scratch against `symmetric_phase_transition_certs.json`:
  1. Five exact transitive symmetric slices of cl(L_6):
       - S_6                  (|G|=720, dim=6):  6 facets (6 Shannon), 6 rays
       - A_5 = PSL(2,5)       (|G|=60,  dim=7):  9 facets (9 Shannon), 8 rays
       - (S_3 x S_3) rtimes S_2 (|G|=72, dim=9): 17 facets (15 Sh, 2 CondIng), 18 rays
       - (S_2)^3 rtimes S_3   (|G|=48,  dim=9): 18 facets (16 Sh, 2 CondIng), 18 rays
       - S_4(K_4)             (|G|=24, dim=10): 23 facets (19 Sh, 4 CondIng), 28 rays
     For each slice:
       (a) Rebuilds G and its orbit partition on 2^[6] \ {empty}.
       (b) Reconstructs every facet from its Shannon or Conditional Ingleton definition.
       (c) Runs exact rational Double Description in BOTH directions:
             H -> V (facets to extreme rays) and V -> H (rays to facets),
           certifying exact completeness and irredundancy with zero float trust base.
       (d) Recomputes all 63 subset ranks of every ray's explicit F_p subspace witness
           by exact modular Gaussian elimination and checks exact proportionality of its G-average.
  2. Exact refinement of S_4 x S_2 (`theorem_4_2.json`):
       Checks all 68 extreme rays satisfy all 1,470 conditional Ingleton inequalities,
       and classifies the 36 facets into 24 Shannon + 6 CondIng + 6 beyond Sh+CondIng.
  3. Exact refutation of 1-CI sufficiency on S_3 x S_3 (|G|=36, dim=15):
       (a) Verifies ray_star is an extreme ray of the recorded 61-facet 1-CI cone (tight-set rank 14).
       (b) Verifies ALL 118 S_3 x S_3-orbits of incomparable pairs (A, B) exhaust all incomparable
           pairs in 2^[6] \ {empty}, and checks all 118 exact integer 7-var Shannon extensions
           against all 567 elemental 7-var Shannon inequalities and all 3 CI equalities.
       (c) Verifies ALL 4 orbit-inequivalent 5-var restrictions and contractions of ray_star
           equal exact positive rational conic combinations of explicit representable 5-var
           subspace arrangements over F_p (recomputing all 31 subset ranks of each witness).
       (d) Verifies the 72-term integer 8-var Shannon Farkas certificate for
           Z_1 = A_2 cap (A_1+A_3), Z_2 = (A_1+A_2) cap B_2:
           all weights > 0, exact zero residual on all 192 Z-coordinates, exact slice inequality
           -5 f_20 + 4 f_30 - 3 f_11 + 8 f_21 - 5 f_31 + 6 f_12 - 3 f_22 - 2 f_03 >= 0,
           value -30 < 0 on ray_star, cutting 20/250 extreme rays (40 with block swap).
       (e) Verifies the exact collapse identity under block swap A <-> B into 3 F_1 + 4 S + 3 F_2.
  4. Exact refutation of 1-CI sufficiency on transitive D_6 (|G|=12, dim=12):
       (a) Verifies ray_d6 is an extreme ray of the recorded 61-facet 1-CI cone (tight-set rank 11).
       (b) Verifies ALL 145 D_6-orbits of incomparable pairs exhaust all incomparable pairs,
           and checks all 145 exact half-integer 7-var Shannon extensions against all 567
           elemental 7-var Shannon inequalities and all 3 CI equalities.
       (c) Verifies the 47-term integer 8-var Shannon Farkas certificate for
           Z_1 = (V_0+V_1) cap V_3, Z_2 = (V_0+V_2) cap V_5:
           all weights > 0, exact zero residual on all 192 Z-coordinates, exact slice inequality
           -3 f_adj + 3 f_P3 - f_opp + 7 f_2+1 - 2 f_P4 - 2 f_tri - 2 f_2opp >= 0,
           value -2 < 0 on ray_d6, cutting 10/103 extreme rays.
"""
import itertools
import json
import os
from fractions import Fraction
from math import gcd

N = 6
MASKS = list(range(1, 1 << N))


def perm_mask(m, prm, n=N):
    out = 0
    for i in range(n):
        if (m >> i) & 1:
            out |= 1 << prm[i]
    return out


def generate_group(gens, n=N):
    id_p = tuple(range(n))
    G = {id_p}
    q = [id_p]
    while q:
        g = q.pop()
        for s in gens:
            ng = tuple(s[g[i]] for i in range(n))
            if ng not in G:
                G.add(ng)
                q.append(ng)
    return list(G)


def orbits_of_group(G, n=N):
    seen = {}
    orbits = []
    for m in range(1, 1 << n):
        if m in seen:
            continue
        orb = sorted({perm_mask(m, g, n) for g in G})
        idx = len(orbits)
        orbits.append(orb)
        for x in orb:
            seen[x] = idx
    return orbits, seen


def norm_int(vec):
    g = 0
    for x in vec:
        g = gcd(g, abs(x))
    return tuple(x // g for x in vec) if g else None


def rat_to_int(vec):
    den = 1
    for x in vec:
        den = den * x.denominator // gcd(den, x.denominator)
    return norm_int([int(x * den) for x in vec])


def rank_mod(mat, p):
    A = [[x % p for x in row] for row in mat]
    m = len(A)
    if m == 0:
        return 0
    n = len(A[0])
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c] % p != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        rr = [(x * inv) % p for x in A[r]]
        A[r] = rr
        for i in range(r + 1, m):
            f = A[i][c] % p
            if f:
                A[i] = [(A[i][j] - f * rr[j]) % p for j in range(n)]
        r += 1
    return r


def rank_exact_rat(rows, d):
    A = [[Fraction(x) for x in row] for row in rows]
    m = len(A)
    r = 0
    for c in range(d):
        piv = next((i for i in range(r, m) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        val = A[r][c]
        A[r] = [x / val for x in A[r]]
        for i in range(r + 1, m):
            if A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(d)]
        r += 1
    return r


def rank_vec_n(vecs, p, n=6):
    h = [0] * (1 << n)
    for m in range(1, 1 << n):
        rows = []
        for i in range(n):
            if (m >> i) & 1:
                rows.extend(vecs[i])
        h[m] = rank_mod(rows, p)
    return h


def project_ray(h, orbs):
    return rat_to_int([Fraction(sum(h[m] for m in orb), len(orb)) for orb in orbs])


def dd_exact_dual(rows_in, d):
    """Exact Double Description: given pointed cone {x : a.x >= 0 for a in rows_in},
    returns the exact list of primitive integer extreme rays (or by duality, facets from rays)."""
    basis_idx = []
    mat = []
    for idx, row in enumerate(rows_in):
        if rank_exact_rat(mat + [row], d) == len(mat) + 1:
            mat.append(row)
            basis_idx.append(idx)
            if len(mat) == d:
                break
    assert len(mat) == d, "Input cone does not have full row rank d"
    # Invert d x d basis matrix exactly over Q
    aug = [
        [Fraction(mat[r][c]) for c in range(d)]
        + [Fraction(1 if r == c else 0) for c in range(d)]
        for r in range(d)
    ]
    for col in range(d):
        piv = next(r for r in range(col, d) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        val = aug[col][col]
        aug[col] = [x / val for x in aug[col]]
        for r in range(d):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * d)]
    rays = []
    zsets = []
    for c in range(d):
        rays.append(rat_to_int([aug[r][d + c] for r in range(d)]))
        zsets.append(((1 << d) - 1) ^ (1 << c))

    rem_set = [i for i in range(len(rows_in)) if i not in set(basis_idx)]
    cur_bit = d
    while rem_set:
        best_i = None
        best_score = 10**18
        best_vals = None
        for idx in rem_set:
            a = rows_in[idx]
            vals = [sum(a[k] * r[k] for k in range(d)) for r in rays]
            sc = sum(1 for v in vals if v > 0) * sum(1 for v in vals if v < 0)
            if sc < best_score:
                best_score = sc
                best_i = idx
                best_vals = vals
                if sc == 0:
                    break
        rem_set.remove(best_i)
        vals = best_vals
        pos = [i for i, v in enumerate(vals) if v > 0]
        neg = [i for i, v in enumerate(vals) if v < 0]
        zer = [i for i, v in enumerate(vals) if v == 0]
        if not neg:
            for i in zer:
                zsets[i] |= 1 << cur_bit
            cur_bit += 1
            continue
        new_rays = [rays[i] for i in pos] + [rays[i] for i in zer]
        new_zsets = [zsets[i] for i in pos] + [zsets[i] | (1 << cur_bit) for i in zer]
        all_z = zsets
        n_rays = len(rays)
        for p_i in pos:
            vp = vals[p_i]
            zp = all_z[p_i]
            rp = rays[p_i]
            for n_i in neg:
                inter = zp & all_z[n_i]
                if inter.bit_count() < d - 2:
                    continue
                if not any(
                    k != p_i and k != n_i and (all_z[k] & inter) == inter
                    for k in range(n_rays)
                ):
                    vn = vals[n_i]
                    rn = rays[n_i]
                    new_rays.append(norm_int([(-vn) * rp[k] + vp * rn[k] for k in range(d)]))
                    new_zsets.append(inter | (1 << cur_bit))
        rays = new_rays
        zsets = new_zsets
        cur_bit += 1
    return rays


def shannon_ineqs_full(n):
    full = (1 << n) - 1
    out = []
    for i in range(n):
        out.append({full: 1, full & ~(1 << i): -1})
    for i, j in itertools.combinations(range(n), 2):
        rest = [k for k in range(n) if k not in (i, j)]
        for r in range(len(rest) + 1):
            for K in itertools.combinations(rest, r):
                k = sum(1 << x for x in K)
                c = {}
                for m, a in ((k | 1 << i, 1), (k | 1 << j, 1), (k | 1 << i | 1 << j, -1), (k, -1)):
                    if m:
                        c[m] = c.get(m, 0) + a
                out.append(c)
    return out


def verify_shannon_elemental_6(terms):
    """Verify that `terms` is one of the 246 elemental 6-variable Shannon inequalities."""
    d_terms = {m: w for m, w in terms}
    return d_terms in SHANNON_6_LIST


def cond_ingleton_dict(A, B, C, D, E):
    assert A > 0 and B > 0 and C > 0 and D > 0
    assert (A & B) == 0 and (A & C) == 0 and (A & D) == 0 and (A & E) == 0
    assert (B & C) == 0 and (B & D) == 0 and (B & E) == 0
    assert (C & D) == 0 and (C & E) == 0 and (D & E) == 0
    assert (A | B | C | D | E) < 64
    c = {}
    for m, w in [
        (A | E, -1), (B | E, -1), (A | B | E, 1), (A | C | E, 1), (A | D | E, 1),
        (B | C | E, 1), (B | D | E, 1), (A | B | C | E, -1), (A | B | D | E, -1), (C | D | E, -1),
    ]:
        c[m] = c.get(m, 0) + w
    return c


SHANNON_6_LIST = shannon_ineqs_full(6)


def verify_exact_slices(certs):
    print("=" * 72)
    print("PART 1: Exact Characterization of Five Transitive Symmetric Slices")
    print("=" * 72)
    for name, sl in certs["exact_slices"].items():
        G = generate_group(sl["gens"])
        assert len(G) == sl["order"], f"{name}: order mismatch"
        orbs, seen = orbits_of_group(G)
        assert orbs == sl["orbs"], f"{name}: orbit partition mismatch"
        d = len(orbs)
        assert d == sl["dim"]

        # 1a. Verify every facet comes from a valid Shannon or Conditional Ingleton inequality
        facets = []
        n_sh = 0
        n_ci = 0
        for fentry in sl["facets"]:
            fc = tuple(fentry["coeffs"])
            prov = fentry["provenance"]
            if prov["type"] == "shannon":
                assert verify_shannon_elemental_6(prov["full_terms"]), f"{name}: invalid Shannon term"
                c_dict = {m: w for m, w in prov["full_terms"]}
                n_sh += 1
            elif prov["type"] == "cond_ingleton":
                A, B, C, D, E = prov["params"]
                c_dict = cond_ingleton_dict(A, B, C, D, E)
                n_ci += 1
            else:
                raise AssertionError(f"Unknown provenance {prov['type']}")
            v = [0] * d
            for m, w in c_dict.items():
                if m:
                    v[seen[m]] += w
            assert norm_int(v) == fc, f"{name}: facet restriction mismatch"
            facets.append(fc)

        # 1b. Exact Double Description H -> V and V -> H!
        rays_expected = {tuple(r["ray"]) for r in sl["rays"]}
        rays_from_H = set(dd_exact_dual(facets, d))
        assert rays_from_H == rays_expected, f"{name}: H->V mismatch"
        facets_from_V = set(dd_exact_dual(list(rays_expected), d))
        assert facets_from_V == set(facets), f"{name}: V->H mismatch (redundancy or incompleteness)"

        # 1c. Verify every extreme ray is realized by its explicit F_p subspace witness!
        max_dim = 0
        for rentry in sl["rays"]:
            r = tuple(rentry["ray"])
            wit = rentry["witness"]
            p = wit["p"]
            vecs = wit["vecs"]
            h = rank_vec_n(vecs, p, n=6)
            assert project_ray(h, orbs) == r, f"{name}: witness mismatch for ray {r}"
            if h[63] > max_dim:
                max_dim = h[63]

        print(
            f"  [OK] {name:10s} | |G|={len(G):3d}, dim={d:2d} | "
            f"{len(facets):2d} facets ({n_sh:2d} Sh, {n_ci} CondIng) <-> {len(rays_expected):2d} rays "
            f"(H<->V exact, all witnessed, max ambient dim={max_dim})"
        )


def verify_s4x2_refinement(code_dir):
    print("\n" + "=" * 72)
    print("PART 2: Exact Conditional-Ingleton Refinement of S_4 x S_2")
    print("=" * 72)
    t42_path = os.path.join(code_dir, "theorem_4_2.json")
    with open(t42_path) as f:
        t42 = json.load(f)
    coords = [tuple(c) for c in t42["coordinates"]]
    kidx = {k: i for i, k in enumerate(coords)}
    seen42 = {m: kidx[(bin(m & 15).count("1"), bin((m >> 4) & 3).count("1"))] for m in MASKS}
    d = len(coords)

    # Generate all Shannon and Conditional Ingleton orbit restrictions on S4 x S2
    sh_42 = set()
    for c in SHANNON_6_LIST:
        v = [0] * d
        for m, w in c.items():
            if m:
                v[seen42[m]] += w
        nv = norm_int(v)
        if nv:
            sh_42.add(nv)

    cing_42 = set()
    uncond_ing_42 = set()
    full = 63
    for E in range(0, 64):
        rem0 = full ^ E
        if rem0.bit_count() < 4:
            continue
        subA = rem0
        while subA:
            A = subA
            rem1 = rem0 ^ A
            subB = rem1
            while subB:
                B = subB
                if B > A:
                    rem2 = rem1 ^ B
                    subC = rem2
                    while subC:
                        C = subC
                        rem3 = rem2 ^ C
                        subD = rem3
                        while subD:
                            D = subD
                            if D > C:
                                c = cond_ingleton_dict(A, B, C, D, E)
                                v = [0] * d
                                for m, w in c.items():
                                    if m:
                                        v[seen42[m]] += w
                                nv = norm_int(v)
                                if nv:
                                    cing_42.add(nv)
                                    if E == 0:
                                        uncond_ing_42.add(nv)
                            subD = (subD - 1) & rem3
                        subC = (subC - 1) & rem2
                subB = (subB - 1) & rem1
            subA = (subA - 1) & rem0

    rays_42 = [tuple(r) for r in t42["extreme_rays"]]
    facets_42 = [norm_int(f["coeffs"]) for f in t42["facets"]]
    # Check all 68 rays satisfy all CondIng inequalities
    for c in cing_42:
        for r in rays_42:
            assert sum(c[i] * r[i] for i in range(d)) >= 0
    n_sh = sum(1 for f in facets_42 if f in sh_42)
    n_uncond = sum(1 for f in facets_42 if f not in sh_42 and f in uncond_ing_42)
    n_cond_only = sum(1 for f in facets_42 if f not in sh_42 and f not in uncond_ing_42 and f in cing_42)
    n_other = len(facets_42) - n_sh - n_uncond - n_cond_only
    assert (n_sh, n_uncond, n_cond_only, n_other) == (24, 2, 4, 6)
    print(
        f"  [OK] S_4 x S_2: all 68 rays pass all {len(cing_42)} CondIng slice inequalities; "
        f"36 facets = {n_sh} Sh + {n_uncond} uncond Ing + {n_cond_only} cond-only Ing + {n_other} beyond Sh+CondIng."
    )


def verify_1ci_primal_exts(ray, orbs, G, exts):
    seen = {m: idx for idx, orb in enumerate(orbs) for m in orb}
    h_int = [0] + [ray[seen[m]] for m in MASKS]
    # 1. Verify exts covers EVERY incomparable pair (A, B) up to G-action!
    covered = set()
    for e in exts:
        A, B = e["A"], e["B"]
        for g in G:
            gA, gB = perm_mask(A, g), perm_mask(B, g)
            if gA > gB:
                gA, gB = gB, gA
            covered.add((gA, gB))
    all_incomp = {
        (A, B)
        for A in MASKS
        for B in range(A + 1, 64)
        if (A & B) != A and (A & B) != B
    }
    assert covered == all_incomp, f"Missing {len(all_incomp - covered)} incomparable pairs"

    # 2. Verify every single 7-var Shannon inequality and 3 CI equalities in exact integer arithmetic!
    sh7 = shannon_ineqs_full(7)
    sh7_Z = [c for c in sh7 if any(m >= 64 for m in c)]
    max_den = 1
    for e in exts:
        A, B, den, z_num = e["A"], e["B"], e["den"], e["z_num"]
        assert den >= 1 and len(z_num) == 64
        if den > max_den:
            max_den = den
        assert z_num[A] == den * h_int[A]
        assert z_num[B] == den * h_int[B]
        assert z_num[0] == den * (h_int[A] + h_int[B] - h_int[A | B])
        for c in sh7_Z:
            tot = 0
            for m, w in c.items():
                tot += w * (z_num[m - 64] if m >= 64 else den * h_int[m])
            assert tot >= 0, f"7-var Shannon violated on pair ({A},{B}): {tot}"
    return len(exts), len(all_incomp), max_den


def verify_2ci_farkas_cert(cert, orbs, ray, all_c1_rays):
    seen = {m: idx for idx, orb in enumerate(orbs) for m in orb}
    d = len(orbs)
    sh8 = shannon_ineqs_full(8)
    sh8_Z = [c for c in sh8 if any(m >= 64 for m in c)]

    A1, B1 = cert["pair1"]
    A2, B2 = cert["pair2"]
    y_terms = cert["y_terms"]
    w_eq = cert["w_eq"]
    assert len(w_eq) == 6
    assert all(yi > 0 for _, yi in y_terms)

    # Equality rows F_z (6 x 192) and F_h (6 x 64)
    F_z = [[0] * 192 for _ in range(6)]
    F_h = [[0] * 64 for _ in range(6)]
    F_z[0][(A1 | 64) - 64] = 1; F_h[0][A1] = -1
    F_z[1][(B1 | 64) - 64] = 1; F_h[1][B1] = -1
    F_z[2][0] = 1; F_h[2][A1] = -1; F_h[2][B1] = -1; F_h[2][A1 | B1] = 1
    F_z[3][(A2 | 128) - 64] = 1; F_h[3][A2] = -1
    F_z[4][(B2 | 128) - 64] = 1; F_h[4][B2] = -1
    F_z[5][64] = 1; F_h[5][A2] = -1; F_h[5][B2] = -1; F_h[5][A2 | B2] = 1

    # 1. Exact cancellation on ALL 192 Z-coordinates!
    z_res = [0] * 192
    h_coef = [0] * 64
    for idx, yi in y_terms:
        for m, w in sh8_Z[idx].items():
            if m >= 64:
                z_res[m - 64] += w * yi
            elif m > 0:
                h_coef[m] += w * yi
    for j in range(6):
        wj = w_eq[j]
        for s in range(192):
            if F_z[j][s]:
                z_res[s] += F_z[j][s] * wj
        for m in range(1, 64):
            if F_h[j][m]:
                h_coef[m] += F_h[j][m] * wj
    assert all(x == 0 for x in z_res), "Nonzero Z-coordinate residual!"

    # 2. Orbit restriction to slice G
    v_slice = [0] * d
    for m in MASKS:
        v_slice[seen[m]] += h_coef[m]
    iv_slice = norm_int(v_slice)
    val = sum(iv_slice[k] * ray[k] for k in range(d))
    assert val < 0, f"2-CI inequality did not separate ray: val={val}"
    n_cut = sum(1 for r in all_c1_rays if sum(iv_slice[k] * r[k] for k in range(d)) < 0)
    return iv_slice, val, len(y_terms), n_cut


def verify_refutations(certs):
    print("\n" + "=" * 72)
    print("PART 3: Exact Refutation of 1-CI Sufficiency on S_3 x S_3 and D_6")
    print("=" * 72)

    # --- 3A. S_3 x S_3 ---
    s33 = certs["refutation_2ci"]["S3xS3"]
    G_33 = generate_group(s33["gens"])
    orbs_33, seen_33 = orbits_of_group(G_33)
    assert orbs_33 == s33["orbs"] and len(G_33) == 36
    d33 = len(orbs_33)
    ray_star = s33["ray_star"]

    # Check ray_star is an extreme ray of the recorded 61-facet 1-CI cone (feasible + tight rank 14)
    tight_33 = []
    for fc in s33["c1_facets"]:
        v = sum(fc[k] * ray_star[k] for k in range(d33))
        assert v >= 0
        if v == 0:
            tight_33.append(fc)
    assert rank_exact_rat(tight_33, d33) == d33 - 1

    # Check ALL 118 1-CI primal extensions!
    n_orb_p, n_tot_p, max_den = verify_1ci_primal_exts(ray_star, orbs_33, G_33, s33["primal_1ci_exts"])
    print(
        f"  [OK] S_3 x S_3 ray_star: extreme ray (tight rank {d33-1}); "
        f"ALL {n_orb_p} pair orbits ({n_tot_p} pairs) have exact 7-var Shannon extensions (max denom={max_den})"
    )

    # Check ALL 4 5-var minors are exact positive rational conic combinations of representable 5-var rank vectors!
    h33 = [0] + [ray_star[seen_33[m]] for m in MASKS]
    G_23 = [p1 + tuple(x + 2 for x in p2) for p1 in itertools.permutations(range(2)) for p2 in itertools.permutations(range(3))]
    G_32 = [p1 + tuple(x + 3 for x in p2) for p1 in itertools.permutations(range(3)) for p2 in itertools.permutations(range(2))]
    for mname, mdata in s33["minors_5var_decomps"].items():
        db = mdata["drop_bit"]
        con = mdata["contract"]
        rem = [k for k in range(6) if k != db]
        target_g = [0] * 32
        for m5 in range(1, 32):
            m6 = sum((1 << rem[b]) for b in range(5) if (m5 >> b) & 1)
            target_g[m5] = (h33[m6 | (1 << db)] - h33[1 << db]) if con else h33[m6]
        G5 = G_23 if db == 2 else G_32
        orbs5, _ = orbits_of_group(G5, n=5)
        # Recompute averaged conic combination of explicit 5-var witnesses
        acc = [Fraction(0)] * len(orbs5)
        for term in mdata["terms"]:
            w = Fraction(term["weight_num"], term["weight_den"])
            assert w > 0
            g_wit = rank_vec_n(term["vecs"], term["p"], n=5)
            for idx, o in enumerate(orbs5):
                acc[idx] += w * Fraction(sum(g_wit[m] for m in o), len(o))
        for idx, o in enumerate(orbs5):
            assert all(target_g[m] == target_g[o[0]] for m in o)
            assert acc[idx] == Fraction(target_g[o[0]]), f"5-var minor {mname} mismatch at orbit {idx}"
    print("  [OK] S_3 x S_3 ray_star: ALL 4 orbit-inequivalent 5-var minors (restrictions & contractions) certified in L_5!")

    # Check exact 2-CI Farkas certificate!
    iv33, val33, supp33, ncut33 = verify_2ci_farkas_cert(s33["cert_2ci"], orbs_33, ray_star, s33["c1_rays"])
    assert iv33 == (0, -5, 4, 0, -3, 8, -5, 0, 6, -3, 0, -2, 0, 0, 0)
    assert val33 == -30
    # Also count swapped twin cuts
    # Swap map on S3xS3 orbits: swap bits (0,1,2) <-> (3,4,5)
    swap_p = (3, 4, 5, 0, 1, 2)
    iv33_swap = [0] * d33
    for idx, orb in enumerate(orbs_33):
        iv33_swap[seen_33[perm_mask(orb[0], swap_p)]] = iv33[idx]
    ncut33_both = sum(
        1 for r in s33["c1_rays"]
        if sum(iv33[k] * r[k] for k in range(d33)) < 0
        or sum(iv33_swap[k] * r[k] for k in range(d33)) < 0
    )
    print(
        f"  [OK] S_3 x S_3 2-CI Farkas cert: {supp33} elemental 8-var Shannon terms, zero residual on 192 Z-coords, "
        f"iv={iv33}, val(ray_star)={val33}, cuts {ncut33}/250 rays ({ncut33_both}/250 with block swap)!"
    )

    # Check exact collapse identity on (S3xS3):2!
    sl33_2 = certs["exact_slices"]["(S3xS3):2"]
    orbs_33_2 = sl33_2["orbs"]
    seen_33_2 = {m: idx for idx, orb in enumerate(orbs_33_2) for m in orb}
    collapsed = [0] * len(orbs_33_2)
    for k, orb in enumerate(orbs_33):
        collapsed[seen_33_2[orb[0]]] += iv33[k]
    f_ci1 = (0, -2, 1, 0, 3, -2, 0, 0, 0)
    f_sh  = (0, -1, 1, 0, 1, -1, 0, 0, 0)
    f_ci2 = (0, 0, -1, -2, 5, 0, -2, 0, 0)
    fset_33_2 = {tuple(f["coeffs"]) for f in sl33_2["facets"]}
    assert f_ci1 in fset_33_2 and f_sh in fset_33_2 and f_ci2 in fset_33_2
    assert [2 * x for x in collapsed] == [3 * f_ci1[k] + 4 * f_sh[k] + 3 * f_ci2[k] for k in range(9)]
    print("  [OK] Index-2 collapse identity verified: 2 * sym(iv33) = 3*F_CondIng1 + 4*F_Shannon + 3*F_CondIng2 on (S3xS3):2!")

    # --- 3B. D_6 ---
    d6 = certs["refutation_2ci"]["D6"]
    G_d6 = generate_group(d6["gens"])
    orbs_d6, seen_d6 = orbits_of_group(G_d6)
    assert orbs_d6 == d6["orbs"] and len(G_d6) == 12
    dd6 = len(orbs_d6)
    ray_d6 = d6["ray_d6"]

    tight_d6 = []
    for fc in d6["c1_facets"]:
        v = sum(fc[k] * ray_d6[k] for k in range(dd6))
        assert v >= 0
        if v == 0:
            tight_d6.append(fc)
    assert rank_exact_rat(tight_d6, dd6) == dd6 - 1

    n_orb_d6, n_tot_d6, max_den_d6 = verify_1ci_primal_exts(ray_d6, orbs_d6, G_d6, d6["primal_1ci_exts"])
    print(
        f"  [OK] D_6 ray_d6: extreme ray (tight rank {dd6-1}); "
        f"ALL {n_orb_d6} pair orbits ({n_tot_d6} pairs) have exact 7-var Shannon extensions (max denom={max_den_d6})"
    )

    ivd6, vald6, suppd6, ncutd6 = verify_2ci_farkas_cert(d6["cert_2ci"], orbs_d6, ray_d6, d6["c1_rays"])
    assert ivd6 == (0, -3, 0, 3, -1, 7, -2, -2, 0, -2, 0, 0)
    assert vald6 == -2
    print(
        f"  [OK] D_6 2-CI Farkas cert: {suppd6} elemental 8-var Shannon terms, zero residual on 192 Z-coords, "
        f"iv={ivd6}, val(ray_d6)={vald6}, cuts {ncutd6}/103 rays!"
    )


def main():
    code_dir = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(code_dir, "symmetric_phase_transition_certs.json")
    with open(cert_path) as f:
        certs = json.load(f)
    verify_exact_slices(certs)
    verify_s4x2_refinement(code_dir)
    verify_refutations(certs)
    print("\nALL EXACT RATIONAL VERIFICATIONS PASSED WITH ZERO FLOATING-POINT TRUST BASE.")


if __name__ == "__main__":
    main()
