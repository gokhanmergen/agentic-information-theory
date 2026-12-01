"""Generate exact rational convex-mixture SDPI certificates for Theorems 1-4.

Run with /opt/homebrew/bin/python3 (uses numpy & scipy.optimize.linprog).
Outputs certificates.json, which is then independently verified in exact
rational arithmetic (fractions.Fraction) and 50-digit interval arithmetic
(mpmath.iv) by verify_certificates.py.
"""

from fractions import Fraction
from itertools import permutations, product
import json
import numpy as np
from scipy.optimize import linprog


def eta_bin(a, b):
    if a > b:
        a, b = b, a
    return (np.sqrt(b * (1.0 - a)) - np.sqrt(a * (1.0 - b))) ** 2


def support_mask(tt, K=3):
    N = 1 << K
    mask = 0
    for i in range(K):
        if any(((tt >> x) & 1) != ((tt >> (x ^ (1 << i))) & 1) for x in range(N)):
            mask |= 1 << i
    return mask


def get_npn_classes_k3():
    seen = set()
    reps = []
    for tt in range(256):
        if tt in seen:
            continue
        orbit = set()
        for perm in permutations(range(3)):
            for in_flip in product([0, 1], repeat=3):
                for out_flip in [0, 1]:
                    new_tt = 0
                    for x in range(8):
                        bits = [(x >> i) & 1 for i in range(3)]
                        xb = [bits[perm[i]] ^ in_flip[i] for i in range(3)]
                        idx = xb[0] | (xb[1] << 1) | (xb[2] << 2)
                        val = ((tt >> idx) & 1) ^ out_flip
                        new_tt |= val << x
                    orbit.add(new_tt)
        seen |= orbit
        reps.append(min(orbit))
    return reps


def put_coord_first(tt, fresh_i):
    others = [j for j in range(3) if j != fresh_i]
    new_tt = 0
    for x in range(8):
        b0 = (x >> 0) & 1
        b1 = (x >> 1) & 1
        b2 = (x >> 2) & 1
        old_idx = (b0 << fresh_i) | (b1 << others[0]) | (b2 << others[1])
        val = (tt >> old_idx) & 1
        new_tt |= val << x
    return new_tt


def channel_1fresh(tt, d1, d2):
    p = np.zeros(8)
    for x in range(8):
        v0 = (tt >> x) & 1
        v1 = (tt >> (x ^ 1)) & 1
        val = (1.0 - d2) * v0 + d2 * v1
        p[x] = val * (1.0 - d1) + (1.0 - val) * d1
    return p


def channel_3fresh(tt, d1, d2):
    p = np.zeros(8)
    for x in range(8):
        val = 0.0
        for e in range(8):
            w = bin(e).count("1")
            prob = (d2**w) * ((1.0 - d2) ** (3 - w))
            if (tt >> (x ^ e)) & 1:
                val += prob
        p[x] = val * (1.0 - d1) + (1.0 - val) * d1
    return p


def rational_solve_exact(p_frac, atoms_frac):
    """Given exact rational target p_frac (len 8) and candidate atoms
    [(tt, a_frac, b_frac), ...], find exact rational nonnegative weights w_m
    summing to 1 with sum w_m L_m = p_frac, using Gaussian elimination in Q.
    If the LP basis has rank < len(atoms), drop redundant columns; if any tiny
    infeasibility arises from rounding endpoints to rationals, return None.
    """
    M = len(atoms_frac)
    # Build 9 x M exact rational matrix
    mat = []
    for x in range(8):
        row = []
        for tt, a, b in atoms_frac:
            bit = (tt >> x) & 1
            row.append(b if bit else a)
        mat.append(row)
    mat.append([Fraction(1)] * M)
    rhs = list(p_frac) + [Fraction(1)]

    # Solve mat * w = rhs via exact RREF in Q
    # Select independent columns if M > 9, or solve exact linear system
    rows = 9
    aug = [mat[r][:] + [rhs[r]] for r in range(rows)]
    pivots = []
    r = 0
    for c in range(M):
        piv = None
        for i in range(r, rows):
            if aug[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        scale = aug[r][c]
        aug[r] = [v / scale for v in aug[r]]
        for i in range(rows):
            if i != r and aug[i][c] != 0:
                f = aug[i][c]
                aug[i] = [aug[i][j] - f * aug[r][j] for j in range(M + 1)]
        pivots.append((r, c))
        r += 1
        if r == rows:
            break

    # Check consistency
    for i in range(r, rows):
        if aug[i][M] != 0:
            return None

    # Set free variables to 0
    if len(pivots) < M:
        # Only works if basic solution is feasible
        pass
    w = [Fraction(0)] * M
    for rr, cc in pivots:
        w[cc] = aug[rr][M]
    if any(val < 0 for val in w):
        return None
    # Verify exact equality
    for x in range(8):
        s = sum(w[m] * (atoms_frac[m][2] if ((atoms_frac[m][0] >> x) & 1) else atoms_frac[m][1]) for m in range(M))
        if s != p_frac[x]:
            return None
    if sum(w) != 1:
        return None
    return w


def find_rational_decomposition(p_float, p_frac, weights_fn, d1_f, d2_f, denom=1000):
    """Solve refined LP on a rational grid with denominator `denom`, so every
    atom endpoint (a, b) is ALREADY an exact rational k/denom (or exact channel value)!
    Then solve exact rational weights in Q!
    """
    # Exact channel values as Fractions
    exact_fracs = set([Fraction(0), Fraction(1), Fraction(1, 2), d1_f, 1 - d1_f])
    for v in p_frac:
        exact_fracs.add(v)
    # Rational grid with step 1/20
    grid_fracs = sorted(exact_fracs | {Fraction(k, 20) for k in range(21)})

    for rnd in range(3):
        g_float = [float(f) for f in grid_fracs]
        cols, costs, meta = [], [], []
        for c_f in [Fraction(0), Fraction(1)]:
            cols.append(np.full(8, float(c_f)))
            costs.append(0.0)
            meta.append((0 if c_f == 0 else 255, c_f, c_f))
        for tt in range(1, 255):
            w_cost = weights_fn(tt)
            vec = np.array([(tt >> x) & 1 for x in range(8)], dtype=float)
            for i in range(len(grid_fracs)):
                for j in range(i + 1, len(grid_fracs)):
                    a_f, b_f = grid_fracs[i], grid_fracs[j]
                    a, b = g_float[i], g_float[j]
                    cols.append(a + (b - a) * vec)
                    costs.append(w_cost * eta_bin(a, b))
                    meta.append((tt, a_f, b_f))
        A_eq = np.vstack([np.array(cols).T, np.ones((1, len(cols)))])
        c_vec = np.array(costs)
        res = linprog(c_vec, A_eq=A_eq, b_eq=np.append(p_float, 1.0), bounds=(0, None), method="highs")
        assert res.success, f"LP failed: {res.message}"

        active = [(res.x[idx], meta[idx]) for idx in range(len(res.x)) if res.x[idx] > 1e-10]
        if rnd == 2:
            # Try exact rational solve on active atoms!
            atoms = [m for _, m in active]
            w_exact = rational_solve_exact(p_frac, atoms)
            if w_exact is not None:
                return res.fun, [
                    {
                        "tt": atoms[m][0],
                        "a": [atoms[m][1].numerator, atoms[m][1].denominator],
                        "b": [atoms[m][2].numerator, atoms[m][2].denominator],
                        "w": [w_exact[m].numerator, w_exact[m].denominator],
                    }
                    for m in range(len(atoms))
                    if w_exact[m] > 0
                ]
            # Fallback: try adding exact constant 0 and 1 if degenerate
            raise RuntimeError(f"Exact rational solve failed! LP val={res.fun}, len={len(atoms)}")

        # Refine rational grid around active endpoints
        step_den = 100 if rnd == 0 else denom
        new_fracs = set(exact_fracs) | {Fraction(k, 10) for k in range(11)}
        for _, (_, a_f, b_f) in active:
            new_fracs.add(a_f)
            new_fracs.add(b_f)
            for v_f in [a_f, b_f]:
                center = round(float(v_f) * step_den)
                for dk in range(-4, 5):
                    k = max(0, min(step_den, center + dk))
                    new_fracs.add(Fraction(k, step_den))
        grid_fracs = sorted(new_fracs)


def exact_p_1fresh(tt, d1_f, d2_f):
    res = []
    for x in range(8):
        v0 = Fraction((tt >> x) & 1)
        v1 = Fraction((tt >> (x ^ 1)) & 1)
        val = (1 - d2_f) * v0 + d2_f * v1
        res.append(val * (1 - d1_f) + (1 - val) * d1_f)
    return res


def exact_p_3fresh(tt, d1_f, d2_f):
    res = []
    for x in range(8):
        val = Fraction(0)
        for e in range(8):
            w = bin(e).count("1")
            prob = (d2_f**w) * ((1 - d2_f) ** (3 - w))
            if (tt >> (x ^ e)) & 1:
                val += prob
        res.append(val * (1 - d1_f) + (1 - val) * d1_f)
    return res


def main():
    certs = {}

    # --- THEOREM 3: Layered general DAGs, ALL 256 3-input gates ---
    # Choose clean exact rationals d1 = 1/200, d2 = 94/500 = 47/250 -> delta = 0.005 + 0.188 - 2*0.005*0.188 = 0.19112
    # Wait: first test d1 = 1/200, d2 = 3/16 = 0.1875 -> delta = 61/320 = 0.190625!
    d1_f = Fraction(1, 200)
    d2_f = Fraction(1878, 10000)  # d2 = 0.1878 => delta = 0.005 + 0.1878 - 0.001878 = 0.190922
    # Let's test 61/320 first:
    for name, d1_cand, d2_cand in [
        ("61/320", Fraction(1, 200), Fraction(3, 16)),
        ("0.190922", Fraction(1, 200), Fraction(1878, 10000)),
    ]:
        d_f = d1_cand + d2_cand - 2 * d1_cand * d2_cand
        p7_f = exact_p_3fresh(7, d1_cand, d2_cand)
        p7_fl = np.array([float(v) for v in p7_f])
        v7, _ = find_rational_decomposition(
            p7_fl, p7_f, lambda tt: bin(support_mask(tt, 3)).count("1"), d1_cand, d2_cand, denom=500
        )
        print(f"Test {name}: delta={float(d_f):.8f}, tt=7 beta3={v7:.6f}")
        if v7 < 0.99998:
            d1_3, d2_3 = d1_cand, d2_cand
            break

    d_3 = d1_3 + d2_3 - 2 * d1_3 * d2_3
    print(f"\n=== Generating Theorem 3 (Layered ALL 256) at delta = {d_3} = {float(d_3):.8f} ===")
    reps = get_npn_classes_k3()
    t3_decomps = {}
    for tt in reps:
        p_f = exact_p_3fresh(tt, d1_3, d2_3)
        p_fl = np.array([float(v) for v in p_f])
        if tt == 0:
            t3_decomps[str(tt)] = [{"tt": 0, "a": [d1_3.numerator, d1_3.denominator], "b": [d1_3.numerator, d1_3.denominator], "w": [1, 1]}]
            print(f"  tt=  0: beta3=0.000000")
            continue
        val, atoms = find_rational_decomposition(
            p_fl, p_f, lambda t: bin(support_mask(t, 3)).count("1"), d1_3, d2_3, denom=500
        )
        t3_decomps[str(tt)] = atoms
        print(f"  tt={tt:3d}: beta3={val:.6f} ({len(atoms)} atoms)")
    certs["theorem3_layered_all256"] = {
        "d1": [d1_3.numerator, d1_3.denominator],
        "d2": [d2_3.numerator, d2_3.denominator],
        "delta": [d_3.numerator, d_3.denominator],
        "decomps": t3_decomps,
    }

    # --- THEOREM 2: Unlayered general DAGs, 10 Good NPN classes (112/256 gates) ---
    # Optimal r2 ~ 0.822 => d2 = (1 - 0.822)/2 = 0.089 = 89/1000
    # Target delta ~ 0.2085 => rho = 0.583, r1 = 0.583/0.822 = 0.70925 => d1 = 0.145375
    # Pick clean rationals: d2 = 89/1000 (r2 = 822/1000 = 411/500), d1 = 1453/10000 (r1 = 7094/10000)
    # Check delta = (1 - r1*r2)/2 = (1 - 0.7094*0.822)/2 = (1 - 0.5831268)/2 = 0.2084366? Wait: 0.20849723 is the threshold!
    # So pick delta slightly above 0.20849723, say d2 = 89/1000 (r2 = 0.822), d1 = 1454/10000 (r1 = 0.7092)
    # => rho = 0.7092 * 0.822 = 0.5829624 => delta = 0.2085188!
    d1_2 = Fraction(1454, 10000)
    d2_2 = Fraction(89, 1000)
    d_2 = d1_2 + d2_2 - 2 * d1_2 * d2_2
    eta2_f = float((1 - 2 * d2_2) ** 2)
    print(f"\n=== Generating Theorem 2 (Unlayered 10 NPN classes = 112 gates) at delta = {d_2} = {float(d_2):.8f} ===")
    good_npn = [0, 1, 3, 6, 15, 22, 23, 24, 60, 105]
    t2_decomps = {}

    def w_1fresh(t):
        m = support_mask(t, 3)
        return (1.0 if (m & 1) else 0.0) + (eta2_f if (m & 2) else 0.0) + (eta2_f if (m & 4) else 0.0)

    for tt in good_npn:
        for fresh_i in range(3):
            ptt = put_coord_first(tt, fresh_i)
            key = f"{tt}_{fresh_i}"
            p_f = exact_p_1fresh(ptt, d1_2, d2_2)
            p_fl = np.array([float(v) for v in p_f])
            if tt == 0:
                t2_decomps[key] = [{"tt": 0, "a": [d1_2.numerator, d1_2.denominator], "b": [d1_2.numerator, d1_2.denominator], "w": [1, 1]}]
                continue
            if tt == 23:
                # Use exact 3-term closed-form decomposition for MAJ_3 (tt=23 = NOT MAJ_3)!
                # p_f = [1-d1, 1-d1, 1-d, d, 1-d, d, d1, d1]
                # = Delta*(1-x1) + Delta*(1-x2) + (1-2*Delta)*BSC(d1/(1-2*Delta)) o tt23
                # Note: 1-x1 is tt=51 (00110011), 1-x2 is tt=15 (00001111)!
                Delta = d_2 - d1_2
                a3 = d1_2 / (1 - 2 * Delta)
                b3 = 1 - a3
                atoms = [
                    {"tt": 51, "a": [0, 1], "b": [1, 1], "w": [Delta.numerator, Delta.denominator]},
                    {"tt": 15, "a": [0, 1], "b": [1, 1], "w": [Delta.numerator, Delta.denominator]},
                    {"tt": 23, "a": [a3.numerator, a3.denominator], "b": [b3.numerator, b3.denominator],
                     "w": [(1 - 2 * Delta).numerator, (1 - 2 * Delta).denominator]},
                ]
                t2_decomps[key] = atoms
                val = 2 * float(Delta) * eta2_f + float(1 - 2 * Delta) * eta_bin(float(a3), float(b3)) * (1 + 2 * eta2_f)
                print(f"  NPN {tt:3d} coord {fresh_i}: beta1={val:.6f} (closed-form 3 atoms)")
                continue
            val, atoms = find_rational_decomposition(p_fl, p_f, w_1fresh, d1_2, d2_2, denom=500)
            t2_decomps[key] = atoms
            print(f"  NPN {tt:3d} coord {fresh_i}: beta1={val:.6f} ({len(atoms)} atoms)")

    certs["theorem2_unlayered_10npn"] = {
        "d1": [d1_2.numerator, d1_2.denominator],
        "d2": [d2_2.numerator, d2_2.denominator],
        "delta": [d_2.numerator, d_2.denominator],
        "good_npn": good_npn,
        "decomps": t2_decomps,
    }

    # --- THEOREM 1: K=2 unlayered, ALL 16 gates (pure closed-form!) ---
    # Optimal r2 ~ 0.8535 => d2 = 73/1000 (r2 = 0.854)
    # Target delta ~ 0.141795 => rho ~ 0.71641, r1 = 0.71641/0.854 = 0.83889 => d1 = 806/10000 (r1 = 0.8388)
    # delta = (1 - 0.8388*0.854)/2 = (1 - 0.7163352)/2 = 0.1418324!
    d1_1 = Fraction(806, 10000)
    d2_1 = Fraction(73, 1000)
    d_1 = d1_1 + d2_1 - 2 * d1_1 * d2_1
    certs["theorem1_k2_all16"] = {
        "d1": [d1_1.numerator, d1_1.denominator],
        "d2": [d2_1.numerator, d2_1.denominator],
        "delta": [d_1.numerator, d_1.denominator],
    }
    print(f"\n=== Theorem 1 (K=2 ALL 16 gates): delta = {d_1} = {float(d_1):.8f} ===")

    # --- THEOREM 4: K=3 layered MAJ_3 (pure closed-form!) ---
    # Exact root delta = 0.18593488... Pick clean rational delta = 37187/200000 = 0.185935!
    d_4 = Fraction(37187, 200000)
    certs["theorem4_layered_maj3"] = {
        "d1": [0, 1],
        "d2": [d_4.numerator, d_4.denominator],
        "delta": [d_4.numerator, d_4.denominator],
    }
    print(f"=== Theorem 4 (K=3 layered MAJ_3): delta = {d_4} = {float(d_4):.8f} ===")

    out_path = "/Users/gokhanmergen/PycharmProjects/information_theory_problems_all/information_theory_problems/attempts/von-neumann-noisy-circuit-threshold/code/certificates.json"
    with open(out_path, "w") as f:
        json.dump(certs, f, indent=2)
    print(f"\nWrote {out_path}")


if __name__ == "__main__":
    main()
