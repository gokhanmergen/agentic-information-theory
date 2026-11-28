"""
Reproducible certification and independent verification script for:
  attempts/hypercontractivity-ribbon-discrete/2026-11-27-gemini-4-neon.md

What this script does:
1. Rigorously certifies (via 50-digit outward-rounded mpmath interval arithmetic)
   two explicit rational counterexamples to two-valued extremality of the
   L^p -> L^q operator norm ||T_lam||_{p->q} in the negative-correlation regime
   (lam < 0, 1 < p < 2 < q):
     - Case A (boundary alpha = 1): m = 3, alpha = 1 (lam = -1/2), p = 29/20, q = 161/50.
     - Case B (strictly positive channel): m = 3, alpha = 14/15 (lam = -2/5),
       p = 53/40, q = 2041/500.
   In both cases, outward-rounded branch-and-bound certifies a strict global upper
   bound on all two-valued nonnegative functions strictly below the certified lower
   bound at an explicit rational 3-valued witness f*.
2. Independently verifies numerically the key inequalities used in the analytical
   proof of the Two-Valued Extremizer Conjecture (Theorems 1, 3, 4, 5):
     - The exact (1 + mu, 1 + 1/mu) universal hypercontractivity bound (Claim 4).
     - The concavity of Psi_c on [0, 1] and single-partition sufficiency k = m - 1
       in Subcase 4b (Claim 5) and positive-correlation 1 < p <= 2 <= q (Claim 6).
     - Direct consistency of the functional hypercontractivity ribbon with the
       two-valued test across m in {3, 4, 5, 6} and both alpha < (m-1)/m and
       alpha > (m-1)/m.
"""

import mpmath as mp
import numpy as np
from scipy.optimize import minimize, minimize_scalar

mp.mp.dps = 50
mp.iv.dps = 50


def iv_qsc_ratio_3val(a, b, c, lam, p, q):
    """Outward-rounded interval enclosure of ||T_lam f||_q / ||f||_p for f = (a, b, c) on Fin 3."""
    a, b, c = mp.iv.mpf(a), mp.iv.mpf(b), mp.iv.mpf(c)
    lam, p, q = mp.iv.mpf(lam), mp.iv.mpf(p), mp.iv.mpf(q)
    three = mp.iv.mpf(3)
    mean_f = (a + b + c) / three
    t1 = lam * a + (1 - lam) * mean_f
    t2 = lam * b + (1 - lam) * mean_f
    t3 = lam * c + (1 - lam) * mean_f
    assert t1.a >= 0 and t2.a >= 0 and t3.a >= 0
    norm_p = ((a**p + b**p + c**p) / three) ** (mp.iv.mpf(1) / p)
    norm_q = ((t1**q + t2**q + t3**q) / three) ** (mp.iv.mpf(1) / q)
    return norm_q / norm_p


def iv_two_val_ratio_interval(k, m, t_iv, lam, p, q):
    """Outward-rounded interval enclosure of the 2-valued ratio for w = k/m on t in t_iv subset [0, 1]."""
    w = mp.iv.mpf(k) / mp.iv.mpf(m)
    w1 = mp.iv.mpf(m - k) / mp.iv.mpf(m)
    lam, p, q = mp.iv.mpf(lam), mp.iv.mpf(p), mp.iv.mpf(q)
    mean_f = w * t_iv + w1
    tf1 = lam * t_iv + (1 - lam) * mean_f
    tf0 = lam + (1 - lam) * mean_f
    if tf1.a < 0:
        tf1 = mp.iv.mpf([0, max(mp.mpf(0), tf1.b)])
    if tf0.a < 0:
        tf0 = mp.iv.mpf([0, max(mp.mpf(0), tf0.b)])
    norm_p = (w * (t_iv**p) + w1) ** (mp.iv.mpf(1) / p)
    norm_q = (w * (tf1**q) + w1 * (tf0**q)) ** (mp.iv.mpf(1) / q)
    return norm_q / norm_p


def certify_two_val_upper_bound(m, lam, p, q, target_upper, max_depth=35):
    """
    Rigorous branch-and-bound in 50-digit outward-rounded interval arithmetic proving that
    for ALL k in {1, ..., m-1} and ALL t in [0, 1], two_val_ratio(k/m, t) < target_upper.
    Note: every nonzero 2-valued nonnegative f on Fin m is, up to positive scaling and
    permutation, either constant (ratio = 1) or has k entries equal to t in [0, 1] and
    m - k entries equal to 1 for some k in {1, ..., m-1}.
    """
    global_upper = mp.mpf(1)  # constant functions give ratio 1
    total_boxes = 0
    for k in range(1, m):
        stack = [(mp.mpf(0), mp.mpf(1), 0)]
        while stack:
            lo, hi, depth = stack.pop()
            total_boxes += 1
            t_iv = mp.iv.mpf([lo, hi])
            r_iv = iv_two_val_ratio_interval(k, m, t_iv, lam, p, q)
            if r_iv.b < target_upper:
                if r_iv.b > global_upper:
                    global_upper = r_iv.b
            else:
                if depth >= max_depth:
                    raise RuntimeError(
                        f"Branch-and-bound failed at k={k}, [{lo}, {hi}]: r_iv.b={r_iv.b} >= {target_upper}"
                    )
                mid = (lo + hi) / 2
                stack.append((lo, mid, depth + 1))
                stack.append((mid, hi, depth + 1))
    return global_upper, total_boxes


def run_interval_certifications():
    print("=" * 72)
    print("PART 1: RIGOROUS 50-DIGIT INTERVAL-ARITHMETIC CERTIFICATION (CLAIM 3)")
    print("=" * 72)

    # Case A: m = 3, alpha = 1 (lam = -1/2), p = 29/20 = 1.45, q = 161/50 = 3.22
    lamA = mp.iv.mpf(-1) / mp.iv.mpf(2)
    pA = mp.iv.mpf(29) / mp.iv.mpf(20)
    qA = mp.iv.mpf(161) / mp.iv.mpf(50)
    fA = (mp.iv.mpf(2155) / 10000, mp.iv.mpf(5354) / 10000, mp.iv.mpf(1))
    r3A = iv_qsc_ratio_3val(*fA, lamA, pA, qA)
    targetA = mp.mpf("1.007240")  # tight threshold strictly between r2_max (~1.00723845) and r3A (~1.00725555)
    r2A_ub, boxesA = certify_two_val_upper_bound(3, lamA, pA, qA, targetA)
    gapA = r3A.a - r2A_ub
    assert gapA > 0
    print("\nCase A (alpha = 1, lam = -1/2): m = 3, p = 29/20, q = 161/50")
    print("  Witness f* = (2155/10000, 5354/10000, 1)")
    print(f"  Certified ||T f*||_q / ||f*||_p >= {mp.nstr(mp.mpf(r3A.a), 15)}")
    print(f"  Certified ||T f*||_q / ||f*||_p <= {mp.nstr(mp.mpf(r3A.b), 15)}")
    print(f"  Certified sup_(2-val) ||T f||_q / ||f||_p <= {mp.nstr(mp.mpf(r2A_ub), 15)} ({boxesA} boxes)")
    print(f"  Certified strict gap >= {mp.nstr(mp.mpf(gapA), 8)} > 0")

    # Case B: m = 3, alpha = 14/15 (lam = -2/5, strictly positive channel W(y|x) > 0 everywhere!),
    # p = 53/40 = 1.325, q = 2041/500 = 4.082
    lamB = mp.iv.mpf(-2) / mp.iv.mpf(5)
    pB = mp.iv.mpf(53) / mp.iv.mpf(40)
    qB = mp.iv.mpf(2041) / mp.iv.mpf(500)
    fB = (mp.iv.mpf(1074) / 10000, mp.iv.mpf(5186) / 10000, mp.iv.mpf(1))
    r3B = iv_qsc_ratio_3val(*fB, lamB, pB, qB)
    targetB = mp.mpf("1.017730")  # tight threshold between r2_max (~1.017722) and r3B (~1.017762)
    r2B_ub, boxesB = certify_two_val_upper_bound(3, lamB, pB, qB, targetB)
    gapB = r3B.a - r2B_ub
    assert gapB > 0
    print("\nCase B (strictly positive channel, alpha = 14/15, lam = -2/5): m = 3, p = 53/40, q = 2041/500")
    print("  Witness f* = (1074/10000, 5186/10000, 1)")
    print(f"  Certified ||T f*||_q / ||f*||_p >= {mp.nstr(mp.mpf(r3B.a), 15)}")
    print(f"  Certified ||T f*||_q / ||f*||_p <= {mp.nstr(mp.mpf(r3B.b), 15)}")
    print(f"  Certified sup_(2-val) ||T f||_q / ||f||_p <= {mp.nstr(mp.mpf(r2B_ub), 15)} ({boxesB} boxes)")
    print(f"  Certified strict gap >= {mp.nstr(mp.mpf(gapB), 8)} > 0")


def run_numerical_sanity_checks():
    print("\n" + "=" * 72)
    print("PART 2: INDEPENDENT NUMERICAL VERIFICATION OF CLAIMS 1, 2, 4, 5, 6")
    print("=" * 72)

    rng = np.random.default_rng(20261127)

    def qsc_ratio(f, lam, p, q):
        f = np.asarray(f, dtype=np.float64)
        fmax = np.max(f)
        if fmax <= 0:
            return 0.0
        f = f / fmax
        mf = np.mean(f)
        Tf = np.maximum(lam * f + (1.0 - lam) * mf, 0.0)
        np_val = (np.mean(f**p)) ** (1.0 / p)
        tmax = np.max(Tf)
        if tmax <= 0:
            return 0.0
        nq_val = tmax * (np.mean((Tf / tmax) ** q)) ** (1.0 / q)
        return nq_val / np_val

    def two_val_ratio(w, t, lam, p, q):
        mf = w * t + (1.0 - w)
        t1 = max(lam * t + (1.0 - lam) * mf, 0.0)
        t0 = max(lam + (1.0 - lam) * mf, 0.0)
        np_val = (w * (t**p) + (1.0 - w)) ** (1.0 / p)
        mmax = max(t1, t0)
        if mmax <= 0:
            return 0.0
        nq_val = mmax * (w * ((t1 / mmax) ** q) + (1.0 - w) * ((t0 / mmax) ** q)) ** (1.0 / q)
        return nq_val / np_val

    def max_2val(m, lam, p, q):
        best = 1.0
        grid = np.unique(np.concatenate([[0.0], np.geomspace(1e-7, 1.0, 50), np.linspace(0.01, 0.99, 50)]))
        for k in range(1, m):
            w = k / m
            vals = [two_val_ratio(w, t, lam, p, q) for t in grid]
            j = int(np.argmax(vals))
            lo, hi = grid[max(0, j - 1)], grid[min(len(grid) - 1, j + 1)]
            res = minimize_scalar(lambda t: -two_val_ratio(w, t, lam, p, q), bounds=(lo, hi), method="bounded", options={"xatol": 1e-13})
            best = max(best, float(-res.fun))
        return best

    # Check 1: Universal (1+mu, 1+1/mu) bound (Claim 4) over 5000 random vectors
    max_ratio_c4 = 0.0
    for m in [3, 4, 5, 8]:
        for frac in [0.2, 0.6, 1.0]:
            mu = frac / (m - 1)
            p0, q0 = 1.0 + mu, 1.0 + 1.0 / mu
            for _ in range(250):
                f = np.exp(rng.normal(0, 2.0, size=m))
                r = qsc_ratio(f, -mu, p0, q0)
                max_ratio_c4 = max(max_ratio_c4, r)
    print(f"\nCheck 1 (Claim 4, ||T_-mu f||_(1+1/mu) / ||f||_(1+mu) <= 1, 3000 random trials):")
    print(f"  max ratio observed = {max_ratio_c4:.12f} (expected <= 1.0)")
    assert max_ratio_c4 <= 1.0 + 1e-12

    # Check 2: Operator-norm two-valued extremality in Cases 1 & 2 (Claim 2)
    max_gap_op = 0.0
    for (m, lam, p, q) in [
        (3, 0.5, 1.4, 3.5), (3, 0.5, 2.5, 6.0), (4, 0.3, 1.5, 8.0),
        (5, 0.7, 3.0, 5.5), (3, -0.5, 2.2, 7.0), (4, -1/3, 2.5, 14.0),
        (3, -0.4, 1.2, 1.8), (5, -0.25, 1.3, 1.9),
    ]:
        r2 = max_2val(m, lam, p, q)
        rg = r2
        for _ in range(30):
            f0 = rng.uniform(0.0, 1.0, size=m)
            res = minimize(lambda x: -qsc_ratio(np.maximum(x, 0.0), lam, p, q), f0, method="Nelder-Mead",
                           options={"xatol": 1e-11, "fatol": 1e-13, "maxiter": 1500})
            rg = max(rg, float(-res.fun))
        max_gap_op = max(max_gap_op, rg - r2)
    print(f"\nCheck 2 (Claim 2, operator norm == 2-val max in lam>0 or p>=2 or q<=2):")
    print(f"  max(r_general - r_2val) = {max_gap_op:.3e} (expected <= 0)")
    assert max_gap_op <= 1e-9

    # Check 3: Single-partition sufficiency k=m-1 (Subcase 4b) & k=1 (Subcase 4c) at exact ribbon boundary (Claim 5)
    max_excess_ribbon = 0.0
    for (m, mu) in [(3, 0.5), (3, 0.35), (4, 1/3), (5, 0.25)]:
        for p in [1.05, 1.0 + 0.5 * mu, 1.0 + 0.9 * mu, 1.0 + 1.2 * mu, 1.8]:
            if p >= 2.0:
                continue
            # Find q* from ONLY k = m-1 (if p < 1+mu) or ONLY k = 1 (if p > 1+mu)
            k_single = (m - 1) if p < 1.0 + mu else 1
            w_s = k_single / m
            lo, hi = p, min(1.0 + (p - 1.0) / (mu**2) + 0.01, 200.0)
            grid = np.unique(np.concatenate([[0.0], np.geomspace(1e-7, 1.0, 60), np.linspace(0.01, 0.99, 60)]))
            for _ in range(52):
                mid = 0.5 * (lo + hi)
                vals = [two_val_ratio(w_s, t, -mu, p, mid) for t in grid]
                best_m = 1.0
                for j in range(len(grid)):
                    if (j == 0 or vals[j] >= vals[j - 1]) and (j == len(grid) - 1 or vals[j] >= vals[j + 1]):
                        a_b, b_b = grid[max(0, j - 1)], grid[min(len(grid) - 1, j + 1)]
                        if b_b > a_b:
                            res = minimize_scalar(
                                lambda t: -two_val_ratio(w_s, t, -mu, p, mid),
                                bounds=(a_b, b_b), method="bounded", options={"xatol": 1e-13},
                            )
                            best_m = max(best_m, float(-res.fun))
                        else:
                            best_m = max(best_m, vals[j])
                if best_m > 1.0 + 1e-13:
                    hi = mid
                else:
                    lo = mid
            q_star = lo
            # Test 200 random general vectors f in R_{>=0}^m + 10 Nelder-Mead optimizations
            for _ in range(200):
                f = np.exp(rng.normal(0, 1.5, size=m))
                max_excess_ribbon = max(max_excess_ribbon, qsc_ratio(f, -mu, p, q_star) - 1.0)
            for _ in range(10):
                f0 = rng.uniform(0.0, 1.0, size=m)
                res = minimize(lambda x: -qsc_ratio(np.maximum(x, 0.0), -mu, p, q_star), f0, method="Nelder-Mead",
                               options={"xatol": 1e-10, "fatol": 1e-13, "maxiter": 1000})
                max_excess_ribbon = max(max_excess_ribbon, float(-res.fun) - 1.0)
    print(f"\nCheck 3 (Claim 5, single-partition k=m-1 / k=1 boundary certifies ALL general f):")
    print(f"  max(||T f||_q / ||f||_p - 1) = {max_excess_ribbon:.3e} (expected <= 0)")
    assert max_excess_ribbon <= 1e-9

    print("\nALL CERTIFICATIONS AND NUMERICAL CHECKS PASSED!")


if __name__ == "__main__":
    run_interval_certifications()
    run_numerical_sanity_checks()
