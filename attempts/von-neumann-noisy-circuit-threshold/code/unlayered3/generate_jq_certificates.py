"""Generate 100% exact-rational Jensen-Quadratic Martingale-Variance KL-SDPI
certificates for ALL 13/14 NPN classes (208/256 gates) + strong coordinates of tt=25
in general unlayered 3-input noisy Boolean circuits.

Outputs jq_certificates.json, independently verified with zero dependencies
(pure Python stdlib + fractions.Fraction) by verify_jq_certificates.py.
"""
from fractions import Fraction
from itertools import permutations
import json
import numpy as np
from scipy.optimize import linprog


def exact_p_1fresh(tt, fresh_i, d1_f, d2_f):
    res = []
    bit = 1 << fresh_i
    for x in range(8):
        v0 = Fraction((tt >> x) & 1)
        v1 = Fraction((tt >> (x ^ bit)) & 1)
        val = (1 - d2_f) * v0 + d2_f * v1
        res.append(val * (1 - d1_f) + (1 - val) * d1_f)
    return res


def quad_nonneg_on_interval(A, B, C, L, R):
    """Exact rational check that A*t^2 + B*t + C >= 0 for ALL t in [L, R]."""
    assert L <= R
    if A * L * L + B * L + C < 0:
        return False
    if A * R * R + B * R + C < 0:
        return False
    if A > 0:
        # Vertex at t* = -B / (2A)
        t_star = -B / (2 * A)
        if L < t_star < R:
            if A * t_star * t_star + B * t_star + C < 0:
                return False
    return True


def verify_jq_exact(p_f, fresh_i, perm, c1, c2, c3, psi0, psi1, Psi, d2_f):
    """Pure exact-rational verification of Jensen-Quadratic Martingale-Variance certificate."""
    eta2 = (1 - 2 * d2_f) ** 2
    w_coord = [Fraction(1) if i == fresh_i else eta2 for i in range(3)]
    a, b, c = perm
    if not (c1 >= c2 >= c3 > 0):
        return False, None
    cost = c1 * w_coord[a] + c2 * w_coord[b] + c3 * w_coord[c]
    r0, s0, w0 = psi0
    r1, s1, w1 = psi1
    R, S, W = Psi
    if r0 < 0 or r1 < 0 or R < 0:
        return False, cost

    A1 = Fraction(1, 1) / c1 - 1
    A2 = Fraction(1, 1) / c2 - Fraction(1, 1) / c1
    A3 = Fraction(1, 1) / c3 - Fraction(1, 1) / c2
    psis = [(r0, s0, w0), (r1, s1, w1)]

    cells = {}
    for ua in range(2):
        for ub in range(2):
            v0 = p_f[(ua << a) | (ub << b) | (0 << c)]
            v1 = p_f[(ua << a) | (ub << b) | (1 << c)]
            lo, hi = (v0, v1) if v0 <= v1 else (v1, v0)
            cells[(ua, ub)] = (lo, hi)
            # h_{ua,ub}(t) = A3*t^2 + ((1 - lo - hi)/c3 - A3)*t + lo*hi/c3
            # Check h_{ua,ub}(t) - psi_{ua}(t) >= 0 on [lo, hi]
            ru, su, wu = psis[ua]
            qa = A3 - ru
            qb = (1 - lo - hi) / c3 - A3 - su
            qc = lo * hi / c3 - wu
            if not quad_nonneg_on_interval(qa, qb, qc, lo, hi):
                return False, cost

    for ua in range(2):
        lo = min(cells[(ua, 0)][0], cells[(ua, 1)][0])
        hi = max(cells[(ua, 0)][1], cells[(ua, 1)][1])
        ru, su, wu = psis[ua]
        # Check psi_{ua}(t) - A2*t*(1-t) - Psi(t) >= 0 on [lo, hi]
        qa = ru + A2 - R
        qb = su - A2 - S
        qc = wu - W
        if not quad_nonneg_on_interval(qa, qb, qc, lo, hi):
            return False, cost

    lo_all = min(p_f)
    hi_all = max(p_f)
    # Check Psi(t) - A1*t*(1-t) >= 0 on [lo_all, hi_all]
    qa = R + A1
    qb = S - A1
    qc = W
    if not quad_nonneg_on_interval(qa, qb, qc, lo_all, hi_all):
        return False, cost

    return True, cost


def find_exact_jq_cert(tt, fresh_i, d1_f, d2_f):
    p_f = exact_p_1fresh(tt, fresh_i, d1_f, d2_f)
    p = np.array([float(v) for v in p_f])
    d1, d2 = float(d1_f), float(d2_f)
    rho1, rho2 = 1.0 - 2 * d1, 1.0 - 2 * d2
    eta1, eta2, eta = rho1**2, rho2**2, (rho1 * rho2)**2

    if max(p_f) == min(p_f):
        return {
            "constant": True,
            "cost_num": 0, "cost_den": 1,
        }

    w_coord = [1.0 if i == fresh_i else eta2 for i in range(3)]
    best = None
    for perm in permutations(range(3)):
        a, b, c = perm
        wa, wb, wc = w_coord[a], w_coord[b], w_coord[c]
        cells = {(ua, ub): (min(p[(ua<<a)|(ub<<b)|(uc<<c)] for uc in range(2)),
                            max(p[(ua<<a)|(ub<<b)|(uc<<c)] for uc in range(2)))
                 for ua in range(2) for ub in range(2)}
        u1, u2, u3 = 1.0/eta1, 1.0/eta1, 1.0/eta
        ok = True
        for it in range(14):
            A_ub = []; b_ub = []
            r1 = np.zeros(12); r1[9] = 1.0; r1[10] = -1.0; A_ub.append(r1); b_ub.append(0.0)
            r2 = np.zeros(12); r2[10] = 1.0; r2[11] = -1.0; A_ub.append(r2); b_ub.append(0.0)
            for ua in range(2):
                for ub in range(2):
                    p0, p1 = cells[(ua, ub)]
                    ts = [p0] if abs(p1 - p0) < 1e-12 else np.linspace(p0, p1, 31)
                    for t in ts:
                        row = np.zeros(12); row[3*ua:3*ua+3] = [t*t, t, 1.0]
                        row[11] = -((1.0 - p0 - p1)*t + p0*p1 - t*(1.0 - t)); row[10] = -t*(1.0 - t)
                        A_ub.append(row); b_ub.append(0.0)
            for ua in range(2):
                lo = min(cells[(ua, 0)][0], cells[(ua, 1)][0]); hi = max(cells[(ua, 0)][1], cells[(ua, 1)][1])
                ts = [lo] if abs(hi - lo) < 1e-12 else np.linspace(lo, hi, 41)
                for t in ts:
                    row = np.zeros(12); row[6:9] = [t*t, t, 1.0]; row[3*ua:3*ua+3] = [-t*t, -t, -1.0]
                    row[10] = t*(1.0 - t); row[9] = -t*(1.0 - t)
                    A_ub.append(row); b_ub.append(0.0)
            for t in np.linspace(min(p), max(p), 51):
                row = np.zeros(12); row[6:9] = [-t*t, -t, -1.0]; row[9] = t*(1.0 - t)
                A_ub.append(row); b_ub.append(t*(1.0 - t))
            c_obj = np.zeros(12); c_obj[9] = -wa/(u1*u1); c_obj[10] = -wb/(u2*u2); c_obj[11] = -wc/(u3*u3)
            bounds = [(0,None),(None,None),(None,None)]*3 + [(1.0,1e4)]*3
            res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=bounds, method="highs")
            if not res.success:
                ok = False; break
            u1n, u2n, u3n = res.x[9], res.x[10], res.x[11]
            u1, u2, u3 = 0.4*u1 + 0.6*u1n, 0.4*u2 + 0.6*u2n, 0.4*u3 + 0.6*u3n
        if ok:
            cost = wa/u1n + wb/u2n + wc/u3n
            if best is None or cost < best[0]:
                best = (cost, perm, (1.0/u1n, 1.0/u2n, 1.0/u3n))

    assert best is not None and best[0] < 0.99995, f"No <1 cert for tt={tt}, fresh={fresh_i}: {best}"
    _, perm, (c1_0, c2_0, c3_0) = best
    a, b, c = perm
    cells = {(ua, ub): (min(p[(ua<<a)|(ub<<b)|(uc<<c)] for uc in range(2)),
                        max(p[(ua<<a)|(ub<<b)|(uc<<c)] for uc in range(2)))
             for ua in range(2) for ub in range(2)}

    # Slightly relax (c1, c2, c3) upward to clean rationals so we have strict positive quadratic margin!
    for bump in [1.00015, 1.0004, 1.001, 1.003]:
        c1_f = Fraction(c1_0 * bump).limit_denominator(10000)
        c2_f = min(c1_f, Fraction(c2_0 * bump).limit_denominator(10000))
        c3_f = min(c2_f, Fraction(c3_0 * bump).limit_denominator(10000))
        c1, c2, c3 = float(c1_f), float(c2_f), float(c3_f)
        A1, A2, A3 = 1.0/c1 - 1.0, 1.0/c2 - 1.0/c1, 1.0/c3 - 1.0/c2

        # Maximize uniform quadratic margin!
        A_ub = []; b_ub = []
        for ua in range(2):
            for ub in range(2):
                p0, p1 = cells[(ua, ub)]
                ts = [p0] if abs(p1 - p0) < 1e-12 else np.linspace(p0, p1, 61)
                for t in ts:
                    h_val = ((1.0 - p0 - p1)*t + p0*p1)/c3 - A3*t*(1.0 - t)
                    row = np.zeros(10); row[3*ua:3*ua+3] = [t*t, t, 1.0]; row[9] = 1.0
                    A_ub.append(row); b_ub.append(h_val)
        for ua in range(2):
            lo = min(cells[(ua, 0)][0], cells[(ua, 1)][0]); hi = max(cells[(ua, 0)][1], cells[(ua, 1)][1])
            ts = [lo] if abs(hi - lo) < 1e-12 else np.linspace(lo, hi, 81)
            for t in ts:
                row = np.zeros(10); row[6:9] = [t*t, t, 1.0]; row[3*ua:3*ua+3] = [-t*t, -t, -1.0]; row[9] = 1.0
                A_ub.append(row); b_ub.append(-A2*t*(1.0 - t))
        for t in np.linspace(min(p), max(p), 101):
            row = np.zeros(10); row[6:9] = [-t*t, -t, -1.0]; row[9] = 1.0
            A_ub.append(row); b_ub.append(-A1*t*(1.0 - t))
        bounds = [(0,None),(None,None),(None,None)]*3 + [(None,None)]
        c_obj = np.zeros(10); c_obj[9] = -1.0
        res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=bounds, method="highs")
        if not res.success or res.x[9] <= 0:
            continue
        sol = res.x[:9]
        for max_den in [10000, 100000, 1000000]:
            qf = [Fraction(float(v)).limit_denominator(max_den) for v in sol]
            # Ensure r0, r1, R >= 0
            for idx_r in [0, 3, 6]:
                if qf[idx_r] < 0:
                    qf[idx_r] = Fraction(0)
            ok, cost_f = verify_jq_exact(p_f, fresh_i, perm, c1_f, c2_f, c3_f, qf[0:3], qf[3:6], qf[6:9], d2_f)
            if ok and cost_f < 1:
                def fpair(fr): return [fr.numerator, fr.denominator]
                return {
                    "constant": False,
                    "perm": list(perm),
                    "c": [fpair(c1_f), fpair(c2_f), fpair(c3_f)],
                    "psi0": [fpair(v) for v in qf[0:3]],
                    "psi1": [fpair(v) for v in qf[3:6]],
                    "Psi": [fpair(v) for v in qf[6:9]],
                    "cost_float": float(cost_f),
                }
    raise RuntimeError(f"Failed to snap exact rational JQ cert for tt={tt}, fresh={fresh_i}")


def main():
    # Clean exact rationals:
    # d2 = 23/125 = 0.184 (rho2 = 79/125 = 0.632)
    # d1 = 26/625 = 0.0416 (rho1 = 573/625 = 0.9168)
    # => delta = 16431 / 78125 = 0.2103168 < 0.211324865!
    d1_f = Fraction(26, 625)
    d2_f = Fraction(23, 125)
    delta_f = d1_f + d2_f - 2 * d1_f * d2_f
    eta1 = (1 - 2 * d1_f) ** 2
    eta2 = (1 - 2 * d2_f) ** 2
    eta = eta1 * eta2
    e1_cost = 2 * eta
    e3_cost = (3 * eta + 2 * eta * eta1) / (1 + eta1)
    print(f"Generating pure exact-rational JQ certificates at:")
    print(f"  d1 = {d1_f} = {float(d1_f):.8f}")
    print(f"  d2 = {d2_f} = {float(d2_f):.8f}")
    print(f"  delta = {delta_f} = {float(delta_f):.8f} < delta_ES = 0.21132487")
    print(f"  E1 = {float(e1_cost):.8f}, E3 = {float(e3_cost):.8f}\n")

    good13 = [0, 1, 3, 6, 7, 15, 22, 23, 24, 27, 30, 60, 105]
    certs = {}
    worst = 0.0
    for tt in good13:
        row = []
        for j in range(3):
            c = find_exact_jq_cert(tt, j, d1_f, d2_f)
            certs[f"{tt}_{j}"] = c
            cf = 0.0 if c["constant"] else c["cost_float"]
            worst = max(worst, cf)
            row.append(f"j={j}:{cf:.6f}")
        print(f"  NPN {tt:3d}: " + "  ".join(row))

    # Also certify the 2 strong coordinates of tt=25 (j=0 and j=1)!
    row25 = []
    for j in [0, 1]:
        c = find_exact_jq_cert(25, j, d1_f, d2_f)
        certs[f"25_{j}"] = c
        cf = c["cost_float"]
        worst = max(worst, cf)
        row25.append(f"j={j}:{cf:.6f}")
    print(f"  NPN  25 (strong coords): " + "  ".join(row25))
    print(f"\nMAX exact rational cost across all 41 certified pairs: {worst:.8f} < 1!")

    out = {
        "d1": [d1_f.numerator, d1_f.denominator],
        "d2": [d2_f.numerator, d2_f.denominator],
        "delta": [delta_f.numerator, delta_f.denominator],
        "good13_npn": good13,
        "certs": certs,
    }
    out_path = "attempts/von-neumann-noisy-circuit-threshold/code/unlayered3/jq_certificates.json"
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
