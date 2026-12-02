"""Zero-dependency, 100% EXACT RATIONAL verifier for jq_certificates.json.

Uses ONLY Python standard library (json, fractions.Fraction, itertools).
Zero numpy, zero scipy, zero mpmath, zero floating-point rounding!

Independently verifies:
1. Partition of all 256 3-input Boolean functions into 14 NPN equivalence classes:
   - The 13 certified classes cover exactly 208/256 functions.
   - The sole uncertified class is tt=25 (48/256 functions), whose 2 strong
     coordinates (96 of its 144 (gate, fresh_coord) pairs) are ALSO certified.
2. Every Jensen-Quadratic Martingale-Variance KL-SDPI certificate in exact Q:
   - c1 >= c2 >= c3 > 0, r0 >= 0, r1 >= 0, R >= 0,
   - h_{ua,ub}(t) >= psi_{ua}(t) on [lo_{ua,ub}, hi_{ua,ub}],
   - psi_{ua}(t) - A2*t*(1-t) >= Psi(t) on [lo_{ua}, hi_{ua}],
   - Psi(t) >= A1*t*(1-t) on [lo_all, hi_all],
   - weighted cost c1*w_a + c2*w_b + c3*w_c < 1.
3. Merge bounds E1 = 2*eta < 1 and E3 = (3*eta + 2*eta*eta1)/(1 + eta1) < 1.
"""
from fractions import Fraction
from itertools import permutations, product
import json
import os


def to_frac(pair):
    return Fraction(pair[0], pair[1])


def exact_p_1fresh(tt, fresh_i, d1, d2):
    res = []
    bit = 1 << fresh_i
    for x in range(8):
        v0 = Fraction((tt >> x) & 1)
        v1 = Fraction((tt >> (x ^ bit)) & 1)
        val = (1 - d2) * v0 + d2 * v1
        res.append(val * (1 - d1) + (1 - val) * d1)
    return res


def quad_nonneg_on_interval(A, B, C, L, R):
    """Exact rational proof that q(t) = A*t^2 + B*t + C >= 0 for ALL t in [L, R]."""
    assert L <= R
    if A * L * L + B * L + C < 0:
        return False
    if A * R * R + B * R + C < 0:
        return False
    if A > 0:
        t_star = -B / (2 * A)
        if L < t_star < R:
            if A * t_star * t_star + B * t_star + C < 0:
                return False
    return True


def npn_classes_k3():
    seen = set()
    classes = {}
    for tt in range(256):
        if tt in seen:
            continue
        orbit = set()
        for perm in permutations(range(3)):
            for in_flip in product([0, 1], repeat=3):
                for out_flip in [0, 1]:
                    ntt = 0
                    for x in range(8):
                        bits = [(x >> i) & 1 for i in range(3)]
                        xb = [bits[perm[i]] ^ in_flip[i] for i in range(3)]
                        idx = xb[0] | (xb[1] << 1) | (xb[2] << 2)
                        val = ((tt >> idx) & 1) ^ out_flip
                        ntt |= val << x
                    orbit.add(ntt)
        rep = min(orbit)
        classes[rep] = orbit
        seen |= orbit
    return classes


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    data = json.load(open(os.path.join(here, "jq_certificates.json")))
    d1 = to_frac(data["d1"])
    d2 = to_frac(data["d2"])
    delta = to_frac(data["delta"])
    assert delta == d1 + d2 - 2 * d1 * d2, "delta != d1 + d2 - 2*d1*d2"
    assert Fraction(0) < d1 < Fraction(1, 2) and Fraction(0) < d2 < Fraction(1, 2)
    # Check delta < (1 - 1/sqrt(3))/2  <=>  3*(1 - 2*delta)^2 > 1
    eta1 = (1 - 2 * d1) ** 2
    eta2 = (1 - 2 * d2) ** 2
    eta = (1 - 2 * delta) ** 2
    assert eta == eta1 * eta2
    assert 3 * eta > 1, "delta does not strictly beat Evans-Schulman!"

    e1 = 2 * eta
    e3 = (3 * eta + 2 * eta * eta1) / (1 + eta1)
    assert e1 < 1 and e3 < 1

    classes = npn_classes_k3()
    assert len(classes) == 14 and sum(len(v) for v in classes.values()) == 256
    good13 = data["good13_npn"]
    assert set(good13) == set(classes.keys()) - {25}
    covered_gates = sum(len(classes[r]) for r in good13)
    assert covered_gates == 208 and len(classes[25]) == 48

    max_cost = Fraction(0)
    checked = 0
    for tt in good13 + [25]:
        coords = [0, 1, 2] if tt != 25 else [0, 1]
        for j in coords:
            key = f"{tt}_{j}"
            cert = data["certs"][key]
            p = exact_p_1fresh(tt, j, d1, d2)
            if cert["constant"]:
                assert min(p) == max(p), f"Claimed constant but non-constant: {key}"
                cost = Fraction(0)
            else:
                perm = cert["perm"]
                assert sorted(perm) == [0, 1, 2]
                a, b, c = perm
                c1, c2, c3 = [to_frac(v) for v in cert["c"]]
                assert c1 >= c2 >= c3 > 0, f"Invalid c ordering: {key}"
                psi0 = [to_frac(v) for v in cert["psi0"]]
                psi1 = [to_frac(v) for v in cert["psi1"]]
                Psi = [to_frac(v) for v in cert["Psi"]]
                r0, s0, w0 = psi0
                r1, s1, w1 = psi1
                R, S, W = Psi
                assert r0 >= 0 and r1 >= 0 and R >= 0, f"Non-convex quadratic: {key}"

                A1 = Fraction(1) / c1 - 1
                A2 = Fraction(1) / c2 - Fraction(1) / c1
                A3 = Fraction(1) / c3 - Fraction(1) / c2
                psis = [psi0, psi1]

                cells = {}
                for ua in range(2):
                    for ub in range(2):
                        v0 = p[(ua << a) | (ub << b) | (0 << c)]
                        v1 = p[(ua << a) | (ub << b) | (1 << c)]
                        lo, hi = (v0, v1) if v0 <= v1 else (v1, v0)
                        cells[(ua, ub)] = (lo, hi)
                        ru, su, wu = psis[ua]
                        qa = A3 - ru
                        qb = (1 - lo - hi) / c3 - A3 - su
                        qc = lo * hi / c3 - wu
                        assert quad_nonneg_on_interval(qa, qb, qc, lo, hi), f"Level-2 fail {key} cell ({ua},{ub})"

                for ua in range(2):
                    lo = min(cells[(ua, 0)][0], cells[(ua, 1)][0])
                    hi = max(cells[(ua, 0)][1], cells[(ua, 1)][1])
                    ru, su, wu = psis[ua]
                    qa = ru + A2 - R
                    qb = su - A2 - S
                    qc = wu - W
                    assert quad_nonneg_on_interval(qa, qb, qc, lo, hi), f"Level-1 fail {key} ua={ua}"

                qa = R + A1
                qb = S - A1
                qc = W
                assert quad_nonneg_on_interval(qa, qb, qc, min(p), max(p)), f"Level-0 fail {key}"

                w_coord = [Fraction(1) if i == j else eta2 for i in range(3)]
                cost = c1 * w_coord[a] + c2 * w_coord[b] + c3 * w_coord[c]
                assert cost < 1, f"Cost >= 1 for {key}: {float(cost)}"

            if cost > max_cost:
                max_cost = cost
            checked += 1

    print("=" * 72)
    print("EXACT RATIONAL VERIFICATION PASSED (ZERO FLOATS, ZERO DEPENDENCIES!)")
    print("=" * 72)
    print(f"  d1    = {d1} ({float(d1):.10f})")
    print(f"  d2    = {d2} ({float(d2):.10f})")
    print(f"  delta = {delta} ({float(delta):.10f}) < (3 - sqrt(3))/6 = 0.2113248654...")
    print(f"  3*eta = {3*eta} ({float(3*eta):.10f}) > 1")
    print(f"  E1    = {float(e1):.10f} < 1")
    print(f"  E3    = {float(e3):.10f} < 1")
    print(f"  NPN classes unconditionally certified: 13/14 ({covered_gates}/256 gates)")
    print(f"  Total (NPN_rep, fresh_coord) certificates verified: {checked} (39 + 2 strong coords of tt=25)")
    print(f"  Worst exact cost gamma = {float(max_cost):.10f} < 1 (exact margin 1 - gamma = {float(1 - max_cost):.3e})")


if __name__ == "__main__":
    main()
