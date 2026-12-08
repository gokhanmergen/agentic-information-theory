"""ZERO-DEPENDENCY, 100% EXACT RATIONAL verifier for copos_certificates.json.

Uses ONLY Python standard library (fractions.Fraction, itertools, json, os).
Zero numpy, zero scipy, zero mpmath, zero floating-point arithmetic in any check!

Independently verifies from scratch:
1. Theorem 2 (Layered general 3-input circuits, ALL 256 gates):
   delta0 = 9293/50000 = 0.18586 (closes 57.02% of gap from Evans-Schulman to 1/6).
   - Partitions all 256 3-input Boolean functions into 14 NPN equivalence classes.
   - Verifies exact rational 4-term symmetric identity for MAJ_3 (tt=23) on all 8 inputs,
     with exact rational cost < 1 and valid BSC parameters q, d_tilde in [0, 1/2].
   - Verifies exact rational 8x8 copositive splitting M = P + N (N >= 0 entrywise,
     exact rational LDL^T Cholesky of P with all 8 pivots D_k > 0, sum(alpha) <= 1,
     weighted cost sum(|A|*alpha_A) < 1) for all 13 other NPN classes (248/256 gates).
   - Verifies E1 = 2*eta < 1 and E3 = (5/2)*eta < 1.

2. Theorem 3 (Layered general MAJ_3 circuits via 2-layer credit-graph peeling):
   delta0 = 3689/20000 = 0.18445 (closes 60.17% of gap to 1/6; breaks 1-layer barrier 0.185851).
   - Verifies exact rational 1-layer MAJ_3 identity on all 8 inputs -> exact c1, p_u, p_triple.
   - Verifies exact rational 6-bucket 2-layer MAJ_3 convex mixture identity on ALL 512 inputs
     in {0,1}^9 (error = 0/1 identically!), valid BSC parameters, and exact c2 < 1.
   - Verifies exact rational 4x4 copositive certificate for 2-fresh AND_2 (exact LDL^T D_k > 0,
     N >= 0, sum(alpha) <= 1) -> exact c_and2.
   - Verifies exact rational 8x8 copositive certificate for 2-fresh MAJ_3 with shared weight
     w_sh = eta + max(eta, 4*eta - 1, c_and2) - 1 -> exact c_2f and credit kappa = (1 - c_2f)/2 > 0.
   - Verifies all credit-graph balance inequalities in exact Q:
     * Rule 0/1: 2*eta < 1, (9/4)*eta < 1, (7/3)*eta < 1, 2*eta + kappa < 1, (7/3)*eta + kappa < 1;
     * Rule 3(i)/(iii): (c1 - 1) - p_u * kappa < 0;
     * Rule 3(ii): (c1 - 1) - p_triple * (2*kappa) < 0;
     * Rule 3(iv): (c1 - 1)*(1 + p_u) - p_u^2 * (2*kappa) < 0;
     * Rule 3(v): c2 < 1.

3. Theorem 4 (Unlayered general 2-input circuits, ALL 16 gates):
   delta0 = 3473/25000 = 0.13892 < 0.1418324 < 1/2 - 1/(2*sqrt(2)).
   - Verifies delta0 = d1 + d2 - 2*d1*d2, 2*eta > 1 (strictly beats Evans-Schulman).
   - Verifies exact rational 4x4 copositive certificate for 1-fresh AND_2 (8/16 gates),
     plus exact bounds for constant (2), unary (4), and XOR_2/XNOR_2 (2) = all 16/16 gates.
   - Verifies E1 = eta < 1 and E3 = (2*eta + eta*eta1)/(1 + eta1) < 1.

4. Theorem 5b (Exact 1-layer MAJ_3 uniform-q barrier check):
   - Verifies (9/4)*rho^2 + (3/4)*rho^6 = 1 + 16/243 at delta = 1/6 and > 1 at delta = 1759/10000.
"""
from fractions import Fraction
from itertools import permutations, product
import json
import os

SUBSETS = [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]


def to_frac(pair):
    return Fraction(pair[0], pair[1])


def exact_ldlt_positive(P):
    """Exact rational LDL^T Cholesky check: returns (ok, min_pivot)."""
    n = len(P)
    for i in range(n):
        for j in range(n):
            assert P[i][j] == P[j][i], "Matrix not symmetric"
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = P[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if s <= 0:
            return False, s
        D[j] = s
        L[j][j] = Fraction(1)
        for i in range(j + 1, n):
            L[i][j] = (P[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    return True, min(D)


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


def exact_p_3fresh(tt: int, d: Fraction):
    res = []
    for x in range(8):
        val = Fraction(0)
        for e in range(8):
            wt = bin(e).count("1")
            val += (d ** wt) * ((1 - d) ** (3 - wt)) * ((tt >> (x ^ e)) & 1)
        res.append(val)
    return res


def exact_p_2fresh_maj3(d: Fraction):
    res = []
    for x in range(8):
        x0, x1, x2 = x & 1, (x >> 1) & 1, (x >> 2) & 1
        val = Fraction(0)
        for e1 in (0, 1):
            for e2 in (0, 1):
                pr = (d if e1 else 1 - d) * (d if e2 else 1 - d)
                if x0 + (x1 ^ e1) + (x2 ^ e2) >= 2:
                    val += pr
        res.append(val)
    return res


def verify_copos_8(p_f, weights_f, cert, label):
    if cert["constant"]:
        assert min(p_f) == max(p_f), f"{label}: claimed constant but non-constant"
        return Fraction(0), None
    al_f = [to_frac(a) for a in cert["alphas"]]
    assert len(al_f) == 7
    assert all(a > 0 for a in al_f), f"{label}: non-positive alpha"
    assert sum(al_f) <= 1, f"{label}: sum(alpha) > 1"

    zw_f = [to_frac(c) for c in cert["w_coeffs"]]
    assert len(zw_f) == 12
    # Reconstruct w_list_f strictly as functions of u_A for each A in SUBSETS
    w_list_f = [[Fraction(0)] * 8 for _ in range(7)]
    idx = 0
    for k, sub in enumerate(SUBSETS[:6]):
        if len(sub) == 1:
            j = sub[0]
            c = zw_f[idx]
            idx += 1
            for x in range(8):
                if (x >> j) & 1:
                    w_list_f[k][x] = c
        else:
            j1, j2 = sub
            c01, c10, c11 = zw_f[idx], zw_f[idx + 1], zw_f[idx + 2]
            idx += 3
            for x in range(8):
                b1, b2 = (x >> j1) & 1, (x >> j2) & 1
                if b1 == 0 and b2 == 1:
                    w_list_f[k][x] = c01
                elif b1 == 1 and b2 == 0:
                    w_list_f[k][x] = c10
                elif b1 == 1 and b2 == 1:
                    w_list_f[k][x] = c11
    # Verify subset-measurability of w_0 .. w_5 explicitly
    for k, sub in enumerate(SUBSETS[:6]):
        for x in range(8):
            for y in range(8):
                if all(((x >> j) & 1) == ((y >> j) & 1) for j in sub):
                    assert w_list_f[k][x] == w_list_f[k][y], f"{label}: w_{k} not A-measurable"
    # w_6 ensures sum_A w_A(x) = p(x) - p(0) identically
    for x in range(8):
        w_list_f[6][x] = (p_f[x] - p_f[0]) - sum(w_list_f[k][x] for k in range(6))
        assert sum(w_list_f[k][x] for k in range(7)) == p_f[x] - p_f[0]

    # Build M
    M = [[(p_f[u] + p_f[v]) / 2 - p_f[u] * p_f[v] for v in range(8)] for u in range(8)]
    for k in range(7):
        wk = w_list_f[k]
        inv_2a = Fraction(1, 2) / al_f[k]
        for u in range(8):
            for v in range(8):
                df = wk[u] - wk[v]
                M[u][v] -= df * df * inv_2a

    # Build N >= 0
    triu = [(u, v) for u in range(8) for v in range(u, 8)]
    assert len(cert["N_triu"]) == len(triu)
    N = [[Fraction(0)] * 8 for _ in range(8)]
    for (u, v), val_pair in zip(triu, cert["N_triu"]):
        val = to_frac(val_pair)
        assert val >= 0, f"{label}: negative entry in N"
        N[u][v] = val
        N[v][u] = val

    # Check P = M - N is strictly positive definite via exact LDL^T
    P = [[M[u][v] - N[u][v] for v in range(8)] for u in range(8)]
    ok, min_piv = exact_ldlt_positive(P)
    assert ok, f"{label}: LDL^T failed (pivot={min_piv})"

    cost = sum(a * w for a, w in zip(al_f, weights_f))
    return cost, min_piv


def verify_copos_4(p_f, weights_f, cert, label):
    al_f = [to_frac(a) for a in cert["alphas"]]
    assert len(al_f) == 3
    assert all(a > 0 for a in al_f), f"{label}: non-positive alpha"
    assert sum(al_f) <= 1, f"{label}: sum(alpha) > 1"

    v0 = to_frac(cert["v0"])
    v1 = to_frac(cert["v1"])
    w0 = [Fraction(0), v0, Fraction(0), v0]
    w1 = [Fraction(0), Fraction(0), v1, v1]
    w01 = [(p_f[x] - p_f[0]) - w0[x] - w1[x] for x in range(4)]
    for x in range(4):
        assert w0[x] + w1[x] + w01[x] == p_f[x] - p_f[0]

    M = [[(p_f[u] + p_f[v]) / 2 - p_f[u] * p_f[v] for v in range(4)] for u in range(4)]
    for ak, wk in zip(al_f, [w0, w1, w01]):
        inv_2a = Fraction(1, 2) / ak
        for u in range(4):
            for v in range(4):
                df = wk[u] - wk[v]
                M[u][v] -= df * df * inv_2a

    triu = [(u, v) for u in range(4) for v in range(u, 4)]
    assert len(cert["N_triu"]) == len(triu)
    N = [[Fraction(0)] * 4 for _ in range(4)]
    for (u, v), val_pair in zip(triu, cert["N_triu"]):
        val = to_frac(val_pair)
        assert val >= 0, f"{label}: negative entry in N"
        N[u][v] = val
        N[v][u] = val

    P = [[M[u][v] - N[u][v] for v in range(4)] for u in range(4)]
    ok, min_piv = exact_ldlt_positive(P)
    assert ok, f"{label}: LDL^T failed (pivot={min_piv})"

    cost = sum(a * w for a, w in zip(al_f, weights_f))
    return cost, min_piv


def verify_1layer_maj3(d: Fraction, s: Fraction):
    """Exact verification of the 4-term symmetric identity for 3-fresh MAJ_3 on all 8 inputs."""
    rho = 1 - 2 * d
    p_amp = Fraction(3, 2) * rho * (1 - rho ** 2)
    assert p_amp <= s <= 1 - rho ** 3, "Invalid s range for 1-layer MAJ_3"
    q = (1 - p_amp / s) / 2
    d_tilde = (1 - (rho ** 3) / (1 - s)) / 2
    assert 0 <= q <= Fraction(1, 2) and 0 <= d_tilde <= Fraction(1, 2)

    p_true = exact_p_3fresh(23, d)
    # Note: tt=23 is inverted MAJ_3 (1 iff weight <= 1); use MAJ_3 (tt=232: 1 iff weight >= 2)
    p_maj = exact_p_3fresh(232, d)
    for x in range(8):
        b0, b1, b2 = x & 1, (x >> 1) & 1, (x >> 2) & 1
        maj = 1 if (b0 + b1 + b2) >= 2 else 0
        lhs = p_maj[x]
        rhs = (
            (s / 3) * sum((1 - q) if bj else q for bj in (b0, b1, b2))
            + (1 - s) * ((1 - d_tilde) if maj else d_tilde)
        )
        assert lhs == rhs, f"1-layer MAJ_3 identity mismatch at x={x}"
    # Verify tt=23 is exact complement of tt=232
    for x in range(8):
        assert p_true[x] == 1 - p_maj[x]

    c1 = (p_amp ** 2) / s + 3 * (rho ** 6) / (1 - s)
    p_u = c1 / 3
    p_triple = (rho ** 6) / (1 - s)
    # Verify sum of probabilities <= 1:
    sum_probs = s * ((1 - 2 * q) ** 2) + (1 - s) * ((1 - 2 * d_tilde) ** 2)
    assert sum_probs == (p_amp ** 2) / s + (rho ** 6) / (1 - s) <= 1
    return c1, p_u, p_triple


def verify_2layer_maj3(d: Fraction, s_list):
    """Exact verification of the 6-bucket 2-layer MAJ_3 identity on ALL 512 inputs in {0,1}^9."""
    assert len(s_list) == 6 and sum(s_list) == 1
    rho = 1 - 2 * d
    a = Fraction(3, 2) * (rho ** 2) * (1 - rho ** 2)
    b = rho ** 4
    B0 = a + b
    amps = [
        Fraction(3, 2) * a * (1 - B0 ** 2),
        Fraction(3, 2) * b * (1 - B0 ** 2),
        a ** 3,
        3 * (a ** 2) * b,
        3 * a * (b ** 2),
        b ** 3,
    ]
    wts = [1, 3, 3, 5, 7, 9]
    for sk, am in zip(s_list, amps):
        assert sk >= am and sk > 0, "Invalid 2-layer bucket probability"

    # Precompute exact 1-layer noisy MAJ_3 block bias (with input BSC(d) and output BSC(d))
    block_bias = {}
    for g in product((0, 1), repeat=3):
        prob = Fraction(0)
        for e in product((0, 1), repeat=3):
            pr = (d if e[0] else 1 - d) * (d if e[1] else 1 - d) * (d if e[2] else 1 - d)
            if (g[0] ^ e[0]) + (g[1] ^ e[1]) + (g[2] ^ e[2]) >= 2:
                prob += pr
        prob_out = prob * (1 - d) + (1 - prob) * d
        block_bias[g] = 2 * prob_out - 1

    def maj3(x, y, z):
        return 1 if (x + y + z) >= 2 else 0

    def pm(bit):
        return 1 if bit == 1 else -1

    p1, p3g, p3c, p5, p7, p9 = amps
    for bits in product((0, 1), repeat=9):
        g0, g1, g2 = bits[0:3], bits[3:6], bits[6:9]
        m0, m1, m2 = block_bias[g0], block_bias[g1], block_bias[g2]
        true_bias = (m0 + m1 + m2 - m0 * m1 * m2) / 2
        M0, M1, M2 = maj3(*g0), maj3(*g1), maj3(*g2)
        mix_bias = (
            (p1 / 9) * sum(pm(bit) for bit in bits)
            + (p3g / 3) * (pm(M0) + pm(M1) + pm(M2))
            + (p3c / 27) * sum(pm(maj3(g0[i], g1[j], g2[k])) for i in range(3) for j in range(3) for k in range(3))
            + (p5 / 27) * (
                sum(pm(maj3(g0[i], g1[j], M2)) for i in range(3) for j in range(3))
                + sum(pm(maj3(g0[i], M1, g2[k])) for i in range(3) for k in range(3))
                + sum(pm(maj3(M0, g1[j], g2[k])) for j in range(3) for k in range(3))
            )
            + (p7 / 9) * (
                sum(pm(maj3(g0[i], M1, M2)) for i in range(3))
                + sum(pm(maj3(M0, g1[j], M2)) for j in range(3))
                + sum(pm(maj3(M0, M1, g2[k])) for k in range(3))
            )
            + p9 * pm(maj3(M0, M1, M2))
        )
        assert true_bias == mix_bias, f"2-layer MAJ_3 mismatch at {bits}"

    # Verify sum of contraction probabilities <= 1 and exact weighted cost c2 < 1
    sum_probs = sum((am ** 2) / sk for am, sk in zip(amps, s_list))
    assert sum_probs <= 1, "2-layer sum of branch probabilities > 1"
    c2 = sum(((am ** 2) / sk) * w for am, sk, w in zip(amps, s_list, wts))
    return c2


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    data = json.load(open(os.path.join(here, "copos_certificates.json")))

    classes = npn_classes_k3()
    assert len(classes) == 14 and sum(len(v) for v in classes.values()) == 256

    # =========================================================================
    # VERIFY THEOREM 2: Layered general 3-input circuits (ALL 256 gates)
    # =========================================================================
    t2 = data["theorem2_layered_all256"]
    d2 = to_frac(t2["delta"])
    eta2 = (1 - 2 * d2) ** 2
    assert Fraction(1, 6) < d2 and 3 * eta2 > 1, "Thm 2 delta not in (1/6, delta_ES)"
    assert 2 * eta2 < 1 and Fraction(5, 2) * eta2 < 1, "Thm 2 E1/E3 failed"

    s2 = to_frac(t2["maj3_s"])
    c_maj2, _, _ = verify_1layer_maj3(d2, s2)
    assert c_maj2 < 1, f"Thm 2 MAJ_3 cost >= 1: {c_maj2}"

    w3_f = [Fraction(len(sub)) for sub in SUBSETS]
    max_other_cost = Fraction(0)
    min_piv_t2 = None
    for tt in sorted(classes.keys()):
        if tt == 23:
            continue
        p_f = exact_p_3fresh(tt, d2)
        cost, mp = verify_copos_8(p_f, w3_f, t2["copos_certs"][str(tt)], f"Thm2 tt={tt}")
        assert cost < 1, f"Thm 2 tt={tt} cost >= 1"
        if cost > max_other_cost:
            max_other_cost = cost
        if mp is not None and (min_piv_t2 is None or mp < min_piv_t2):
            min_piv_t2 = mp

    # =========================================================================
    # VERIFY THEOREM 3: Layered general MAJ_3 circuits (2-layer credit-graph)
    # =========================================================================
    t3 = data["theorem3_layered_maj3"]
    d3 = to_frac(t3["delta"])
    eta3 = (1 - 2 * d3) ** 2
    assert Fraction(1, 6) < d3 and 3 * eta3 > 1
    assert 2 * eta3 < 1 and Fraction(9, 4) * eta3 < 1 and Fraction(7, 3) * eta3 < 1

    c1_3, pu_3, p_triple_3 = verify_1layer_maj3(d3, to_frac(t3["s1"]))
    c2_3 = verify_2layer_maj3(d3, [to_frac(sk) for sk in t3["s_2layer"]])
    assert c2_3 < 1, f"Thm 3 c2 >= 1: {c2_3}"

    p_and4 = [d3 ** 2, d3 * (1 - d3), d3 * (1 - d3), (1 - d3) ** 2]
    c_and2, mp_and2 = verify_copos_4(
        p_and4, [Fraction(1), Fraction(1), Fraction(2)], t3["cert_2fresh_and2"], "Thm3 2-fresh AND_2"
    )
    eff_E1 = max(eta3, 4 * eta3 - 1, c_and2)
    w_sh = eta3 + eff_E1 - 1

    p_maj2 = exact_p_2fresh_maj3(d3)
    w_maj2 = [sum(w_sh if j == 0 else Fraction(1) for j in sub) for sub in SUBSETS]
    c_2f, mp_maj2 = verify_copos_8(p_maj2, w_maj2, t3["cert_2fresh_maj3"], "Thm3 2-fresh MAJ_3")
    assert c_2f < 1
    kappa = (1 - c_2f) / 2
    assert kappa > 0

    # Credit-graph inequalities (exact rational!)
    assert 2 * eta3 + kappa < 1, "Singleton/m>=2 B-parent credit balance failed"
    assert Fraction(7, 3) * eta3 + kappa < 1, "Component m>=3 credit balance failed"
    net_i_iii = (c1_3 - 1) - pu_3 * kappa
    net_ii = (c1_3 - 1) - p_triple_3 * (2 * kappa)
    net_iv = (c1_3 - 1) * (1 + pu_3) - (pu_3 ** 2) * (2 * kappa)
    assert net_i_iii < 0, f"Rule 3(i)/(iii) failed: {net_i_iii}"
    assert net_ii < 0, f"Rule 3(ii) failed: {net_ii}"
    assert net_iv < 0, f"Rule 3(iv) failed: {net_iv}"

    # =========================================================================
    # VERIFY THEOREM 4: Unlayered general 2-input circuits (ALL 16 gates)
    # =========================================================================
    t4 = data["theorem4_unlayered_k2"]
    d1_k2 = to_frac(t4["d1"])
    d2_k2 = to_frac(t4["d2"])
    d_k2 = to_frac(t4["delta"])
    assert d_k2 == d1_k2 + d2_k2 - 2 * d1_k2 * d2_k2
    assert 0 < d1_k2 < Fraction(1, 2) and 0 < d2_k2 < Fraction(1, 2)
    eta1_k2 = (1 - 2 * d1_k2) ** 2
    eta2_k2 = (1 - 2 * d2_k2) ** 2
    eta_k2 = eta1_k2 * eta2_k2
    assert eta_k2 == (1 - 2 * d_k2) ** 2
    assert 2 * eta_k2 > 1, "Thm 4 does not strictly beat Evans-Schulman for K=2"
    assert eta_k2 < 1, "Thm 4 E1 failed"
    e3_k2 = (2 * eta_k2 + eta_k2 * eta1_k2) / (1 + eta1_k2)
    assert e3_k2 < 1, "Thm 4 E3 failed"
    # Check XOR_2 (2 gates): cost = eta_k2 * (1 + eta2_k2) < 1; unary (4 gates): eta_k2 < 1; const (2 gates): 0
    xor2_cost = eta_k2 * (1 + eta2_k2)
    assert xor2_cost < 1, "Thm 4 XOR_2 failed"
    # Check AND_2-type (8 gates): 4x4 copositive certificate
    p_k2 = [d1_k2, d1_k2, d_k2, 1 - d_k2]
    w_k2 = [Fraction(1), eta2_k2, 1 + eta2_k2]
    c_and_k2, mp_k2 = verify_copos_4(p_k2, w_k2, t4["cert_1fresh_and2"], "Thm4 1-fresh AND_2")
    assert c_and_k2 < 1, f"Thm 4 AND_2 cost >= 1: {c_and_k2}"

    # =========================================================================
    # VERIFY THEOREM 5b: Exact 1-layer MAJ_3 uniform-q lower bound
    # =========================================================================
    rho_16 = Fraction(2, 3)
    lb_16 = Fraction(9, 4) * (rho_16 ** 2) + Fraction(3, 4) * (rho_16 ** 6)
    assert lb_16 == Fraction(259, 243)  # 1 + 16/243 > 1
    d_bar = Fraction(1759, 10000)
    rho_bar = 1 - 2 * d_bar
    lb_bar = Fraction(9, 4) * (rho_bar ** 2) + Fraction(3, 4) * (rho_bar ** 6)
    assert lb_bar > 1

    print("=" * 76)
    print("ALL EXACT RATIONAL COPOSITIVE & 2-LAYER CERTIFICATES VERIFIED (ZERO FLOATS!)")
    print("=" * 76)
    print(f"[Theorem 2] Layered ALL 256 3-input gates: delta0 = {d2} ({float(d2):.6f})")
    print(f"  - MAJ_3 (tt=23) exact 4-term cost      = {float(c_maj2):.8f} < 1")
    print(f"  - Other 13 NPN classes (248/256 gates) = max {float(max_other_cost):.8f} < 1 (min LDL^T pivot = {float(min_piv_t2):.2e})")
    print(f"  - E1 = {float(2*eta2):.6f} < 1, E3 = {float(Fraction(5,2)*eta2):.6f} < 1")
    print(f"[Theorem 3] Layered MAJ_3 (2-layer credit-graph): delta0 = {d3} ({float(d3):.6f})")
    print(f"  - 1-layer c1 = {float(c1_3):.6f}, 2-layer c2 (all 512 inputs exact!) = {float(c2_3):.6f} < 1")
    print(f"  - 2-fresh AND_2 = {float(c_and2):.6f} (piv {float(mp_and2):.2e}), 2-fresh MAJ_3 = {float(c_2f):.6f} (piv {float(mp_maj2):.2e})")
    print(f"  - kappa = {float(kappa):.6f}, comp3 = {float(Fraction(7,3)*eta3+kappa-1):+.6f} < 0")
    print(f"  - net_i_iii = {float(net_i_iii):+.6f} < 0, net_ii = {float(net_ii):+.6f} < 0, net_iv = {float(net_iv):+.6f} < 0")
    print(f"[Theorem 4] Unlayered ALL 16 2-input gates: delta0 = {d_k2} ({float(d_k2):.7f})")
    print(f"  - 1-fresh AND_2 (4x4 copos) = {float(c_and_k2):.6f} < 1 (piv {float(mp_k2):.2e}), XOR_2 = {float(xor2_cost):.6f} < 1")
    print(f"  - E1 = {float(eta_k2):.6f} < 1, E3 = {float(e3_k2):.6f} < 1, 2*eta = {float(2*eta_k2):.6f} > 1")
    print(f"[Theorem 5b] 1-layer MAJ_3 uniform-q barrier: at 1/6 = {lb_16} ({float(lb_16):.6f}); at 0.1759 = {float(lb_bar):.6f} > 1")


if __name__ == "__main__":
    main()
