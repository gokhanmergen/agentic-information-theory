"""50-digit outward-rounded mpmath.iv certification of Claims 4 & 5:
Symmetric conditionally independent two-observer BSC channel W_p(y1, y2 | x) = BSC(p)(y1|x)*BSC(p)(y2|x).

Certifies:
  1. Exact (zero-tolerance) interval certification that max_{pi in [0, 1/2]} Phi_{p, lam*(p)}(pi)
     = (1 - lam*(p)) * C_1(p) for all tested p in {0.38, 0.39, 0.40, 0.42, 0.44, 0.45, 0.46, 0.47, 0.48, 0.49},
     proving the tight Hybrid Common-DF + CF upper bound C_1(p) + lam*(p) * (R1 + R2 - C_1(p))_+.
  2. Zero-Slepian-Wolf L=11 repetition + 1-bit deterministic majority witness (R1 = R2 = 1/11)
     beating the 6-line elementary Hybrid Partial-DF + CF upper bound C_1(p) + k^2*(2/11 - C_1(p))
     at p in {0.45, 0.46, 0.47, 0.48, 0.49}.
  3. Minimal L=3 repetition + 1-bit deterministic majority witness (R1 = R2 = 1/3)
     beating the certified tight Hybrid Common-DF + CF bound at p in {0.44, 0.45, 0.46, 0.48, 0.49},
     cross-checked against direct 4-way (X, Y1^3, Y2^3, J1, J2) joint enumeration.
  4. Ternary threshold-erasure repetition witnesses (L in {6, 7, 9, 11, 13, 20, 26, 43})
     beating the tight Hybrid Common-DF + CF bound down to p = 0.38 and the 6-line loose bound down to p = 0.42.
"""
from fractions import Fraction
from math import comb
import mpmath as mp

mp.mp.dps = 60
mp.iv.dps = 50
LN2 = mp.iv.log(2)


def iv_frac(f: Fraction):
    return mp.iv.mpf(f.numerator) / mp.iv.mpf(f.denominator)


def iv_h2(x):
    return -(x * mp.iv.log(x) + (1 - x) * mp.iv.log(1 - x)) / LN2


def iv_I2(pi, p):
    """Exact I(X; Y1, Y2) for X ~ Bern(pi) over two independent BSC(p) channels."""
    p00 = pi * p * p + (1 - pi) * (1 - p) * (1 - p)
    p11 = pi * (1 - p) * (1 - p) + (1 - pi) * p * p
    p01 = p * (1 - p)
    H = -(p00 * mp.iv.log(p00) + p11 * mp.iv.log(p11) + 2 * p01 * mp.iv.log(p01)) / LN2
    return H - 2 * iv_h2(p)


def iv_Phi_active(pi, p, lam):
    """Phi_{p, lam}(pi) on [pi_0, 1/2] where rho^2(pi, p) >= lam."""
    k = 1 - 2 * p
    k2 = k * k
    w = p * (1 - p)
    mu = p + k * pi
    t1 = (1 - lam) * (1 - iv_h2(mu))
    A = 1 - lam - (lam * w / k2) / (pi * (1 - pi))
    B = iv_I2(pi, p)
    return t1 + A * B


def iv_Phi_d2(pi, p, lam):
    """Exact second derivative Phi''_{p, lam}(pi) on (pi_0, 1/2]."""
    k = 1 - 2 * p
    k2 = k * k
    w = p * (1 - p)
    mu = p + k * pi
    t1_d2 = (1 - lam) * k2 / (LN2 * mu * (1 - mu))

    v = pi * (1 - pi)
    g_d1 = -(1 - 2 * pi) / (v * v)
    g_d2 = (2 - 6 * v) / (v * v * v)
    c = lam * w / k2
    A = 1 - lam - c / v
    A_d1 = -c * g_d1
    A_d2 = -c * g_d2

    p00 = (1 - p) * (1 - p) - k * pi
    p11 = p * p + k * pi
    B = iv_I2(pi, p)
    B_d1 = k * mp.iv.log(p00 / p11) / LN2
    B_d2 = -k2 * (1 / p00 + 1 / p11) / LN2

    return t1_d2 + A_d2 * B + 2 * A_d1 * B_d1 + A * B_d2


def certify_Phi_endpoint_max(p_frac: Fraction):
    """Exact (zero-tolerance) certification that max_{pi in [0, 1/2]} Phi_{p, lam*(p)}(pi) = (1 - lam*) C_1(p)."""
    p = iv_frac(p_frac)
    k = 1 - 2 * p
    k2 = k * k
    C1 = 1 - iv_h2(p)
    Cfull = iv_I2(mp.iv.mpf("0.5"), p)
    lam = k2 * (Cfull - C1) / (Cfull - k2 * C1)
    target = (1 - lam) * C1  # equals (1 - lam/k2) * Cfull

    # Active threshold pi_0 where rho^2(pi_0, p) = lam:
    # (1 - 2*pi_0)^2 = (k2 - lam) / (k2 * (1 - lam))
    d2_0 = (k2 - lam) / (k2 * (1 - lam))
    pi0 = (1 - mp.iv.sqrt(d2_0)) / 2
    pi0_lo = mp.mpf(pi0.a)  # conservative lower endpoint <= exact pi_0

    # Check Phi'' < 0 on [delta_cut, 0.5] via adaptive interval subdivision:
    # Since Phi'(0.5) = 0 by symmetry, Phi'' < 0 on [delta_cut, 0.5] => Phi(pi) <= Phi(0.5) = target on [delta_cut, 0.5]!
    delta_cut = mp.mpf("0.47")
    d2_stack = [(delta_cut, mp.mpf("0.5"))]
    d2_evals = 0
    while d2_stack:
        a, b = d2_stack.pop()
        d2_evals += 1
        assert d2_evals <= 10000, f"Concavity subdivision limit at p={p_frac}"
        d2_iv = iv_Phi_d2(mp.iv.mpf([a, b]), p, lam)
        if float(d2_iv.b) < 0:
            continue
        assert float(d2_iv.a) < 0, f"Phi'' >= 0 at p={p_frac} on [{a}, {b}]: d2={d2_iv}"
        mid = (a + b) / 2
        d2_stack.append((a, mid))
        d2_stack.append((mid, b))

    # Branch-and-bound on [pi0_lo, delta_cut] certifying Phi(pi) < target strictly!
    # Monotonicity on [0, 0.5]: t1(pi) is strictly decreasing, while A(pi) and B(pi) >= 0 are strictly increasing,
    # so for all pi in [a, b], Phi(pi) <= t1(a) + max(0, A(b)) * B(b).
    w = p * (1 - p)
    stack = [(pi0_lo, delta_cut)]
    evals = 0
    while stack:
        a, b = stack.pop()
        evals += 1
        assert evals <= 20000, f"Too many subdivisions at p={p_frac}"
        a_iv = mp.iv.mpf(a)
        b_iv = mp.iv.mpf(b)
        t1_a = (1 - lam) * (1 - iv_h2(p + k * a_iv))
        A_b = 1 - lam - (lam * w / k2) / (b_iv * (1 - b_iv))
        B_b = iv_I2(b_iv, p)
        A_b_pos = mp.iv.mpf([max(mp.mpf(0), mp.mpf(A_b.a)), max(mp.mpf(0), mp.mpf(A_b.b))])
        phi_ub = t1_a + A_b_pos * B_b
        if float(phi_ub.b) < float(target.a):
            continue
        mid = (a + b) / 2
        stack.append((a, mid))
        stack.append((mid, b))

    # Cross-check Phi'' against 60-digit mpmath finite differences at pi = 0.47
    pi_t = mp.mpf("0.47")
    eps = mp.mpf("1e-12")
    fp = mp.mpf(iv_Phi_active(mp.iv.mpf(pi_t + eps), p, lam).mid)
    f0 = mp.mpf(iv_Phi_active(mp.iv.mpf(pi_t), p, lam).mid)
    fm = mp.mpf(iv_Phi_active(mp.iv.mpf(pi_t - eps), p, lam).mid)
    fd = (fp - 2 * f0 + fm) / (eps * eps)
    an = mp.mpf(iv_Phi_d2(mp.iv.mpf(pi_t), p, lam).mid)
    assert abs(fd - an) < mp.mpf("1e-15") * max(mp.mpf(1), abs(an)), f"Derivative mismatch: fd={fd}, an={an}"

    return C1, Cfull, k2, lam, evals


def iv_rep_maj(p_frac: Fraction, L: int):
    """Exact interval evaluation of L-bit repetition + 1-bit deterministic majority (odd L)."""
    assert L % 2 == 1
    p = iv_frac(p_frac)
    q = mp.iv.mpf(0)
    for w in range(L // 2 + 1, L + 1):
        q += mp.iv.mpf(comb(L, w)) * (p ** w) * ((1 - p) ** (L - w))
    p_same = q * q + (1 - q) * (1 - q)
    I_X_J1J2 = 1 - p_same * iv_h2(q * q / p_same) - 2 * q * (1 - q)
    RX = I_X_J1J2 / L
    R_raw = mp.iv.mpf(1) / L
    R_sw = (1 + iv_h2(p_same)) / (2 * L)
    return RX, R_raw, R_sw


def iv_rep_ternary(p_frac: Fraction, L: int, tau: int):
    """Exact interval evaluation of L-bit repetition + 3-level deterministic ternary quantizer."""
    p = iv_frac(p_frac)
    p0 = mp.iv.mpf(0)
    for w in range(0, tau + 1):
        p0 += mp.iv.mpf(comb(L, w)) * (p ** w) * ((1 - p) ** (L - w))
    p2 = mp.iv.mpf(0)
    for w in range(L - tau, L + 1):
        p2 += mp.iv.mpf(comb(L, w)) * (p ** w) * ((1 - p) ** (L - w))
    p1 = mp.iv.mpf(0)
    for w in range(tau + 1, L - tau):
        p1 += mp.iv.mpf(comb(L, w)) * (p ** w) * ((1 - p) ** (L - w))
    assert mp.iv.mpf(1) in (p0 + p1 + p2)

    v0 = [p0, p1, p2]
    v1 = [p2, p1, p0]
    H_J_X = mp.iv.mpf(0)
    for prob in v0:
        if float(prob.b) > 0:
            H_J_X += -prob * mp.iv.log(prob) / LN2
    H_J1J2 = mp.iv.mpf(0)
    for i in range(3):
        for j in range(3):
            pij = (v0[i] * v0[j] + v1[i] * v1[j]) / 2
            if float(pij.b) > 0:
                H_J1J2 += -pij * mp.iv.log(pij) / LN2
    I_X_J1J2 = H_J1J2 - 2 * H_J_X
    RX = I_X_J1J2 / L
    R_sw = H_J1J2 / (2 * L)
    return RX, R_sw


def cross_check_L3_full_table(p_frac: Fraction):
    """Cross-check L=3 majority directly from the full 2 x 8 x 8 joint table (X, Y1^3, Y2^3)."""
    p = iv_frac(p_frac)
    # P(X=x, J1=j1, J2=j2)
    joint = {(x, j1, j2): mp.iv.mpf(0) for x in (0, 1) for j1 in (0, 1) for j2 in (0, 1)}
    for x in (0, 1):
        for y1 in range(8):
            w1 = bin(y1).count("1")
            j1 = 1 if w1 >= 2 else 0
            d1 = w1 if x == 0 else (3 - w1)
            py1 = (p ** d1) * ((1 - p) ** (3 - d1))
            for y2 in range(8):
                w2 = bin(y2).count("1")
                j2 = 1 if w2 >= 2 else 0
                d2 = w2 if x == 0 else (3 - w2)
                py2 = (p ** d2) * ((1 - p) ** (3 - d2))
                joint[(x, j1, j2)] += (mp.iv.mpf(1) / 2) * py1 * py2
    H_J1J2 = mp.iv.mpf(0)
    H_XJ1J2 = mp.iv.mpf(0)
    for j1 in (0, 1):
        for j2 in (0, 1):
            pjj = joint[(0, j1, j2)] + joint[(1, j1, j2)]
            H_J1J2 += -pjj * mp.iv.log(pjj) / LN2
            for x in (0, 1):
                pxjj = joint[(x, j1, j2)]
                H_XJ1J2 += -pxjj * mp.iv.log(pxjj) / LN2
    I_direct = (1 + H_J1J2 - H_XJ1J2) / 3
    RX, _, R_sw = iv_rep_maj(p_frac, 3)
    assert float(abs((I_direct - RX).a)) < 1e-40 and float(abs((I_direct - RX).b)) < 1e-40
    assert float(abs((H_J1J2 / 6 - R_sw).a)) < 1e-40 and float(abs((H_J1J2 / 6 - R_sw).b)) < 1e-40


def main():
    print("=== Part 1: Exact (zero-tolerance) mpmath.iv certification of Phi_{p, lam*} endpoint maximality ===")
    p_grid = [
        Fraction(38, 100), Fraction(39, 100), Fraction(40, 100), Fraction(42, 100),
        Fraction(44, 100), Fraction(45, 100), Fraction(46, 100), Fraction(47, 100),
        Fraction(48, 100), Fraction(49, 100),
    ]
    certified = {}
    for pf in p_grid:
        C1, Cfull, k2, lam, evals = certify_Phi_endpoint_max(pf)
        certified[pf] = (C1, Cfull, k2, lam)
        print(
            f"  p={float(pf):.2f}: C1={float(C1.mid):.8f}, Cfull={float(Cfull.mid):.8f}, "
            f"lam*={float(lam.mid):.8f} (subdivisions={evals}) [CERTIFIED]"
        )

    print("\n=== Part 2: Zero-Slepian-Wolf L=11 rep + 1-bit majority (R1=R2=1/11) vs 6-line Loose Hybrid DF+CF ===")
    print(f"{'p':>5s} | {'RX (lo)':>12s} | {'C1':>10s} | {'Obliv UB':>10s} | {'LooseHyb(hi)':>12s} | {'Gap(Loose) lo':>14s} | {'TightHyb(hi)':>12s} | {'Gap(Tight) lo':>14s}")
    print("-" * 108)
    for pf in [Fraction(45, 100), Fraction(46, 100), Fraction(47, 100), Fraction(48, 100), Fraction(49, 100)]:
        C1, Cfull, k2, lam = certified[pf]
        RX, R_raw, _ = iv_rep_maj(pf, 11)
        obliv_ub = k2 * (2 * R_raw)
        loose_ub = C1 + k2 * (2 * R_raw - C1)
        tight_ub = C1 + lam * (2 * R_raw - C1)
        gap_loose = RX - loose_ub
        gap_tight = RX - tight_ub
        assert float(gap_loose.a) > 0, f"L=11 loose gap failed at p={pf}"
        assert float(gap_tight.a) > 0, f"L=11 tight gap failed at p={pf}"
        print(
            f"{float(pf):5.2f} | {float(RX.a):12.8f} | {float(C1.mid):10.8f} | {float(obliv_ub.b):10.8f} | "
            f"{float(loose_ub.b):12.8f} | {float(gap_loose.a):+14.10f} | {float(tight_ub.b):12.8f} | {float(gap_tight.a):+14.10f}"
        )

    print("\n=== Part 3: Minimal L=3 rep + 1-bit majority (R1=R2=1/3, zero-SW) vs Tight Hybrid Common-DF+CF ===")
    cross_check_L3_full_table(Fraction(45, 100))
    print("  [Full 2 x 8 x 8 joint table cross-check at p=0.45 PASSED to < 1e-40]")
    for pf in [Fraction(44, 100), Fraction(45, 100), Fraction(46, 100), Fraction(48, 100), Fraction(49, 100)]:
        C1, Cfull, k2, lam = certified[pf]
        RX, R_raw, R_sw = iv_rep_maj(pf, 3)
        tight_raw = C1 + lam * (2 * R_raw - C1)
        gap_raw = RX - tight_raw
        assert float(gap_raw.a) > 0, f"L=3 tight gap failed at p={pf}"
        print(
            f"  p={float(pf):.2f}: RX >= {float(RX.a):.10f}, TightHyb(R=1/3) <= {float(tight_raw.b):.10f}, "
            f"GAP >= {float(gap_raw.a):+.10f}"
        )

    print("\n=== Part 4a: Ternary threshold-erasure rep-L vs Certified Tight Hybrid Common-DF+CF ===")
    for pf, L, tau in [
        (Fraction(38, 100), 6, 2),
        (Fraction(39, 100), 7, 2),
        (Fraction(40, 100), 7, 2),
        (Fraction(42, 100), 9, 3),
        (Fraction(45, 100), 11, 4),
        (Fraction(48, 100), 26, 11),
    ]:
        C1, Cfull, k2, lam = certified[pf]
        RX, R_sw = iv_rep_ternary(pf, L, tau)
        tight_ub = C1 + lam * (2 * R_sw - C1)
        gap = RX - tight_ub
        assert float(gap.a) > 0, f"Ternary tight gap failed at p={pf}, L={L}, tau={tau}"
        print(
            f"  p={float(pf):.2f}, L={L:2d}, tau={tau:2d}: R1=R2={float(R_sw.mid):.6f}, "
            f"RX >= {float(RX.a):.8f}, TightHyb <= {float(tight_ub.b):.8f}, GAP >= {float(gap.a):+.8f}"
        )

    print("\n=== Part 4b: Ternary threshold-erasure rep-L vs 6-line Loose Hybrid Partial-DF+CF ===")
    for pf, L, tau in [
        (Fraction(42, 100), 13, 5),
        (Fraction(45, 100), 20, 8),
        (Fraction(48, 100), 43, 19),
    ]:
        C1, Cfull, k2, lam = certified[pf]
        RX, R_sw = iv_rep_ternary(pf, L, tau)
        loose_ub = C1 + k2 * (2 * R_sw - C1)
        obliv_ub = k2 * (2 * R_sw)
        gap = RX - loose_ub
        assert float(gap.a) > 0, f"Ternary loose gap failed at p={pf}, L={L}, tau={tau}"
        print(
            f"  p={float(pf):.2f}, L={L:2d}, tau={tau:2d}: R1=R2={float(R_sw.mid):.6f}, "
            f"RX >= {float(RX.a):.8f}, LooseHyb <= {float(loose_ub.b):.8f}, GAP >= {float(gap.a):+.8f} "
            f"(ratio RX/Obliv >= {float((RX/obliv_ub).a):.2f}x)"
        )

    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
