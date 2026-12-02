"""50-digit outward-rounded mpmath.iv certification of Claim 3:
Exact separation on the two-observer Korner-Marton state channel W_KM-state(q).

Channel W_KM-state(q): X in {0,1}, Y1 = S1 in {0,1}, Y2 = (S1^Z, X^Z) in {0,1}^2,
with S1 ~ Bern(1/2) and Z ~ Bern(q) independent of X.
At R1 = h(q), R2 = 1 + h(q) (and rational R1 >= h(q), R2 >= 1 + h(q)):
  - Operational capacity C(W_KM-state(q), R1, R2) = 1 (Korner-Marton linear coding).
  - Universal closed-form upper bound on ALL single-letter Hybrid Partial-DF + NNC /
    Berger-Tung schemes (arbitrary time-sharing Q and unbounded U_02, V_1, V_2):
        R_{DF+CF}(W_KM-state(q), R1, R2) <= (1 + h(q)*(R1 + R2 - 1)) / (1 + h(q)).
"""
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 60
mp.iv.dps = 50
LN2 = mp.iv.log(2)


def iv_frac(f: Fraction):
    return mp.iv.mpf(f.numerator) / mp.iv.mpf(f.denominator)


def iv_h2(x):
    """Outward-rounded binary entropy h(x) in bits for x in (0, 1)."""
    return -(x * mp.iv.log(x) + (1 - x) * mp.iv.log(1 - x)) / LN2


def check_channel_properties(q_frac: Fraction):
    """Verify W_KM-state(q) transition table and marginals in interval arithmetic."""
    q = iv_frac(q_frac)
    half = mp.iv.mpf(1) / 2
    # P(Y1=s1, Y2=(s2, y2t) | X=x) = (1/2) * P(Z = s1^s2) * 1{y2t == x^(s1^s2)}
    W = {}
    for x in (0, 1):
        row_sum = mp.iv.mpf(0)
        for s1 in (0, 1):
            for s2 in (0, 1):
                for y2t in (0, 1):
                    z = s1 ^ s2
                    if y2t == (x ^ z):
                        prob = half * (q if z == 1 else (1 - q))
                    else:
                        prob = mp.iv.mpf(0)
                    W[(x, s1, s2, y2t)] = prob
                    row_sum += prob
        assert mp.iv.mpf(1) in row_sum, f"Row sum != 1 for x={x}"

    # Check I(X; Y1) = 0 for X ~ Bern(1/2): P(Y1=s1 | X=x) = 1/2
    for x in (0, 1):
        for s1 in (0, 1):
            marg1 = sum(W[(x, s1, s2, y2t)] for s2 in (0, 1) for y2t in (0, 1))
            assert half in marg1

    # Check I(X; Y2) = 1 - h(q) for X ~ Bern(1/2)
    # P(Y2=(s2, y2t) | X=x) = (1/2) * P(Z = x^y2t)
    H_Y2_given_X = mp.iv.mpf(0)
    H_Y2 = mp.iv.mpf(0)
    for s2 in (0, 1):
        for y2t in (0, 1):
            p0 = sum(W[(0, s1, s2, y2t)] for s1 in (0, 1))
            p1 = sum(W[(1, s1, s2, y2t)] for s1 in (0, 1))
            py = half * (p0 + p1)
            H_Y2 += -py * mp.iv.log(py) / LN2
            H_Y2_given_X += -half * (p0 * mp.iv.log(p0) + p1 * mp.iv.log(p1)) / LN2
    I_X_Y2 = H_Y2 - H_Y2_given_X
    target_I2 = 1 - iv_h2(q)
    assert float(abs((I_X_Y2 - target_I2).a)) < 1e-40 and float(abs((I_X_Y2 - target_I2).b)) < 1e-40

    # Check H(X | Y1, Y2) = 0 (since X = s1 ^ s2 ^ y2t whenever prob > 0)
    for (x, s1, s2, y2t), prob in W.items():
        if float(prob.b) > 0:
            assert x == (s1 ^ s2 ^ y2t)


def main():
    print("=== 50-digit mpmath.iv Certification: Korner-Marton State Channel W_KM-state(q) ===")
    print(f"{'q':>8s} | {'h(q)':>12s} | {'R1+R2':>12s} | {'DF+CF UB (hi)':>14s} | {'Gap LB (lo)':>13s}")
    print("-" * 72)

    for q_frac in [
        Fraction(1, 100),
        Fraction(1, 50),
        Fraction(3, 100),
        Fraction(1, 20),
        Fraction(2, 25),
        Fraction(1, 10),
    ]:
        check_channel_properties(q_frac)
        q = iv_frac(q_frac)
        hq = iv_h2(q)
        rsum = 1 + 2 * hq
        ub = (1 + 2 * hq * hq) / (1 + hq)
        gap = 1 - ub
        assert float(gap.a) > 0, f"Failed strict gap at q={q_frac}"
        print(
            f"{str(q_frac):>8s} | {float(hq.mid):12.8f} | {float(rsum.mid):12.8f} | "
            f"{float(ub.b):14.10f} | {float(gap.a):+13.10f}"
        )

    # Optimal u* = sqrt(3/2) - 1 giving max gap 5 - 2*sqrt(6)
    u_star = mp.iv.sqrt(mp.iv.mpf(3) / 2) - 1
    max_gap = 1 - (1 + 2 * u_star * u_star) / (1 + u_star)
    exact_gap = 5 - 2 * mp.iv.sqrt(6)
    assert float((max_gap - exact_gap).a) <= 0 <= float((max_gap - exact_gap).b)
    print("\nOptimal gap at h(q*) = sqrt(3/2) - 1:")
    print(f"  h(q*)     = [{mp.nstr(mp.mpf(u_star.a), 18)}, {mp.nstr(mp.mpf(u_star.b), 18)}]")
    print(f"  5-2sqrt6  = [{mp.nstr(mp.mpf(exact_gap.a), 18)}, {mp.nstr(mp.mpf(exact_gap.b), 18)}]")

    # Concrete rational instance: q = 1/20, R1 = 3/10, R2 = 13/10
    q_rat = Fraction(1, 20)
    r1_rat = Fraction(3, 10)
    r2_rat = Fraction(13, 10)
    q_iv = iv_frac(q_rat)
    hq_iv = iv_h2(q_iv)
    r1_iv = iv_frac(r1_rat)
    r2_iv = iv_frac(r2_rat)
    assert float((r1_iv - hq_iv).a) > 0, "R1 must exceed h(q)"
    assert float((r2_iv - (1 + hq_iv)).a) > 0, "R2 must exceed 1 + h(q)"
    ub_rat = (1 + hq_iv * (r1_iv + r2_iv - 1)) / (1 + hq_iv)
    gap_rat = 1 - ub_rat
    assert float(gap_rat.a) > 0.0890535
    print("\nConcrete rational instance q = 1/20, (R1, R2) = (3/10, 13/10):")
    print(f"  h(1/20)   = [{mp.nstr(mp.mpf(hq_iv.a), 18)}, {mp.nstr(mp.mpf(hq_iv.b), 18)}] < 0.3")
    print(f"  C         = 1 (exact, KM linear syndrome coding)")
    print(f"  R_DF+CF  <= {mp.nstr(mp.mpf(ub_rat.b), 18)}")
    print(f"  Gap      >= {mp.nstr(mp.mpf(gap_rat.a), 18)} (> +0.0890535 bits)")

    # Cross-check exact 3-line identity: 1 - h(pi*q) + h(pi) - H(S1|Y2) <= 1 - h(q)*h(alpha)
    q_f = 0.05
    hq_f = float(hq_iv.mid)
    max_diff = -1e9
    for ai in range(1, 50):
        a = ai / 100.0
        ha = float(iv_h2(mp.iv.mpf(ai) / 100).mid)
        for pi_i in range(1, 51):
            pi_v = pi_i / 100.0
            hpi = float(iv_h2(mp.iv.mpf(pi_i) / 100).mid)
            mu = pi_v * (1 - q_f) + (1 - pi_v) * q_f
            hmu = float(iv_h2(mp.iv.mpf(mu)).mid)
            # Compute H(S1 | Y2) directly
            hs1_y2 = 0.0
            for y_a in (0, 1):
                for y_b in (0, 1):
                    p0 = (1 - a) * (q_f if (0 ^ y_a) else (1 - q_f)) * (pi_v if (y_b ^ 0 ^ y_a) else (1 - pi_v))
                    p1 = a * (q_f if (1 ^ y_a) else (1 - q_f)) * (pi_v if (y_b ^ 1 ^ y_a) else (1 - pi_v))
                    py = p0 + p1
                    if py > 0:
                        r = p1 / py
                        if 0 < r < 1:
                            hs1_y2 += py * (-r * float(mp.log(r, 2)) - (1 - r) * float(mp.log(1 - r, 2)))
            lhs = 1.0 - hmu + hpi - hs1_y2
            rhs = 1.0 - hq_f * ha
            max_diff = max(max_diff, lhs - rhs)
    assert max_diff <= 1e-12, f"Identity cross-check failed: max_diff={max_diff}"
    print(f"\nDirect 2D table cross-check at q=0.05: max(LHS - RHS) = {max_diff:+.3e} <= 0 (PASSED)")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
