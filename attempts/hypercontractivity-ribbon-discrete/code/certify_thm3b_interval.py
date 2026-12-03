"""
Certified interval computation for Theorem 3(b) of the manuscript
"Two-Valued Extremality and Operator-Norm Dichotomy for the m-ary Symmetric Channel"
(paper/qsc-two-valued-hypercontractivity/main.tex).

For m = 3 and the two parameter sets of the theorem it proves, with outward-rounded
interval arithmetic (mpmath.iv, 50 decimal digits):

  (1) Phi(f*) = ||T_lam f*||_q / ||f*||_p  >=  LOWER        at the rational witness f*;
  (2) R_{k/3}(t)                            <=  UPPER        for k in {1, 2} and all t in [0, 1];

and then checks LOWER > UPPER > 1 with exact rational comparisons.  Here
R_w(t) is eq. (Rw) of the paper: the value of Phi at the two-valued vector with
k = w m entries equal to t and m - k entries equal to 1.  By eq. (2val-reduction)
(Lean-verified, see REVIEW.md) the supremum of Phi over nonzero nonnegative two-valued
vectors is max(1, max_k sup_t R_{k/m}(t)), so (2) bounds that supremum.

Rigor:
  * every arithmetic operation, power, and root is evaluated in mpmath interval arithmetic
    (outward rounding); the rational parameters (lam, p, q, the witness) are entered as
    intervals of exact integer quotients, so every enclosure contains the exact real value;
  * the subdivision of [0, 1] uses exact dyadic endpoints (bisection depth <= 40, all
    endpoints exactly representable at 50 digits ~ 166 bits), so the boxes cover [0, 1]
    without gaps;
  * the affine maps t -> (T_lam f)_i(t) are written in dependency-free form with
    nonnegative coefficients (valid since lam >= -1/(m-1)); the clipping of a negative
    lower endpoint to 0 is valid because the exact value is nonnegative;
  * printed bounds are rounded in the safe direction (lower bounds down, upper bounds up)
    and the final comparisons are exact comparisons of rationals (fractions.Fraction).

Run:  .venv/bin/python attempts/hypercontractivity-ribbon-discrete/code/certify_thm3b_interval.py
"""

from fractions import Fraction
import math

import mpmath as mp

mp.mp.dps = 50
mp.iv.dps = 50
iv = mp.iv


def frac_of_mpf(x):
    """Exact rational value of an mpmath mpf (binary floating point)."""
    x = mp.mpf(x)
    man, exp = x.man_exp
    return Fraction(int(man)) * (Fraction(2) ** int(exp))


def q_iv(n, d):
    return iv.mpf(n) / iv.mpf(d)


def phi_vector(f, lam, p, q):
    """Interval enclosure of ||T_lam f||_q / ||f||_p (normalized norms) on [m]."""
    m = len(f)
    mean_f = sum(f, iv.mpf(0)) / m
    tf = [lam * x + (1 - lam) * mean_f for x in f]
    for y in tf:
        assert y.a >= 0, "T_lam f must be nonnegative"
    norm_p = (sum((x ** p for x in f), iv.mpf(0)) / m) ** (1 / p)
    norm_q = (sum((y ** q for y in tf), iv.mpf(0)) / m) ** (1 / q)
    return norm_q / norm_p


def r_two_valued(k, m, t, lam, p, q):
    """Interval enclosure of R_{k/m}(t) for t an interval inside [0, 1] (dependency-free form)."""
    w = q_iv(k, m)
    w1 = q_iv(m - k, m)
    # (T f)(i) on the k coordinates equal to t, and on the m - k coordinates equal to 1
    a1 = (m * lam + k * (1 - lam)) / m          # coefficient of t, >= 0 when lam >= -1/(m-1)
    b1 = ((m - k) * (1 - lam)) / m
    a0 = (k * (1 - lam)) / m
    b0 = (m * lam + (m - k) * (1 - lam)) / m    # >= 0 when lam >= -1/(m-1)
    tf1 = a1 * t + b1
    tf0 = a0 * t + b0
    if tf1.a < 0:
        tf1 = iv.mpf([0, max(mp.mpf(0), tf1.b)])
    if tf0.a < 0:
        tf0 = iv.mpf([0, max(mp.mpf(0), tf0.b)])
    num = (w * tf1 ** q + w1 * tf0 ** q) ** (1 / q)
    den = (w * t ** p + w1) ** (1 / p)
    return num / den


def certify_upper(m, lam, p, q, target, max_depth=40):
    """Prove R_{k/m}(t) < target for all k in 1..m-1, t in [0, 1]; return the largest enclosure end."""
    best = mp.mpf(1)
    boxes = 0
    for k in range(1, m):
        stack = [(mp.mpf(0), mp.mpf(1), 0)]
        while stack:
            lo, hi, depth = stack.pop()
            boxes += 1
            r = r_two_valued(k, m, iv.mpf([lo, hi]), lam, p, q)
            if r.b < target:
                best = max(best, r.b)
                continue
            if depth >= max_depth:
                raise RuntimeError(f"no certificate on k={k}, [{lo}, {hi}]")
            mid = (lo + hi) / 2
            assert frac_of_mpf(mid) == (frac_of_mpf(lo) + frac_of_mpf(hi)) / 2  # exact dyadic split
            stack.append((lo, mid, depth + 1))
            stack.append((mid, hi, depth + 1))
    return best, boxes


def round_down(x, digits):
    """Largest decimal with `digits` fractional digits that is <= the exact value of x."""
    fr = frac_of_mpf(x)
    scale = 10 ** digits
    return Fraction(math.floor(fr * scale), scale)


def round_up(x, digits):
    fr = frac_of_mpf(x)
    scale = 10 ** digits
    return Fraction(math.ceil(fr * scale), scale)


def fmt(fr, digits):
    s = f"{fr.numerator * 10**digits // fr.denominator:0{digits + 1}d}"
    return s[:-digits] + "." + s[-digits:]


CASES = [
    # name, m, lam = (num, den), p, q, witness f*, target strictly between the two bounds
    ("A", 3, (-1, 2), (29, 20), (161, 50), [(2155, 10000), (5354, 10000), (1, 1)], "1.007240"),
    ("B", 3, (-2, 5), (53, 40), (2041, 500), [(1074, 10000), (5186, 10000), (1, 1)], "1.017730"),
]


def main():
    digits = 14
    for name, m, lam_r, p_r, q_r, fstar, target in CASES:
        lam, p, q = q_iv(*lam_r), q_iv(*p_r), q_iv(*q_r)
        assert lam.a >= mp.mpf(-1) / (m - 1)
        f = [q_iv(*c) for c in fstar]
        phi = phi_vector(f, lam, p, q)
        upper, boxes = certify_upper(m, lam, p, q, mp.mpf(target))
        lower_dec = round_down(phi.a, digits)
        upper_dec = round_up(upper, digits)
        assert lower_dec <= frac_of_mpf(phi.a)
        assert upper_dec >= frac_of_mpf(upper)
        assert lower_dec > upper_dec > 1
        print(f"Case {name}: m={m}, lam={lam_r[0]}/{lam_r[1]}, p={p_r[0]}/{p_r[1]}, q={q_r[0]}/{q_r[1]}")
        print(f"  witness f* = {[f'{a}/{b}' for a, b in fstar]}")
        print(f"  Phi(f*)                      >= {fmt(lower_dec, digits)}")
        print(f"  sup over two-valued of Phi   <= {fmt(upper_dec, digits)}   ({boxes} boxes)")
        print(f"  gap                          >= {fmt(lower_dec - upper_dec, digits)}")
    print("CERTIFIED")


if __name__ == "__main__":
    main()
