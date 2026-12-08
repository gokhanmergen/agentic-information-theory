"""Certify optimizer curvature on closed intervals for the geometric sticky channel.

The candidate solver is floating point. Every accepted bound is checked with
Arb balls, including counts beyond the input and output truncations.
Run from any directory with python-flint, NumPy, and SciPy installed.
"""

import sys
from fractions import Fraction
from math import comb

from flint import acb, arb, ctx

from dup_certify import certify, ipm, smax_for


def ball(value):
    exact = Fraction(value)
    return arb(exact.numerator) / exact.denominator


def widen(value, radius):
    return value + arb(0, radius.upper())


def interval(lower, upper):
    left, right = lower.lower(), upper.upper()
    return widen((left + right) / 2, (right - left) / 2)


def moment_tail(ratio, cutoff, power):
    """Upper bound the sum of s**power * ratio**(s-1) for s > cutoff."""
    first = cutoff + 1
    step = ratio * (arb(first + 1) / first) ** power
    assert step < 1
    return first**power * ratio**cutoff / (1 - step)


def outputs(masses, p, cutoff):
    q = 1 - p
    result = [arb(0) for _ in range(cutoff + 1)]
    for r, mass in masses.items():
        weighted = ball(mass) * q**r
        for s in range(r, cutoff + 1):
            result[s] += weighted
            weighted = weighted * p * s / (s - r + 1)
    return result


def output_derivatives(vector, q, s):
    prev = vector[s - 1]
    prev2 = vector[s - 2] if s >= 2 else 0
    first = ((s - 1) * prev - s * vector[s]) / q
    second = (
        (s - 1) * (s - 2) * prev2 - 2 * (s - 1)**2 * prev
        + s * (s - 1) * vector[s]
    ) / q**2
    return first, second



def verify_row_derivatives():
    comparisons = 0
    for p in map(Fraction, ("1/7", "9/20", "3/5", "4/5", "9/10")):
        q = 1 - p
        for r in range(1, 13):
            row = [0] * r + [
                comb(s - 1, r - 1) * q**r * p**(s - r) for s in range(r, 76)
            ]
            for s in range(1, 76):
                score = (s - r) / p - r / q
                first, second = output_derivatives(row, q, s)
                assert first == row[s] * score
                assert second == row[s] * (score**2 - (s - r) / p**2 - r / q**2)
                comparisons += 2
    print(f"{comparisons} exact row-derivative comparisons passed.", flush=True)


def g_integrals(center, p, radius, s):
    """Enclose g_p(s) and its first two p-derivatives on a parameter cell."""
    edge = arb(2) ** (-52)
    q = 1 - p
    rising2 = s * (s + 1)
    rising3 = rising2 * (s + 2)
    coarse2 = rising2 * (1 + q**-3)
    coarse3 = rising3 * (1 + q**-4) / 2
    coarse1 = s * (s - 1) + p * coarse2
    coarse0 = p * coarse1
    motion1 = s / p + s / q + 1 / q**2

    def integrand(order):
        def evaluate(t, analytic):
            u = 1 - t
            plus = 1 + center * t
            minus = 1 - center * t
            denominator = -t * u.log(analytic=analytic)
            if order == 0:
                numerator = 1 - plus**(-s) + u**(s - 1) * (1 - minus**(-s))
            else:
                rising = s if order == 1 else rising2
                signed = plus**(-s - order) if order == 1 else -plus**(-s - order)
                numerator = rising * t**order * (
                    signed - u**(s - 1) * minus**(-s - order)
                )
            return numerator / denominator
        return evaluate

    bounds = []
    for order, (edge_bound, motion_bound) in enumerate(
        ((coarse0, coarse1), (coarse1, motion1), (coarse2, coarse3))
    ):
        result = acb.integral(
            integrand(order), edge, 1 - edge,
            abs_tol=arb(2)**(-55), rel_tol=arb(2)**(-55),
        )
        assert result.is_finite() and result.imag.contains(0)
        bounds.append(widen(result.real, 2 * edge * edge_bound + radius * motion_bound))
    return bounds


def rate_derivative_lipschitz(p, first_lower, envelope, ratio, slope):
    """Bound the rate derivative's Lipschitz constant in output Hellinger distance."""
    q = 1 - p
    score = max((1 / p).upper(), (1 / q).upper())
    ratio_log = max((-p.log()).upper(), abs((envelope * ratio / first_lower).log()).upper())
    slope_log = (ratio / p).log()
    # ln(s) <= ln(16) - 1 + s/16. The final term accounts for mean cost.
    slope_p = 1 + (1 + 2 * p).log() - q.log() + 1 / q + abs((q / p).log())
    linear = arb(16).log() - 1 + slope_p + score + (slope + ratio_log - p.log()) / q
    quadratic = arb(1) / 16 + slope_log / q

    moment2 = (1 + ratio) / (1 - ratio)**3
    moment3 = (1 + 4 * ratio + ratio**2) / (1 - ratio)**4
    moment4 = (1 + 11 * ratio + 11 * ratio**2 + ratio**3) / (1 - ratio)**5
    return 2 * (
        envelope * (linear**2 * moment2 + 2 * linear * quadratic * moment3
                    + quadratic**2 * moment4)
    ).sqrt()


def certify_cell(center, half_width, input_cutoff, head, tail, target, *, quadratic=False):
    ctx.prec = 256
    nominal = ball(center)
    radius = ball(half_width)
    p = widen(nominal, radius)
    q = 1 - p
    candidates, _, _ = ipm(float(center), input_cutoff)
    unnormalized = {
        r: Fraction(float(mass))
        for r, mass in enumerate(candidates, 1)
        if mass > 1e-30
    }
    total = sum(unnormalized.values())
    masses = {r: mass / total for r, mass in unnormalized.items()}
    cert = certify(
        center, candidates, R1=input_cutoff,
        T=smax_for(float(center), input_cutoff) + 160,
    )
    ln2 = arb(2).log()
    # Both capacity and the rate of the reference input decrease and are
    # Lipschitz with this constant. Only one of them incurs a loss in the gap.
    shift = radius * (-p.log() / q**2)
    lower_rate = (cert["L"] * ln2 - shift).lower()
    center_gap = ((cert["U"] - cert["L"]) * ln2).upper()
    delta = (cert["ER"] * (center_gap + shift)).upper()
    assert lower_rate > 0 and delta > 0

    ref = outputs(masses, p, tail)
    distance = delta.sqrt()
    root1 = ref[1].sqrt() - distance
    assert root1 > 0
    first_lower = (root1**2).lower()
    a = (-lower_rate).exp()
    ratio = p + q * a
    envelope = q * a
    ref_factor = max((ball(mass) / a**r).upper() for r, mass in masses.items())

    h = -p * p.log() - q * q.log()
    first_integrals = [g_integrals(nominal, p, radius, s) for s in (1, 2)]
    if quadratic:
        assert center_gap >= 0
        slope = abs(first_integrals[1][0] - first_integrals[0][0] - h).upper()
        lipschitz = rate_derivative_lipschitz(
            p, first_lower, envelope * max(arb(1), ref_factor), ratio, slope
        )
        assert lipschitz.is_finite()
        refined_delta = ((cert["ER"] * center_gap).sqrt()
                         + cert["ER"] * lipschitz * radius / 2)**2
        delta = min(delta, refined_delta.upper())
        distance = delta.sqrt()
        root1 = ref[1].sqrt() - distance
        assert root1 > 0
        first_lower = (root1**2).lower()

    opt = [arb(0)]
    opt_logs = []
    for s in range(1, head + 1):
        root = ref[s].sqrt()
        lower = max(
            (first_lower * p**(s - 1)).lower(),
            (max(arb(0), (root - distance).lower())**2).lower(),
        )
        upper = ((root + distance)**2).upper()
        assert 0 < lower <= upper
        opt.append(interval(lower, upper))
        opt_logs.append(interval(lower.log(), upper.log()))

    hp = (q / p).log()
    hpp = -1 / (p * q)
    prefix = arb(0)
    log_terms, first_terms, local_terms = [], [], []
    score_bound = max((1 / p).upper(), (1 / q).upper())
    b_start = []

    def clip(value, bound):
        return interval(max(value.lower(), -bound.upper()), min(value.upper(), bound.upper()))

    for s in range(1, head + 1):
        g, gp, gpp = (first_integrals[s - 1] if s <= 2
                      else g_integrals(nominal, p, radius, s))
        b, bp, bpp = g - h * s, gp - hp * s, gpp - hpp * s
        if s <= 2:
            b_start.append(b)
        prob = ref[s]
        first, second = output_derivatives(ref, q, s)
        prefix += second * (b - prob.log()) + 2 * first * bp + prob * bpp
        prefix -= first * first / prob

        first, second = output_derivatives(opt, q, s)
        max_score = s * score_bound
        max_second = s * (s + 1) * score_bound**2
        if opt[s] > 0:
            score = clip(first / opt[s], max_score)
            second_ratio = clip(second / opt[s], max_second)
        else:
            score = widen(arb(0), max_score)
            second_ratio = widen(arb(0), max_second)
        log_terms.append(b - opt_logs[s - 1])
        first_terms.append(bp - score)
        local_terms.append(bpp - second_ratio + score * score)

    # Pad by zeros to differentiate exactly the finite prefix.
    log_terms += [arb(0), arb(0)]
    first_terms += [arb(0)]
    gradient = []
    for j in range(1, head + 1):
        linear = (
            j * (j - 1) * log_terms[j - 1] - 2 * j**2 * log_terms[j]
            + j * (j + 1) * log_terms[j + 1]
        ) / q**2
        fisher = 2 * j * (first_terms[j] - first_terms[j - 1]) / q
        gradient.append(abs(linear + fisher + local_terms[j - 1]).upper())
    movement = 2 * (delta * sum(ref[j] * size**2 for j, size in enumerate(gradient, 1))).sqrt()
    movement += delta * max(gradient)
    assert movement.is_finite()
    prefix -= movement

    b_first, b_second = b_start
    b_bound = max(abs(b_first).upper(), abs(b_second - b_first).upper())
    log_bound = max((-first_lower.log()).upper(), (-p.log()).upper())
    slope_bound = 1 + (1 + 2 * p).log() - q.log() + 1 / q + abs(hp)
    tail_constant = (
        2 * score_bound**2 * max(b_bound, log_bound)
        + 2 * score_bound * (arb(head + 1).log() + slope_bound) / (head + 1)
        + q**-2 + score_bound**2
    )
    remainder = envelope * moment_tail(ratio, tail, 3)
    ref_tail = sum(s**3 * ref[s] for s in range(head + 1, tail + 1))
    tail_moment = (
        (ref_tail + ref_factor * remainder).sqrt()
        + (delta * tail**3 + (1 + ref_factor) * remainder).sqrt()
    )**2
    mean_remainder = envelope * moment_tail(ratio, tail, 1)
    mean_upper = q * (
        (cert["ER"] / q).sqrt()
        + (delta * tail + (1 + ref_factor) * mean_remainder).sqrt()
    )**2
    numerator = prefix - tail_constant * tail_moment
    curvature = numerator.lower() / mean_upper.upper()
    print(
        f"p={center}, radius={half_width}, R={input_cutoff}, M={head}, N={tail}, "
        f"Hellinger squared < {delta.str(5)}, "
        f"curvature lower bound {curvature.str(8)} nats",
        flush=True,
    )
    assert numerator > ball(target) * mean_upper


CELLS = (
    ("43/100", "1e-12", 150, 140, 350, "1/2"),
    ("9/20", "1e-12", 155, 150, 410, "1/2"),
    ("1/2", "1e-12", 155, 150, 350, "1/2"),
    ("3/5", "1e-12", 155, 220, 550, "1/4"),
    ("7/10", "1e-13", 175, 340, 650, "1/10"),
    ("4/5", "1e-15", 185, 560, 1000, "1/20"),
)


WIDER_HALF_WIDTHS = {
    "43/100": "3e-10",
    "9/20": "3e-10",
    "1/2": "3e-10",
    "3/5": "5e-10",
    "7/10": "1e-10",
    "4/5": "1e-12",
}


if __name__ == "__main__":
    selected = set(sys.argv[1:])
    wider = "--wider" in selected
    selected.discard("--wider")
    assert selected <= {cell[0] for cell in CELLS}
    verify_row_derivatives()
    for p, radius, input_cutoff, head, tail, target in CELLS:
        if not selected or p in selected:
            if wider:
                radius = WIDER_HALF_WIDTHS[p]
            certify_cell(
                Fraction(p), Fraction(radius), input_cutoff, head, tail, Fraction(target),
                quadratic=wider,
            )
