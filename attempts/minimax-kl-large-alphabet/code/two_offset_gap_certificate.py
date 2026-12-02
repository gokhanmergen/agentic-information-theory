"""Exact rational certificate for a proportional KL gap at k = 2n."""

from fractions import Fraction
from functools import cache


Q = Fraction
ACTIONS = tuple(map(Q, (
    "0.1715", "1.167", "1.268", "1.599", "2.395",
    "3.404", "4.005", "4.22", "4.282",
)))
INTERCEPT = Q("0.173")
SLOPE = Q("0.205")
UPPER = 2 * INTERCEPT + SLOPE
LOWER = Q("0.556")
BETA_LIMIT = Q("0.372")
TICKS = 10**16


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def action(j):
    return ACTIONS[j] if j < len(ACTIONS) else Q(j + 1)


def outward(lower, upper):
    """Round an exact interval outward to multiples of 1/TICKS."""
    return Q((lower * TICKS) // 1, TICKS), Q(-((-upper * TICKS) // 1), TICKS)


def unit_log_bounds(x):
    """Bound log(x) for 1 <= x <= 2 by its positive atanh series."""
    z = (x - 1) / (x + 1)
    power = z
    total = Q(0)
    for j in range(20):
        total += 2 * power / (2 * j + 1)
        power *= z * z
    return total, total + 2 * power / (41 * (1 - z * z))


LOG_TWO = unit_log_bounds(Q(2))


@cache
def log_bounds(x):
    shifts = 0
    while x < 1:
        x *= 2
        shifts -= 1
    while x > 2:
        x /= 2
        shifts += 1
    lo, hi = unit_log_bounds(x)
    shift_endpoints = shifts * LOG_TWO[0], shifts * LOG_TWO[1]
    return outward(lo + min(shift_endpoints), hi + max(shift_endpoints))


@cache
def exp_negative_bounds(x):
    """Bound exp(-x) for 0 <= x <= 16 by alternating Taylor sums."""
    require(0 <= x <= 16, "Exponential enclosure used outside its domain")
    scaled = x / 16
    total = term = Q(1)
    for j in range(1, 20):
        term *= -scaled / j
        total += term
    lower, upper = outward(total, total - term * scaled / 20)
    return outward(lower**16, upper**16)


def poisson_weights(x, last):
    """The first Poisson weights before the common exp(-x) factor."""
    weights = [Q(1)]
    for j in range(1, last + 1):
        weights.append(weights[-1] * x / j)
    return weights


def check_upper():
    last = 56
    logs_lower = [log_bounds(action(j))[0] for j in range(last + 1)]
    require(log_bounds(Q(7))[1] < 2, "Logarithm bound failed")
    for j, value in enumerate(ACTIONS):
        require(value <= j + 1 <= 7 * value, f"Tail correction at count {j}")
        require(value <= action(j + 1) <= 7 * value, f"Log difference at count {j}")
        require(abs(action(j + 2) - 2 * action(j + 1) + value) <= 6,
                f"Second difference at count {j}")

    step = Q(1, 100)
    interpolation_error = 42 * step**2 / 8
    for i in range(1601):
        x = i * step
        weights = poisson_weights(x, last)
        poly = sum(w * (a - j - 1) for j, (w, a) in enumerate(zip(weights, ACTIONS)))
        poly -= x * sum(w * log_a for w, log_a in zip(weights, logs_lower))
        exp_low, exp_high = exp_negative_bounds(x)
        x_log_x = x * log_bounds(x)[1] if x else Q(0)
        risk_upper = 1 + x_log_x + max(poly * exp_low, poly * exp_high)
        require(risk_upper + interpolation_error <= INTERCEPT + SLOPE * x,
                f"Upper bound at x={x}")

    tail_risk_upper = 1 + 32 * exp_negative_bounds(Q(16))[1] * sum(poisson_weights(Q(16), 8))
    require(tail_risk_upper < INTERCEPT + 16 * SLOPE, "Upper bound for x >= 16")


def check_lower():
    require(log_bounds(1 + 2 * BETA_LIMIT)[0] > LOWER, "Point mass bound")
    intensity = Q(6, 5)
    exp_low, exp_high = exp_negative_bounds(intensity)
    seen_lower, seen_upper = Q("0.29116"), Q("0.29118")
    require(seen_lower <= (1 - exp_high) / (2 * intensity)
            <= (1 - exp_low) / (2 * intensity) <= seen_upper, "Seen-symbol mass")
    require(1 / (2 * seen_lower) < 2, "Tail tangent bound")

    vertex_scale = 1 / (1 + 2 * (1 - seen_upper) * BETA_LIMIT)
    vertices = (
        (Q(0), Q(0), Q(0)),
        (Q(0), Q(0), 1 / (2 * seen_lower)),
        (Q(0), Q(1), Q(0)),
        (BETA_LIMIT * vertex_scale, vertex_scale, Q(0)),
    )
    scale = 1 / Q("2.197")
    reference = tuple(scale * v for v in (BETA_LIMIT, Q(1), Q("1.15")))
    last = 14
    weights = poisson_weights(intensity, last + 1)

    def tail_probability_upper(start):
        return exp_high * weights[start] / (1 - intensity / (start + 1))

    # Sum over j > last of p_j (j + 2).
    tail = intensity * tail_probability_upper(last) + 2 * tail_probability_upper(last + 1)
    for vertex in vertices:
        poly = Q(0)
        for j, weight in enumerate(weights[:last + 1]):
            base = reference[0] if j == 0 else j * reference[1] + reference[2]
            value = vertex[0] if j == 0 else j * vertex[1] + vertex[2]
            poly += weight * (1 - log_bounds(base)[1] - value / base)
        tangent_lower = log_bounds(intensity)[0] + min(poly * exp_low, poly * exp_high) - tail
        require(tangent_lower > LOWER, f"Support-test tangent at vertex {vertex}")


def main():
    check_upper()
    check_lower()
    require(LOWER - UPPER == Q(1, 200) and LOG_TWO[1] < 1, "Gap conversion")
    print(f"Verified exact bounds in nats. Unrestricted limsup <= {UPPER}, two-offset liminf >= {LOWER}.")


if __name__ == "__main__":
    main()
