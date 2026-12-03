#!/usr/bin/env python3
"""Check both witness-table rows with exact rational arithmetic.

For x in [1, 2], write z = (x-1)/(x+1). The first N terms of the
atanh series give a lower bound for log(x). The omitted positive terms
are bounded by 2*z**(2*N+1)/((2*N+1)*(1-z*z)). Powers of two reduce any
positive rational argument to this range.
"""

from fractions import Fraction as Q


def add(left, right):
    return left[0] + right[0], left[1] + right[1]


def scale(interval, factor):
    values = interval[0] * factor, interval[1] * factor
    return min(values), max(values)


def log_unit_range(x, terms=40):
    z = (x - 1) / (x + 1)
    lower = 2 * sum(z ** (2*k + 1) / (2*k + 1) for k in range(terms))
    tail = 2 * z ** (2*terms + 1) / ((2*terms + 1) * (1 - z*z))
    return lower, lower + tail


LOG_TWO = log_unit_range(Q(2))


def log_fraction(x):
    if x <= 0:
        raise ValueError("log requires positive input")
    exponent = 0
    while x > 2:
        x /= 2
        exponent += 1
    while x < 1:
        x *= 2
        exponent -= 1
    return add(log_unit_range(x), scale(LOG_TWO, exponent))


def log2_interval(log_interval):
    lower, upper = log_interval
    if lower <= 0:
        raise ArithmeticError("positive gap was not certified")
    return lower / LOG_TWO[1], upper / LOG_TWO[0]


def entropy_between(p, q):
    total = Q(0), Q(0)
    for weight, reference in zip(p, q, strict=True):
        if weight:
            total = add(total, scale(log_fraction(weight / reference), weight))
    return total


def certify_row(seed, gibbs_printed, gap_printed, expected_sum):
    a, b, c = seed
    f = [a**4, b**4, c**4, b**4]
    power_sum = a**5 + 2*b**5 + c**5
    if power_sum != expected_sum:
        raise ArithmeticError(f"wrong integer power sum for {seed}")
    weights = [Q(23, 56), Q(12, 56), Q(9, 56), Q(12, 56)]
    joint = [[weights[(j-i) % 4] / 4 for j in range(4)] for i in range(4)]
    wf = [4 * sum(joint[i][j] * f[i] for i in range(4)) for j in range(4)]
    z = sum(y**5 for y in wf) / 4
    norm_input = (Q(power_sum, 4))**4
    if z <= norm_input:
        raise ArithmeticError(f"wrong direction for witness {seed}")

    tilted = [[joint[i][j] * f[i] * wf[j]**4 / z
               for j in range(4)] for i in range(4)]
    fst = [sum(row) for row in tilted]
    snd = [sum(tilted[i][j] for i in range(4)) for j in range(4)]
    if sum(fst) != 1 or snd != [y**5 / (4*z) for y in wf]:
        raise ArithmeticError(f"invalid tilted law for {seed}")
    uniform = [Q(1, 4)] * 4
    marginals = add(entropy_between(fst, uniform), entropy_between(snd, uniform))
    joint_kl = entropy_between([x for row in tilted for x in row],
                               [x for row in joint for x in row])
    actual_gap = log2_interval(add(scale(marginals, Q(4, 5)), scale(joint_kl, -1)))
    gibbs_gap = scale(log2_interval(log_fraction(z / norm_input)), Q(1, 5))

    step = Q("1e-10")
    for label, interval, printed in (("Gibbs", gibbs_gap, Q(gibbs_printed)),
                                     ("joint witness", actual_gap, Q(gap_printed))):
        if not printed <= interval[0] <= interval[1] < printed + step:
            raise ArithmeticError(f"invalid downward rounding for {label} on {seed}: {printed}")
        print(f"{seed} {label}: in [{printed}, {printed + step}) bits")


def main():
    certify_row((7, 5, 4), "3.603625e-4", "3.941468e-4", 24081)
    certify_row((8, 6, 5), "9.133001e-4", "9.161390e-4", 51445)


if __name__ == "__main__":
    main()
