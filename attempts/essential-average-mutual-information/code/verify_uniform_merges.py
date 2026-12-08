"""Finite rational checks for the sharp uniform-observation merge bounds."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb


def log_unit_bounds(x):
    assert 1 <= x <= 2
    w = (x - 1) / (x + 1)
    lower = 2 * sum(w ** (2 * j + 1) / (2 * j + 1) for j in range(24))
    upper = lower + 2 * w**49 / (49 * (1 - w * w))
    return lower, upper


@cache
def log_bounds(x):
    if x < 1:
        lower, upper = log_bounds(1 / x)
        return -upper, -lower
    power = 0
    while x > 2:
        x /= 2
        power += 1
    lower, upper = log_unit_bounds(x)
    lower_two, upper_two = log_unit_bounds(Fraction(2))
    return lower + power * lower_two, upper + power * upper_two


def ell(size):
    return log_bounds(Fraction(size, size - 1))


@cache
def h_bounds(n, k):
    lower_k, upper_k = ell(k)
    lower_n, upper_n = ell(n)
    factor = Fraction(k - 1, n - 1)
    return factor * lower_k / upper_n, factor * upper_k / lower_n


def divergence_bounds(likelihoods):
    ratios = tuple(likelihoods)
    lower_sum = upper_sum = Fraction(0)
    for ratio in ratios:
        if ratio:
            lower, upper = log_bounds(ratio)
            lower_sum += ratio * lower
            upper_sum += ratio * upper
    return lower_sum / len(ratios), upper_sum / len(ratios)


def sorted_compositions(total, length, least=0):
    if length == 1:
        if total >= least:
            yield (total,)
        return
    for first in range(least, total // length + 1):
        for tail in sorted_compositions(total - first, length - 1, first):
            yield (first,) + tail


def check_simplex_grid():
    checks = 0
    for n in range(3, 9):
        for k in range(2, n):
            subsets = tuple(combinations(range(n), k))
            h_lower, _ = h_bounds(n, k)
            for counts in sorted_compositions(18, n):
                if len(set(counts)) == 1:
                    continue
                if counts[0] == 0 and len(set(counts[1:])) == 1:
                    continue
                ratios = tuple(Fraction(n * count, 18) for count in counts)
                _, input_upper = divergence_bounds(ratios)
                output_lower, _ = divergence_bounds(
                    sum(ratios[i] for i in subset) / k for subset in subsets
                )
                assert output_lower > (1 - h_lower) * input_upper, (n, k, counts)
                checks += 1
    return checks


def check_support_sizes():
    checks = 0
    for n in range(3, 25):
        for k in range(2, n):
            h_lower, _ = h_bounds(n, k)
            for misses in range(1, n):
                counts = tuple(
                    (y, comb(misses, y) * comb(n - 1 - misses, k - 1 - y))
                    for y in range(k)
                )
                total = comb(n - 1, k - 1)
                assert sum(count for _, count in counts) == total
                if misses == 1:
                    assert counts[1][1] * (n - 1) == total * (k - 1)
                else:
                    mean_upper = sum(
                        Fraction(count, total) * log_bounds(Fraction(k, k - y))[1]
                        for y, count in counts
                    )
                    input_lower, _ = log_bounds(Fraction(n, n - misses))
                    assert mean_upper < h_lower * input_lower, (n, k, misses)
                checks += 1
    return checks


def partitions(n):
    if n == 0:
        yield ()
        return
    for blocks in partitions(n - 1):
        yield blocks + ((n - 1,),)
        for i, block in enumerate(blocks):
            yield blocks[:i] + (block + (n - 1,),) + blocks[i + 1 :]


def check_witness():
    # Compute mutual information directly from cell/column joint masses.
    # Scaled by n(n-1), the loss is the sum of A log(s/A) for cell size
    # s and positive-entry count A in the cell and column.
    checks = 0
    for n in range(3, 9):
        for blocks in partitions(n):
            if not 2 <= len(blocks) < n:
                continue
            k = n - len(blocks) + 1
            loss_lower = Fraction(0)
            for block in blocks:
                size = len(block)
                for c in range(n):
                    positive = size - int(c in block)
                    if positive:
                        loss_lower += positive * log_bounds(Fraction(size, positive))[0]
            if sum(len(block) > 1 for block in blocks) == 1:
                assert loss_lower == k * (k - 1) * ell(k)[0]
            else:
                assert loss_lower > k * (k - 1) * ell(k)[1], (n, blocks)
            checks += 1
    return checks


if __name__ == "__main__":
    print(f"{check_simplex_grid()} strict rational simplex checks")
    print(f"{check_support_sizes()} hypergeometric support comparisons")
    print(f"{check_witness()} witness partition checks")
    retention_lower = 1 - h_bounds(4, 2)[1] / 2
    assert retention_lower > Fraction(5984, 10000)
    print("The four-to-three uniform lower bound exceeds 0.5984")
