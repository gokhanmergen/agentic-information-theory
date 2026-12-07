"""Exact finite checks for the singleton-query and list-simulation proofs."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from random import Random


def successors(state, mask, step):
    return tuple(
        tuple(sorted(value + step * (((mask >> i) & 1) != bit)
                     for i, value in enumerate(state)))
        for bit in (0, 1)
    )


@cache
def threshold_count(state, n, step, cutoff, optimize):
    if min(state) > cutoff:
        return 0
    if min(state) + n * step <= cutoff:
        return 2**n
    masks = (0, *(1 << i for i in range(len(state)))) if optimize else (1,)
    return max(
        sum(threshold_count(child, n - 1, step, cutoff, optimize)
            for child in successors(state, mask, step))
        for mask in masks
    )


def check_thresholds():
    checks = 0
    for size in range(2, 7):
        for step in (1, 2, 3):
            for tail in combinations_with_replacement(range(6), size - 1):
                state = (0, *tail)
                for n in range(1, 7):
                    for cutoff in range(n * step):
                        oracle = threshold_count(state, n, step, cutoff, True)
                        greedy = threshold_count(state, n, step, cutoff, False)
                        assert oracle == greedy, (state, n, step, cutoff)
                        checks += 1
    threshold_count.cache_clear()
    return checks


def tilted_children(state, size):
    gap, elevated = state
    up = (gap + 1, elevated)
    if gap > 0:
        down = (gap - 1, elevated)
    elif elevated < size - 2:
        down = (0, elevated + 1)
    else:
        down = (1, 0)
    return down, up


def stationary(state, size, ratio):
    gap, elevated = state
    base = (1 - ratio) / size
    if elevated == 0 and gap >= 1:
        return base * (1 + ratio) * ratio ** (gap - 1)
    return base * ratio**gap


def check_tilt():
    checks = 0
    for size in range(3, 9):
        for a in (Fraction(1, 3), Fraction(1, 2), Fraction(3, 4)):
            q = 1 / (1 + a**size)
            rho = a ** (size - 2)
            u = 1 / (1 + rho)
            v = 1 - u
            eigenvalue = q * (a + a ** (size - 1))
            incoming = defaultdict(Fraction)
            for gap, b in product(range(11), range(size - 1)):
                state = (gap, b)
                for child, weight in zip(tilted_children(state, size), (u, v)):
                    incoming[child] += stationary(state, size, rho) * weight
                    if size % 2 == 0:
                        assert (sum(child) - sum(state)) % 2 == 1
            for state in product(range(10), range(size - 1)):
                assert incoming[state] == stationary(state, size, rho)
                checks += 1

            paths = Counter({(0,) * size: 1})
            distribution = {(0, 0): Fraction(1)}
            for n in range(13):
                error = q**n * sum(
                    paths[state] * sum(a ** (size * d) for d in state[1:])
                    for state in paths
                ) / size
                tilted_error = eigenvalue**n * sum(
                    mass * a ** (gap - b) * (size - 1 - b + b * a**size)
                    for (gap, b), mass in distribution.items()
                ) / size
                assert sum(distribution.values()) == 1
                assert error == tilted_error
                checks += 1

                next_paths = Counter()
                for state, count in paths.items():
                    for child in successors(state, 1, 1):
                        next_paths[child] += count
                paths = next_paths
                next_distribution = defaultdict(Fraction)
                for state, mass in distribution.items():
                    for child, weight in zip(tilted_children(state, size), (u, v)):
                        next_distribution[child] += mass * weight
                distribution = next_distribution
    return checks


def binary_trees(rng, n, size, k, budget):
    enc, dec = {}, {}
    all_labels = set(range(size))

    def grow(history, remaining):
        if len(history) == n:
            dec[history] = rng.randrange(size)
            return
        large = remaining > 0 and rng.choice((False, True))
        count = rng.randint(k + 1, size - k - 1) if large else rng.randint(0, k)
        side = set(rng.sample(range(size), count))
        if rng.choice((False, True)):
            side = all_labels - side
        enc[history] = side
        for bit in (0, 1):
            grow(history + (bit,), remaining - large)

    grow((), budget)
    return enc, dec


def simulate(enc, dec, size, k, message, small_noise, large_noise, skip_small):
    history = ()
    spent_small = spent_large = 0
    candidates = set()
    while history in enc:
        ones = enc[history]
        sent = int(message in ones)
        if min(len(ones), size - len(ones)) <= k:
            minority = ones if 2 * len(ones) <= size else set(range(size)) - ones
            if skip_small:
                candidates.update(minority)
                sent = int(2 * len(ones) > size)
            bit = sent ^ small_noise[spent_small]
            spent_small += 1
        else:
            bit = sent ^ large_noise[spent_large]
            spent_large += 1
        history += (bit,)
    candidates.add(dec[history])
    return candidates, spent_large


def check_simulation():
    rng = Random(20261207)
    checks = 0
    size = 7
    for n, k in product(range(1, 6), (0, 1, 2)):
        for budget in range(n + 1):
            enc, dec = binary_trees(rng, n, size, k, budget)
            for noise in product((0, 1), repeat=n + budget):
                for message in range(size):
                    args = (enc, dec, size, k, message, noise[:n], noise[n:])
                    original, _ = simulate(*args, skip_small=False)
                    listed, spent_large = simulate(*args, skip_small=True)
                    assert spent_large <= budget
                    assert len(listed) <= 1 + n * k
                    assert message not in original or message in listed
                    checks += 1
    return checks


def main():
    q = Fraction(8, 9)
    p = 1 - q
    assert 1 - (3 * q**2 + p * q) / 3 == Fraction(43, 243)
    assert q**2 - (3 * q**2 + p * q) / 4 == q * (q - p) / 4 > 0
    print(f"{check_thresholds():,} exact threshold comparisons")
    print(f"{check_tilt():,} exact transition and error comparisons")
    print(f"{check_simulation():,} exact simulation comparisons")


if __name__ == "__main__":
    main()
