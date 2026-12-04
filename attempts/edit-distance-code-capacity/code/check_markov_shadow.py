"""Replay the Markov target identities using exact rational arithmetic."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb


def forward_law(q, length, u):
    """Generate input and kept word jointly, marginalizing the final target."""
    p = 1 - u
    stay = 1 / (q * p)
    switch = (1 - stay) / (q - 1)
    states = {((), (), target): Fraction(1, q) for target in range(q)}
    for _ in range(length):
        next_states = defaultdict(Fraction)
        for (word, output, target), mass in states.items():
            for symbol in range(q):
                transition = stay if symbol == target else switch
                if transition:
                    next_states[word + (target,), output + (target,), symbol] += (
                        mass * p * transition
                    )
                if symbol != target and u:
                    next_states[word + (symbol,), output, target] += (
                        mass * u / (q - 1)
                    )
        states = next_states

    joint = defaultdict(Fraction)
    for (word, output, _), mass in states.items():
        joint[word, output] += mass
    return joint


def reverse_law(q, word, theta):
    """Generate the kept word for a specified input using the reverse rule."""
    states = {((), target): Fraction(1, q) for target in range(q)}
    for symbol in reversed(word):
        next_states = defaultdict(Fraction)
        for (suffix, target), mass in states.items():
            drop = theta if symbol != target else 0
            if drop:
                next_states[suffix, target] += mass * drop
            if drop < 1:
                next_states[(symbol,) + suffix, symbol] += mass * (1 - drop)
        states = next_states

    conditional = defaultdict(Fraction)
    for (output, _), mass in states.items():
        conditional[output] += mass
    return conditional


def target_prefix_mass(q, output, u):
    if not output:
        return Fraction(1)
    stay = 1 / (q * (1 - u))
    switches = sum(left != right for left, right in zip(output, output[1:]))
    return (
        Fraction(1, q)
        * stay ** (len(output) - 1 - switches)
        * ((1 - stay) / (q - 1)) ** switches
    )


def check_one_block(q, length, theta):
    u = Fraction(q - 1, q) * theta
    joint = forward_law(q, length, u)
    checked = 0
    for word in product(range(q), repeat=length):
        reverse = reverse_law(q, word, theta)
        shadow = {
            tuple(symbol for symbol, keep in zip(word, mask) if keep)
            for mask in product((False, True), repeat=length)
        }
        assert reverse.keys() <= shadow
        assert sum(reverse.values()) == 1
        for output in shadow:
            mass = reverse.get(output, Fraction())
            assert joint.pop((word, output), 0) == mass / q**length
            misses = length - len(output)
            assert mass <= (
                q**length
                * (1 - u) ** len(output)
                * (u / (q - 1)) ** misses
                * target_prefix_mass(q, output, u)
            )
            checked += 1

        if theta in (0, 1):
            mean = sum((length - len(y)) * mass for y, mass in reverse.items())
            assert mean == length * u
    assert not joint
    return checked


def check_uniform_shadow_sizes(q, length):
    """Count distinct parents directly and compare to the binomial tail."""
    counts = defaultdict(int)
    for word in product(range(q), repeat=length):
        shadow = {
            tuple(symbol for symbol, keep in zip(word, mask) if keep)
            for mask in product((False, True), repeat=length)
        }
        for output in shadow:
            counts[output] += 1

    for m in range(length + 1):
        expected = sum(comb(length, j) * (q - 1) ** j for j in range(length - m + 1))
        for output in product(range(q), repeat=m):
            assert counts[output] == expected
    return len(counts)


def main():
    theta_grid = (Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(4, 5), Fraction(1))
    comparisons = 0
    parent_counts = 0
    for q, max_length in ((2, 8), (3, 5), (4, 4)):
        for length in range(max_length + 1):
            parent_counts += check_uniform_shadow_sizes(q, length)
            for theta in theta_grid:
                comparisons += check_one_block(q, length, theta)
    print(f"{comparisons:,} conditional probabilities and envelopes checked exactly")
    print(f"{parent_counts:,} uniform-input parent counts checked exactly")


if __name__ == "__main__":
    main()
