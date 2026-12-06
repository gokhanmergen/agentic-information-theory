"""Exact checks of the shared-letter bias for the last-layer availability."""

from fractions import Fraction
from itertools import accumulate, product

from verify_interval_seeds import availability, children, closure


def eligibility_probabilities(lengths, probabilities):
    root = (lengths, len(lengths) - 1, 0)
    penultimate = root[1] - 1
    old_affixes = [node for node in children(root) if node[1] < penultimate]
    final_affixes = [node for node in children(root) if node[1] == penultimate]
    nodes = sorted(node for node in closure(children(root)) if node[1] < penultimate)
    eligible = [Fraction(0) for _ in range(3)]
    for seeds in product((0, 1), repeat=len(nodes)):
        accepted = set()
        probability = Fraction(1)
        for node, seed in zip(nodes, seeds, strict=True):
            p = probabilities[node[1]]
            probability *= p if seed else 1 - p
            if seed and accepted.isdisjoint(children(node)):
                accepted.add(node)
        if accepted.isdisjoint(old_affixes):
            count = sum(accepted.isdisjoint(children(node)) for node in final_affixes)
            eligible[count] += probability
    return eligible


def rejection_law(q, t, delta):
    density = Fraction(q // 2, q)
    rejection = [Fraction(1), Fraction(0), Fraction(0)]
    for a, b, c in product(range(q), repeat=3):
        prefix = t + delta * (int(a < q // 2) + int(b < q // 2) - 2 * density)
        suffix = t + delta * (int(b < q // 2) + int(c < q // 2) - 2 * density)
        assert 0 <= prefix <= 1 and 0 <= suffix <= 1
        rejection[1] += (1 - prefix) / q**3
        rejection[2] += (1 - prefix) * (1 - suffix) / q**3
    return rejection


def check_gain():
    laws = ((Fraction(1, 4), Fraction(1, 4)), (Fraction(1, 3), Fraction(1, 6)))
    cases = 0
    for gaps in product(range(1, 5), repeat=3):
        lengths = tuple(accumulate(gaps, initial=5))
        for probabilities in laws:
            eligibility = eligibility_probabilities(lengths, probabilities)
            assert eligibility[2] >= ((1 - probabilities[0]) * (1 - probabilities[1]))**8
            for t in (Fraction(1, 8), Fraction(1, 4), Fraction(3, 4)):
                delta = t / 4
                independent = availability(lengths, (*probabilities, t))
                assert independent == sum(eligibility[j] * (1 - t)**j for j in range(3))
                for q in (2, 3, 5):
                    rejection = rejection_law(q, t, delta)
                    assert rejection[1] == 1 - t
                    modified = sum(a * b for a, b in zip(eligibility, rejection, strict=True))
                    density = Fraction(q // 2, q)
                    assert modified - independent == eligibility[2] * delta**2 * density * (1 - density)
                    assert modified > independent
                    cases += 1
    return cases


def check_binary_constants():
    parameters = (
        (80, Fraction(1, 32), Fraction(1, 2**32)),
        (68, Fraction(1, 4), Fraction(1, 4)),
    )
    for h, a_three, a_four in parameters:
        error = Fraction(64, 2**(h // 2))
        assert 4 * error <= Fraction(1, 1280)
        assert a_four >= 3 * error
        assert a_three**2 / 2**22 >= 4 * error


if __name__ == "__main__":
    print(f"{check_gain()} exact shared-letter availability comparisons")
    check_binary_constants()
    print("Two binary parameter guarantees verified in exact arithmetic")
