"""Exact finite checks for the sparse covert-composition proof."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod


def output_checks(rows, max_length):
    alphabet = range(len(rows[0]))
    null = rows[0]
    likelihoods = [[p / q for p, q in zip(row, null)] for row in rows]
    centered = [[ratio - 1 for ratio in row] for row in likelihoods]
    norm_bound_sq = max(
        F(1),
        *(sum(q * u**2 for q, u in zip(null, row)) for row in centered),
    )

    checked = 0
    for length in range(1, max_length + 1):
        words_by_counts = defaultdict(list)
        for word in product(range(len(rows)), repeat=length):
            counts = tuple(word.count(i) for i in range(1, len(rows)))
            words_by_counts[counts].append(word)
        outputs = [
            (z, prod(null[symbol] for symbol in z))
            for z in product(alphabet, repeat=length)
        ]

        for counts, words in words_by_counts.items():
            weight = sum(counts)
            frequency = F(weight, length)
            iid_centered = [
                sum(F(m, length) * centered[i][symbol] for i, m in enumerate(counts, 1))
                for symbol in alphabet
            ]
            distance_sq = fixed_norm_sq = iid_norm_sq = F(0)
            for z, null_mass in outputs:
                fixed = sum(prod(likelihoods[i][a] for i, a in zip(word, z)) for word in words)
                fixed /= len(words)
                iid = prod(1 + iid_centered[a] for a in z)
                distance_sq += null_mass * (fixed - iid) ** 2
                fixed_norm_sq += null_mass * fixed**2
                iid_norm_sq += null_mass * iid**2

            orthogonal_sum = envelope = F(0)
            radius = norm_bound_sq * weight**2 / length
            norm_envelope = sum(radius**j / factorial(j) for j in range(length + 1))
            assert fixed_norm_sq <= norm_envelope
            assert iid_norm_sq <= norm_envelope
            for degree in range(length + 1):
                fixed_activity = F(comb(weight, degree), comb(length, degree))
                iid_activity = frequency**degree
                assert fixed_activity <= iid_activity
                if weight:
                    assert iid_activity - fixed_activity <= iid_activity * comb(degree, 2) / weight
                prefixes = defaultdict(int)
                for word in words:
                    prefixes[word[:degree]] += 1
                tensor_norm_sq = F(0)
                for z in product(alphabet, repeat=degree):
                    fixed_term = sum(
                        (multiplicity * prod(centered[i][a] for i, a in zip(prefix, z))
                         for prefix, multiplicity in prefixes.items()),
                        F(0),
                    ) / len(words)
                    iid_term = prod(iid_centered[a] for a in z)
                    tensor_norm_sq += prod(null[a] for a in z) * (fixed_term - iid_term) ** 2
                    checked += 1
                if weight and degree >= 2:
                    bound = 9 * norm_bound_sq**degree * iid_activity**2 * F(comb(degree, 2), weight)**2
                    assert tensor_norm_sq <= bound
                    envelope += 9 * radius**degree * F(comb(degree, 2), weight)**2 / factorial(degree)
                else:
                    assert tensor_norm_sq == 0
                orthogonal_sum += comb(length, degree) * tensor_norm_sq
            assert distance_sq == orthogonal_sum <= envelope

    return checked


def face_checks():
    """At d·b = 1 in bits, the minimizing shifts have b1 = b2 and b4 = 0."""
    axis = (1, -1, 0)
    transverse = (1, 1, -2)
    target = tuple(F(a, 4) for a in axis)
    directions = [
        tuple(t + F(j, 8) for t, j in zip(target, transverse)),
        tuple(t - F(j, 8) for t, j in zip(target, transverse)),
        target,
        tuple(2 * t + F(j, 8) for t, j in zip(target, transverse)),
    ]

    def inner(u, v):
        return sum(a * b for a, b in zip(u, v)) / 3

    assert all(sum(u) == 0 and min(u) >= -1 for u in directions)
    assert inner(target, transverse) == 0
    support = [inner(target, u) / inner(target, target) for u in directions]
    assert support == [1, 1, 1, 2]

    bob_null = (F(1, 2), F(1, 8), F(1, 4), F(1, 8))
    bob_constant = (F(1), F(0), F(0), F(0))
    bob_variable = (F(1, 2), F(1, 2), F(0), F(0))
    log_ratios = {F(1): 0, F(2): 1, F(4): 2}
    variances = []
    for row in (bob_variable, bob_variable, bob_constant, bob_constant):
        law = [(p, log_ratios[p / q]) for p, q in zip(row, bob_null) if p]
        mean = sum(p * ell for p, ell in law)
        assert mean == 1
        variances.append(sum(p * (ell - mean) ** 2 for p, ell in law))
    assert variances == [1, 1, 0, 0]

    checked = 0
    face_variances = set()
    denominator = 16
    for a in range(denominator + 1):
        for b in range(denominator + 1 - a):
            for c in range(denominator + 1 - a - b):
                d = denominator - a - b - c
                mixture = tuple(F(n, denominator) for n in (a, b, c, d))
                shift = tuple(sum(w * u[i] for w, u in zip(mixture, directions)) for i in range(3))
                assert inner(target, shift) >= inner(target, target)
                assert inner(shift, shift) >= inner(target, target)
                assert (shift == target) == (a == b and d == 0)
                if shift == target:
                    face_variances.add(sum(w * v for w, v in zip(mixture, variances)))
                checked += 1
    assert min(face_variances) == 0 and max(face_variances) == 1
    return checked


if __name__ == "__main__":
    binary_output = (
        (F(2, 5), F(3, 5)),
        (F(4, 5), F(1, 5)),
        (F(0), F(1)),
    )
    ternary_output = (
        (F(1, 3), F(1, 2), F(1, 6)),
        (F(1, 2), F(0), F(1, 2)),
        (F(0), F(2, 3), F(1, 3)),
    )
    coefficient_checks = output_checks(binary_output, 6) + output_checks(ternary_output, 5)
    mixture_checks = face_checks()
    print(f"Passed {coefficient_checks:,} tensor-coordinate checks and {mixture_checks:,} mixture checks.")
