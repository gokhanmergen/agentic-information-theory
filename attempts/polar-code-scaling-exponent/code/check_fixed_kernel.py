"""Exact finite checks for the BMS fixed-kernel attempt. Run with Python 3."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, product
from math import prod
from operator import xor


def encode(word, rows):
    return reduce(xor, (row for i, row in enumerate(rows) if word >> i & 1), 0)


def invertible_rows(n):
    for rows in product(range(1, 1 << n), repeat=n):
        images = [encode(word, rows) for word in range(1 << n)]
        if len(set(images)) == 1 << n:
            yield rows, images


def noise_probs(crossovers):
    return [
        prod(p if word >> i & 1 else 1 - p for i, p in enumerate(crossovers))
        for word in range(1 << len(crossovers))
    ]


def syndrome_probs(matrix_images, probs, k):
    result = [Q(0)] * (1 << k)
    for image, prob in zip(matrix_images, probs):
        result[image % (1 << k)] += prob
    return result


def check_random_hashes():
    cases = 0
    for n in (1, 2, 3):
        matrices = list(invertible_rows(n))
        for k in range(n + 1):
            bucket_count = 1 << k
            for difference in range(1, 1 << n):
                collisions = sum(
                    images[difference] % bucket_count == 0
                    for _, images in matrices
                )
                assert collisions * bucket_count <= len(matrices)
                cases += 1
            for crossovers in product((Q(0), Q(1, 5), Q(1, 2)), repeat=n):
                probs = noise_probs(crossovers)
                for threshold in (Q(1, 4), Q(1, 8), Q(1, 16)):
                    q = [p if p <= threshold else Q(0) for p in probs]
                    uniform = sum(q) / bucket_count
                    spectrum_cost = Q(0)
                    collision_cost = Q(0)
                    listed = [i for i, p in enumerate(probs) if p >= threshold]
                    for _, images in matrices:
                        spectrum_cost += sum(
                            (p - uniform) ** 2
                            for p in syndrome_probs(images, q, k)
                        )
                        counts = Counter(images[i] % bucket_count for i in listed)
                        collision_cost += sum(
                            probs[i] for i in listed
                            if counts[images[i] % bucket_count] > 1
                        )
                    assert spectrum_cost <= len(matrices) * sum(p * p for p in q)
                    assert collision_cost <= (
                        len(matrices) * len(listed) * sum(probs[i] for i in listed)
                        / bucket_count
                    )
                    cases += 2
    return cases


def check_distance_bounds():
    cases = 0
    p = Q(1, 5)
    z = Q(4, 5)
    n = 3
    for rows, images in invertible_rows(n):
        inverse = [0] * (1 << n)
        for word, image in enumerate(images):
            inverse[image] = word
        for k in range(1, n + 1):
            # The Fourier character indexed by a syndrome mask pulls back
            # to the matching combination of columns of the inverse.
            crossovers = (Q(0), p, Q(1, 2))
            syndromes = syndrome_probs(inverse, noise_probs(crossovers), k)
            chi_squared = (1 << k) * sum(q * q for q in syndromes) - 1
            weights = [
                prod(
                    (1 - 2 * crossover) ** 2
                    for j, crossover in enumerate(crossovers)
                    if (inverse[1 << j] & mask).bit_count() % 2
                )
                for mask in range(1, 1 << k)
            ]
            assert chi_squared == sum(weights)
            # Average across independently drawn labels.
            averaged_chi_squared = Q(0)
            labels = (Q(0), p, Q(1, 2))
            rho = sum((1 - 2 * r) ** 2 for r in labels) / len(labels)
            for label_vector in product(labels, repeat=n):
                probs = syndrome_probs(inverse, noise_probs(label_vector), k)
                averaged_chi_squared += (1 << k) * sum(q * q for q in probs) - 1
            averaged_chi_squared /= len(labels) ** n
            assert averaged_chi_squared == sum(
                rho ** sum(
                    (inverse[1 << j] & mask).bit_count() % 2 for j in range(n)
                )
                for mask in range(1, 1 << k)
            )

            i = k - 1
            suffixes = range(0, 1 << n, 1 << (i + 1))
            coset_overlap = sum(z ** images[(1 << i) ^ s].bit_count() for s in suffixes)
            expanded_overlap = Q(0)
            for prefix in range(1 << i):
                for output in range(1 << n):
                    left = [
                        2 ** (n - (output ^ images[prefix ^ s]).bit_count())
                        for s in suffixes
                    ]
                    right = [
                        2 ** (n - (output ^ images[prefix ^ (1 << i) ^ s]).bit_count())
                        for s in suffixes
                    ]
                    pair_sum = sum(left) * sum(right)
                    assert pair_sum ** 2 >= sum(a * a for a in left) * sum(b * b for b in right)
                    expanded_overlap += Q(pair_sum, 5 ** n * (1 << (n - 1)))
            assert expanded_overlap == coset_overlap
            cases += 3
    return cases


def posterior_labels(inverse_images, probs, i):
    joint = syndrome_probs(inverse_images, probs, i + 1)
    labels = defaultdict(Q)
    for prefix in range(1 << i):
        q0, q1 = joint[prefix], joint[prefix + (1 << i)]
        if q0 + q1:
            labels[min(q0, q1) / (q0 + q1)] += q0 + q1
    return dict(labels)


def children_for_arikan(labels):
    children = [defaultdict(Q), defaultdict(Q)]
    for p, q in product(labels, repeat=2):
        prob = labels[p] * labels[q]
        for i in range(2):
            for label, mass in posterior_labels((0, 1, 3, 2), noise_probs((p, q)), i).items():
                children[i][label] += prob * mass
    return children


def tensor_rows(rows, n):
    return tuple(
        sum(((a >> i & 1) * b) << (i * n) for i in range(2))
        for a, b in product((1, 3), rows)
    )


def check_tensor_and_sc():
    cases = 0
    for p in (Q(1, 5), Q(1, 3), Q(1, 2)):
        rows = (1,)
        n = 1
        leaves = [{p: Q(1)}]
        for _ in range(3):
            rows = tensor_rows(rows, n)
            n *= 2
            images = [encode(word, rows) for word in range(1 << n)]
            inverse = [0] * (1 << n)
            for word, image in enumerate(images):
                inverse[image] = word
            leaves = [child for parent in leaves for child in children_for_arikan(parent)]
            probs = noise_probs((p,) * n)
            for i, labels in enumerate(leaves):
                assert labels == posterior_labels(inverse, probs, i)
                cases += 1

            if n > 4:
                continue
            for size in range(n + 1):
                for info in combinations(range(n), size):
                    valid = [u for u in range(1 << n) if all(
                        u >> i & 1 == 0 for i in range(n) if i not in info
                    )]
                    genie_errors = [Q(0)] * n
                    sc_error = Q(0)
                    for u, noise in product(valid, range(1 << n)):
                        y = images[u] ^ noise
                        sent_prob = probs[noise] / len(valid)
                        actual_prefix = 0
                        for i in info:
                            mask = (1 << i) - 1
                            true_prefix = u & mask
                            for prefix, genie in ((actual_prefix, False), (true_prefix, True)):
                                likelihood = [Q(0), Q(0)]
                                for full in range(prefix, 1 << n, 1 << i):
                                    likelihood[full >> i & 1] += probs[y ^ images[full]]
                                decision = int(likelihood[1] > likelihood[0])
                                if genie and decision != (u >> i & 1):
                                    genie_errors[i] += sent_prob
                                if not genie:
                                    actual_prefix |= decision << i
                        if actual_prefix != u:
                            sc_error += sent_prob
                    for i in info:
                        assert genie_errors[i] == sum(r * m for r, m in leaves[i].items())
                        cases += 1
                    assert sc_error <= sum(genie_errors)
                    cases += 1
    return cases


if __name__ == "__main__":
    hashes = check_random_hashes()
    distances = check_distance_bounds()
    sc = check_tensor_and_sc()
    print(f"{hashes} hash, {distances} distance, and {sc} tensor/SC checks passed")
