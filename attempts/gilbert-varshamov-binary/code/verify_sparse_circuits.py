"""Check the exact identities used in the binary circuit-expurgation bound."""

from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from math import comb, factorial, prod
from operator import xor


def ball(n, radius):
    return tuple(word for word in range(1 << n) if word.bit_count() <= radius)


def counting_convolution(n, support, steps):
    counts = [int(word == 0) for word in range(1 << n)]
    for _ in range(steps):
        counts = [sum(counts[word ^ step] for step in support)
                  for word in range(1 << n)]
    return sum(counts[word] for word in support)


def check_fourier():
    coefficient_checks = 0
    return_checks = 0
    for n in range(1, 13):
        for radius in range((n + 1) // 2):
            support = ball(n, radius)
            spectrum = [len(support)]
            for weight in range(1, n + 1):
                character = (1 << weight) - 1
                direct = sum((-1) ** (word & character).bit_count()
                             for word in support)
                sphere_coefficient = sum(
                    (-1) ** j * comb(weight - 1, j) * comb(n - weight, radius - j)
                    for j in range(min(weight - 1, radius) + 1)
                )
                assert direct == sphere_coefficient
                spectrum.append(direct)
                coefficient_checks += 1
            if n <= 8:
                for steps in range(1, 9):
                    exact = counting_convolution(n, support, steps)
                    assert exact * (1 << n) == sum(
                        comb(n, weight) * coefficient ** (steps + 1)
                        for weight, coefficient in enumerate(spectrum)
                    )
                    return_checks += 1
    return coefficient_checks, return_checks


def circuit_masks(dimension):
    messages = range(1, 1 << dimension)
    by_size = {}
    for size in range(3, dimension + 2):
        masks = []
        for subset in combinations(messages, size):
            if reduce(xor, subset) != 0:
                continue
            if any(reduce(xor, proper) == 0
                   for count in range(3, size)
                   for proper in combinations(subset, count)):
                continue
            masks.append(sum(1 << (message - 1) for message in subset))
        by_size[size] = masks
        ordered_bases = prod((1 << dimension) - (1 << rank)
                             for rank in range(size - 1))
        assert len(masks) * factorial(size) == ordered_bases
    return by_size


def check_hyperplanes(dimension, odd_circuits):
    messages = range(1, 1 << dimension)
    affine_forms = [
        sum(1 << (message - 1) for message in messages
            if (form & message).bit_count() % 2)
        for form in messages
    ]
    for support in range(1 << len(messages)):
        has_functional = any(support & form == support for form in affine_forms)
        has_odd_circuit = any(support & mask == mask for mask in odd_circuits)
        assert has_functional == (not has_odd_circuit)
    return 1 << len(messages)


def check_means(n, dimension, by_size):
    odd_circuits = [mask for size, masks in by_size.items()
                    if size % 2 for mask in masks]
    checks = 0
    for radius in range((n + 1) // 2):
        odd_count = 0
        for generator in product(range(1 << n), repeat=dimension):
            support = 0
            for message in range(1, 1 << dimension):
                image = reduce(xor, (row for i, row in enumerate(generator)
                                     if message & (1 << i)), 0)
                if image.bit_count() <= radius:
                    support |= 1 << (message - 1)
            odd_count += sum(support & mask == mask for mask in odd_circuits)

        forbidden = ball(n, radius)
        exact_mean = sum(
            Fraction(len(by_size[j + 1]) * counting_convolution(n, forbidden, j),
                     1 << (n * j))
            for j in range(2, dimension + 1, 2)
        )
        assert Fraction(odd_count, 1 << (n * dimension)) == exact_mean
        checks += 1
    return checks


def main():
    coefficient_checks, return_checks = check_fourier()
    hyperplane_checks = 0
    mean_checks = 0
    circuit_count_checks = 0
    for dimension in range(2, 5):
        by_size = circuit_masks(dimension)
        circuit_count_checks += len(by_size)
        odd_circuits = [mask for size, masks in by_size.items()
                        if size % 2 for mask in masks]
        hyperplane_checks += check_hyperplanes(dimension, odd_circuits)
        for n in range(2, 13 // dimension + 1):
            mean_checks += check_means(n, dimension, by_size)

    print(f"{coefficient_checks} coefficient identities, "
          f"{return_checks} convolution identities, "
          f"{circuit_count_checks} circuit counts, "
          f"{hyperplane_checks} hyperplane cases, "
          f"{mean_checks} generator-mean comparisons")


if __name__ == "__main__":
    main()
