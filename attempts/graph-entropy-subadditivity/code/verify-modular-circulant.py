"""Check the Paley fitting witnesses using exact arithmetic over prime fields."""

from itertools import product
from math import prod


def rank_mod(matrix, prime):
    """Compute the rank in place by modular Gaussian elimination."""
    rank = 0
    for column in range(len(matrix[0])):
        pivot = next(
            (i for i in range(rank, len(matrix)) if matrix[i][column]), None
        )
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        pivot_row = matrix[rank]
        inverse = pow(pivot_row[column], -1, prime)
        for row in matrix[rank + 1 :]:
            if row[column]:
                scale = row[column] * inverse
                for j in range(column, len(row)):
                    row[j] = (row[j] - scale * pivot_row[j]) % prime
        rank += 1
        if rank == len(matrix):
            break
    return rank


def paley_nonedge_differences(prime):
    squares = {x * x % prime for x in range(1, prime)}
    nonedges = set(range(prime)) - squares
    assert len(nonedges) == (prime + 1) // 2
    assert {-x % prime for x in nonedges} == nonedges
    return nonedges


def singleton_factor(value, nonedges, prime):
    return prod(1 - value * pow(a, -1, prime) for a in nonedges if a) % prime


def difference(left, right, prime):
    return tuple((x - y) % prime for x, y in zip(left, right))


def circulant_matrix(prime, dimension, witness):
    points = list(product(range(prime), repeat=dimension))
    values = {point: witness(point) for point in points}
    return [
        [values[difference(left, right, prime)] for right in points]
        for left in points
    ]


def verify_or_power(prime, exponent, full_matrix=False):
    nonedges = paley_nonedge_differences(prime)
    multiplier = min(nonedges - {0})
    assert nonedges & {multiplier * x % prime for x in nonedges} == {0}
    pairs, odd = divmod(exponent, 2)

    def project(point):
        paired = tuple(
            (point[2 * i] - multiplier * point[2 * i + 1]) % prime
            for i in range(pairs)
        )
        return paired + point[2 * pairs :]

    def quotient_witness(point):
        indicator = int(not any(point[:pairs]))
        if odd:
            indicator *= singleton_factor(point[-1], nonedges, prime)
        return indicator

    def witness(point):
        return quotient_witness(project(point))

    for point in product(nonedges, repeat=exponent):
        assert witness(point) == int(not any(point))

    rank = rank_mod(circulant_matrix(prime, pairs + odd, quotient_witness), prime)
    expected = prime**pairs * len(nonedges)**odd
    assert rank == expected
    if full_matrix:
        assert rank_mod(circulant_matrix(prime, exponent, witness), prime) == rank
    print(f"OR: p={prime}, s={exponent}, rank={rank}, full matrix={full_matrix}")


def verify_strong_cube():
    prime, exponent = 5, 3
    nonedges = paley_nonedge_differences(prime)

    def witness(point):
        return prod(singleton_factor(x, nonedges, prime) for x in point) % prime

    for point in product(range(prime), repeat=exponent):
        if any(x in nonedges - {0} for x in point):
            assert witness(point) == 0
    assert witness((0, 0, 0)) == 1
    rank = rank_mod(circulant_matrix(prime, exponent, witness), prime)
    assert rank == len(nonedges)**exponent
    print(f"strong: p={prime}, k={exponent}, rank={rank}, full matrix=True")


def main():
    for prime in (5, 13):
        for exponent in (1, 2, 3, 4):
            verify_or_power(prime, exponent, full_matrix=(prime, exponent) == (5, 3))
    verify_strong_cube()


if __name__ == "__main__":
    main()
