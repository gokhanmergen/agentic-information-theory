"""Exact GF(2) and rational checks for the sharp parity-defect construction."""

from fractions import Fraction
from itertools import chain
from random import Random


def degree(poly):
    return poly.bit_length() - 1


def poly_mod(poly, modulus):
    while degree(poly) >= degree(modulus):
        poly ^= modulus << (degree(poly) - degree(modulus))
    return poly


def poly_mul(left, right):
    result = 0
    while right:
        if right & 1:
            result ^= left
        left <<= 1
        right >>= 1
    return result


def poly_gcd(left, right):
    while right:
        left, right = right, poly_mod(left, right)
    return left


def irreducible(modulus):
    x = poly_mod(2, modulus)
    power = x
    for exponent in range(1, degree(modulus) + 1):
        power = poly_mod(poly_mul(power, power), modulus)
        if exponent <= degree(modulus) // 2 and poly_gcd(power ^ x, modulus) != 1:
            return False
    return power == x


def poly_pow_mod(base, exponent, modulus):
    result = 1
    while exponent:
        if exponent & 1:
            result = poly_mod(poly_mul(result, base), modulus)
        base = poly_mod(poly_mul(base, base), modulus)
        exponent >>= 1
    return result


def rank(*spaces):
    pivots = {}
    for vector in chain.from_iterable(spaces):
        while vector:
            pivot = degree(vector)
            if pivot not in pivots:
                pivots[pivot] = vector
                break
            vector ^= pivots[pivot]
    return len(pivots)


def intersection_dim(left, right):
    return rank(left) + rank(right) - rank(left, right)


def apply_columns(columns, vector):
    output = 0
    while vector:
        bit = vector & -vector
        output ^= columns[degree(bit)]
        vector ^= bit
    return output


def defects(basis, translation, multiplier, seed, parity):
    m_seed = [multiplier(x) for x in seed]
    t_parity = [translation(x) for x in parity]
    t2_parity = [translation(x) for x in t_parity]
    commutator = [multiplier(translation(x)) ^ translation(translation(multiplier(x)))
                  for x in basis]
    return (
        rank(seed, m_seed) - rank(seed),
        rank(commutator),
        rank(seed, parity) - rank(parity),
        rank(parity, t2_parity) - rank(parity),
        intersection_dim(parity, t_parity),
    )


def check_packing(basis, translation, multiplier, seed, parity):
    dim = len(basis)

    def identity(x):
        return x

    def translation_squared(x):
        return translation(translation(x))

    def place(x, axis):
        return x << (axis * dim)

    def graph(*maps):
        return [sum(place(image(x), i) for i, image in enumerate(maps)) for x in basis]

    def pack(space):
        return [place(x, axis) for axis in range(4) for x in space]

    axes = [[place(x, axis) for x in basis] for axis in range(4)]
    omega0 = graph(identity, identity, identity, identity)
    omega1 = graph(translation_squared, translation, identity, translation)
    omega2 = graph(translation, identity, identity, translation)
    omega3 = graph(lambda x: multiplier(translation(x)), identity,
                   lambda x: multiplier(translation(x)), translation)
    omega4 = graph(lambda x: translation_squared(multiplier(x)), identity, multiplier, identity)
    packed_seed = pack(seed)
    packed_parity = pack(parity)

    def free_axes(*omitted):
        return list(chain.from_iterable(axis for i, axis in enumerate(axes) if i not in omitted))

    def projection_constraint(graph_space, i, j):
        return graph_space + free_axes(i, j)

    def comparison(left, right, i, j):
        return rank(left, right, free_axes(i, j)) - 3 * dim

    assert rank(*axes) == 4 * dim
    for space in (omega0, omega1, omega2, omega3, packed_seed, packed_parity):
        assert rank(space, free_axes()) == 4 * dim
    for graph_space in (omega0, omega1, omega2, omega3):
        for i in range(4):
            assert rank(graph_space, free_axes(i)) == 4 * dim
            assert intersection_dim(graph_space, free_axes(i)) == 0
    for graph_space, pairs in ((omega1, [(1, 3)]), (omega2, [(1, 2), (0, 3)]),
                               (omega3, [(0, 2)])):
        for i, j in pairs:
            parent = projection_constraint(omega0, i, j)
            assert rank(parent, graph_space) == rank(parent)
    for parent in (projection_constraint(omega0, 1, 3), projection_constraint(omega3, 2, 3),
                   projection_constraint(omega1, 0, 2)):
        assert rank(parent, omega4) == rank(parent)
    assert rank(omega4, free_axes(0)) == 4 * dim
    for space in (packed_seed, packed_parity):
        dimensions = [intersection_dim(space, axis) for axis in axes]
        assert rank(space) == sum(dimensions)
        for j in range(1, 4):
            common = intersection_dim(space, projection_constraint(omega0, 0, j))
            free = sum(dimensions[i] for i in range(4) if i not in (0, j))
            assert dimensions[0] + dimensions[j] == 2 * (common - free)

    assert comparison(omega1, omega2, 2, 3) == 0
    assert comparison(omega1, omega2, 0, 1) == 0
    assert comparison(omega3, omega4, 0, 1) == 0
    assert comparison(omega2, omega3, 1, 3) == 0
    seed_dim = rank(packed_seed) // 4
    parity_dim = rank(packed_parity) // 4
    assert intersection_dim(packed_seed, projection_constraint(omega3, 2, 3)) == 3 * seed_dim
    assert intersection_dim(packed_seed, packed_parity) == 4 * seed_dim
    assert intersection_dim(packed_parity, projection_constraint(omega1, 1, 2)) == 2 * parity_dim
    assert intersection_dim(packed_parity, projection_constraint(omega1, 0, 2)) == 3 * parity_dim - 1


def check_witness(q):
    m = degree(q)
    n = 2**m - 1
    assert irreducible(q)
    assert poly_pow_mod(2, n, q) == 1
    assert all(poly_pow_mod(2, power, q) != 1 for power in range(1, n))

    # Replace Y in the polynomial sum(q_i Y^(2^i-1)) with t^2+t+h.
    substitution = 0b110 | int(m >= 2)
    terms = {2**i - 1 for i in range(m + 1) if q & (1 << i)}
    modulus = 0
    power = 1
    for k in range(n + 1):
        if k in terms:
            modulus ^= power
        power = poly_mul(power, substitution)
    dim = 2 * n
    assert degree(modulus) == dim
    assert irreducible(modulus)

    multiplier_factor = poly_mod(poly_mul(substitution, substitution), modulus)

    def translation(x):
        return poly_mod(x << 1, modulus)

    def multiplier(x):
        return poly_mod(poly_mul(multiplier_factor, poly_mul(x, x)), modulus)

    parity = [1 << (2 * i) for i in range(n)]
    seed = [poly_pow_mod(multiplier_factor, 2**i - 1, modulus) for i in range(m)]
    basis = [1 << i for i in range(dim)]
    assert rank([multiplier(x) for x in basis]) == dim
    assert rank([translation(x) for x in basis]) == dim
    assert (rank(seed), rank(parity)) == (m, n)
    assert defects(basis, translation, multiplier, seed, parity) == (0, 0, 0, 1, 0)
    check_packing(basis, translation, multiplier, seed, parity)
    return dim


def check_random_configurations():
    rng = Random(20261208)
    checks = 0
    for dim in range(1, 10):
        basis = [1 << i for i in range(dim)]

        def random_operator():
            images = basis.copy()
            if dim >= 2:
                for _ in range(3 * dim):
                    left, right = rng.sample(range(dim), 2)
                    images[left] ^= images[right]
            return lambda x: apply_columns(images, x)

        for _ in range(75):
            translation = random_operator()
            multiplier = random_operator()
            seed = [rng.randrange(1 << dim) for _ in range(rng.randrange(dim + 1))]
            parity = [rng.randrange(1 << dim) for _ in range(rng.randrange(dim + 1))]
            a, b, c, d, e = defects(basis, translation, multiplier, seed, parity)
            for level in range(9):
                weight = 2**level
                bound = (dim + weight * level * (a + c) + (weight * (level - 2) + 2) * (b + d)
                         + (weight - 1) * e)
                assert weight * rank(seed) <= bound
                checks += 1
    return checks


def check_envelope():
    checks = 0
    for m in range(12):
        left = max(2, 2**(m + 1) - 2)
        right = 2**(m + 2) - 2
        for numerator in range(18):
            fraction = Fraction(numerator, 17)
            seed = m + fraction
            dimension = left + fraction * (right - left)
            bounds = [2**level * (seed - level + 2) - 2 for level in range(16)]
            assert dimension == max(2, *bounds)
            checks += 1
    return checks


if __name__ == "__main__":
    dimensions = [check_witness(q) for q in (3, 7, 11, 19, 37, 67)]
    print(f"Verified six GF(2) witnesses and their eleven-label packings: D={dimensions}")
    print(f"Verified {check_random_configurations()} exact dimension bounds with arbitrary defects")
    print(f"Verified {check_envelope()} exact rational envelope checks")
