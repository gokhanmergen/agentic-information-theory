"""Replay rational identities and three-state KL witnesses."""

from fractions import Fraction as F
from itertools import product

Q = (F(1, 4), F(1, 2), F(1, 4))
ODD = (1, 0, -1)  # U / sqrt(2)
EVEN = (1, -1, 1)


def kernel(sigma):
    return tuple(
        tuple(2 * ODD[i] * ODD[j] + sigma * EVEN[i] * EVEN[j] for j in range(3))
        for i in range(3)
    )


def channel(delta, sigma):
    return tuple(
        tuple(Q[j] * (1 + delta * k) for j, k in enumerate(row))
        for row in kernel(sigma)
    )


def apply_to_score(matrix, score):
    return tuple(sum(p * f for p, f in zip(row, score)) for row in matrix)


def expectation(values):
    return sum(q * v for q, v in zip(Q, values))


def fourth_coefficient(linear, quadratic):
    return expectation(
        b**2 / 2 - a**2 * b / 2 + F(a)**4 / 12
        for a, b in zip(linear, quadratic)
    )


def phi_interval(z, terms=20):
    """Bound (1+z) log(1+z) - z with its convergent power series."""
    assert abs(z) < 1
    partial = sum(
        (-1)**k * z**k / (k * (k - 1)) for k in range(2, terms + 1)
    )
    tail = abs(z)**(terms + 1) / (terms * (terms + 1) * (1 - abs(z)))
    return partial - tail, partial + tail


def divergence_interval(h):
    bounds = tuple(phi_interval(z) for z in h)
    return tuple(expectation(b[i] for b in bounds) for i in range(2))


def check_product_endpoint():
    signs = (-1, 1)
    matrix = channel(F(1, 2), F(1, 2))
    for initial in product(signs, repeat=2):
        row = [F(0), F(0), F(0)]
        for final in product(signs, repeat=2):
            probability = F(1)
            for x, y in zip(initial, final):
                probability *= F(3, 4) if x == y else F(1, 4)
            row[1 - sum(final) // 2] += probability
        assert tuple(row) == matrix[1 - sum(initial) // 2]


def check_coefficients():
    checked = 0
    for sigma_step, delta_step in product(range(20), range(-50, 71)):
        sigma, delta = F(sigma_step, 20), F(delta_step, 100)
        matrix = channel(delta, sigma)
        if any(p <= 0 for row in matrix for p in row):
            continue
        assert all(sum(row) == 1 for row in matrix)
        assert all(
            Q[i] * matrix[i][j] == Q[j] * matrix[j][i]
            for i, j in product(range(3), repeat=2)
        )
        assert apply_to_score(matrix, ODD) == tuple(delta * v for v in ODD)
        assert apply_to_score(matrix, EVEN) == tuple(delta * sigma * v for v in EVEN)
        beta = (1 - delta * sigma) / (2 * (1 - sigma**2))
        quadratic = tuple(beta * v / 2 for v in EVEN)
        out_linear = tuple(F(v) for v in ODD)
        out_quadratic = tuple(sigma * v for v in quadratic)
        output_coeff = expectation(
            b**2 / 2 - delta * a**2 * b / 2 + delta**2 * a**4 / 12
            for a, b in zip(out_linear, out_quadratic)
        )
        observed = fourth_coefficient(ODD, quadratic) - output_coeff
        formula = (1 - delta**2) / 6 - (1 - delta * sigma)**2 / (8 * (1 - sigma**2))
        assert 4 * observed == formula  # ODD = U / sqrt(2)
        if sigma == F(1, 2):
            assert formula == delta * (4 - 5 * delta) / 24
        checked += 1
    return checked


def check_negative_witnesses():
    for step in range(1, 40):
        delta, sigma = F(-step, 100), F(1, 2)
        t = abs(delta) / 8
        beta = (2 - delta) / 3
        h = tuple(t * a + t*t * beta * b / 2 for a, b in zip(ODD, EVEN))
        assert expectation(h) == 0 and all(1 + z > 0 for z in h)
        output_h = apply_to_score(channel(delta, sigma), h)
        _, input_upper = divergence_interval(h)
        output_lower, _ = divergence_interval(output_h)
        assert output_lower > delta**2 * input_upper
    return 39


if __name__ == "__main__":
    check_product_endpoint()
    coefficients = check_coefficients()
    witnesses = check_negative_witnesses()
    print(f"Verified 4 product-channel rows, {coefficients} rational cases, "
          f"and {witnesses} strict KL witnesses.")
