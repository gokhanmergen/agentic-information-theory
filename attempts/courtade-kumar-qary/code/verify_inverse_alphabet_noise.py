"""Reproduce the finite checks in ../2026-12-06-codex-scheduled.md."""

from fractions import Fraction
from itertools import product
from math import comb, prod


def mean(values, size):
    return sum(values) / Fraction(size)


def score_bounds(p, weighted_posteriors):
    """Enclose E[u log(u/p) - u + p] with exact fractions."""
    partial = error = Fraction()
    for u, weight in weighted_posteriors:
        if u == 0:
            partial += weight * p
            continue
        r = (u - p) / (u + p)
        r2 = r * r
        log_approx = 2 * r * sum(r2**j / (2*j + 1) for j in range(5))
        log_error = 2 * abs(r)**11 / (11 * (1 - r2))
        partial += weight * (u * log_approx - u + p)
        error += weight * u * log_error
    return partial - error, partial + error


def grid_check(q, n):
    points = list(product(range(q), repeat=n))
    size = len(points)
    global_rho = Fraction(1, 2**17 * q)
    dictator_mask = [(i, sum(1 << j for j, x in enumerate(points) if x[i] == a))
                     for i in range(n) for a in range(q)]
    dictator_masks = {mask for i, mask in dictator_mask}
    degrees = [[sum(a == b for a, b in zip(x, y)) for x in points]
               for y in points]
    scores = [(Fraction(), Fraction())] * (1 << size)

    for mask in range(1, 1 << size):
        support = [j for j in range(size) if mask & (1 << j)]
        p = Fraction(len(support), size)
        f = [int(bool(mask & (1 << j))) for j in range(size)]
        slice_means = [
            [Fraction(sum(points[j][i] == a for j in support), size // q)
             for a in range(q)]
            for i in range(n)
        ]
        residual = [f[j] - p - sum(slice_means[i][a] - p for i, a in enumerate(x))
                    for j, x in enumerate(points)]
        epsilon = mean((v*v for v in residual), size)
        assert mean((abs(v)**3 for v in residual), size) <= 49 * epsilon
        assert p >= Fraction(1, 2**9 * q)
        endpoint = p / 256
        assert 16 * q * endpoint**2 <= 1

        for rho in (global_rho, endpoint):
            same = rho + (1-rho) / q
            different = (1-rho) / q
            kernel = [same**k * different**(n-k) for k in range(n+1)]
            posterior = [sum(kernel[row[j]] for j in support) for row in degrees]
            reference = [p + rho * (v-p) for v in f]
            h = [a-b for a, b in zip(posterior, reference)]
            loss = -mean((v * d for v, d in zip(f, h)), size)
            assert mean(h, size) == 0
            assert rho*(1-rho)*epsilon <= loss
            assert mean((d*d for d in h), size) <= rho * loss
            assert mean((abs(d)**3 for d in h), size) <= 125 * rho**3 * epsilon

            bounds = score_bounds(p, ((u, Fraction(1, size)) for u in posterior))
            if rho == global_rho:
                scores[mask] = bounds
            if epsilon:
                ref_lower, _ = score_bounds(
                    p, ((p + rho*(1-p), p), (p*(1-rho), 1-p)),
                )
                assert ref_lower - bounds[1] >= rho**2 * epsilon / (6*p)
            else:
                assert posterior == reference

    benchmark_lower = q * scores[dictator_mask[0][1]][0]
    count = ties = 0
    for labels in product(range(q), repeat=size):
        masks = [0] * q
        for j, z in enumerate(labels):
            masks[z] |= 1 << j
        if all(mask in dictator_masks for mask in masks):
            assert len({i for i, mask in dictator_mask if mask in masks}) == 1
            assert all(scores[mask] == scores[dictator_mask[0][1]] for mask in masks)
            ties += 1
        else:
            assert sum(scores[mask][1] for mask in masks) < benchmark_lower
        count += 1
    assert ties == n * prod(range(1, q+1))
    return (1 << size) - 1, count, ties


def rare_singleton_check(q, n):
    p = Fraction(1, q**n)
    rho = Fraction(1, 2**17 * q)
    assert p < Fraction(1, 2**9 * q)
    same = rho + (1-rho) / q
    different = (1-rho) / q
    _, upper = score_bounds(p, (
        (same**k * different**(n-k), p * comb(n, k) * (q-1)**(n-k))
        for k in range(n+1)
    ))
    assert upper < Fraction(3, 16) * rho**2


def main():
    x = Fraction(1, 4)
    moments = (1/(1-x), x/(1-x)**2, x*(1+x)/(1-x)**3, x*(1+4*x+x*x)/(1-x)**4)
    cubic_sum = sum(coeff * moment for coeff, moment in zip((243, 405, 189, 27), moments))
    assert cubic_sum == 688
    assert 6 + cubic_sum / 16 == 49
    assert (Fraction(256, 257) - Fraction(128, 255)
            - Fraction(125, 512) * Fraction(256, 255)**3) > Fraction(1, 5)
    assert Fraction(255, 256*5) > Fraction(1, 6)
    assert Fraction(64, 257) > Fraction(1, 5)
    assert Fraction(2, 64) < Fraction(3, 16)**2
    assert Fraction(1, 5) - Fraction(3, 16) == Fraction(1, 80)
    for q, n in ((2, 3), (3, 2)):
        fibers, quantizers, ties = grid_check(q, n)
        print(f"q={q}, n={n}: {fibers} fibers at two noise levels, "
              f"{quantizers} quantizers, {ties} dictators")
    for q, n in ((2, 11), (3, 7)):
        rare_singleton_check(q, n)
    print("Constants and two rare singleton bounds passed.")


if __name__ == "__main__":
    main()
