"""Finite checks for the base-256 mixture and scalar coordinate change.

Run with Python 3 and NumPy. Gaussian quadrature here uses the composite
midpoint rule in the observation coordinate and ordinary floating point.
"""

from fractions import Fraction
from math import ceil, pi

import numpy as np


BASE = 256


def cantor_atoms(depth):
    """Centers of the equiprobable cylinder intervals, in ascending order."""
    starts = np.zeros(1)
    for digit in range(1, depth + 1):
        starts = (starts[:, None] + np.array([0, (BASE - 1) / BASE**digit])).ravel()
    return starts + 1 / (2 * BASE**depth)


def image_atoms(atoms):
    """Integrate BASE**G using the empirical CDF of the cylinder centers."""
    slopes = BASE ** (np.arange(1, len(atoms)) / len(atoms))
    return np.concatenate(([0.0], np.cumsum(np.diff(atoms) * slopes)))


def observation_intervals(atoms, radius):
    """Merge the windows of fixed radius around the scaled atoms."""
    left, right = atoms[0] - radius, atoms[0] + radius
    for atom in atoms[1:]:
        if atom - radius > right:
            yield left, right
            left = atom - radius
        right = atom + radius
    yield left, right


def normalized_mmse(atoms, gain, max_step):
    centers = gain * (atoms - atoms[0])
    integral = 0.0
    for left, right in observation_intervals(centers, radius=10):
        cells = ceil((right - left) / max_step)
        step = (right - left) / cells
        grid = left + (np.arange(cells) + 0.5) * step
        for block in np.array_split(grid, ceil(cells / 128)):
            residual = block[:, None] - centers
            density = np.exp(-0.5 * residual**2)
            posterior_mean = np.sum(density * residual, axis=1) / density.sum(axis=1)
            integrand = np.sum(density * (residual - posterior_mean[:, None]) ** 2)
            integral += step * integrand
    return integral / (len(atoms) * np.sqrt(2 * pi))


def check_rational_margins():
    eta = Fraction(32, 255)
    dimension = Fraction(1, 8)
    q = Fraction(3, 4)
    assert BASE == 2**8 and 1 + q + q**2 / 2 > 2
    assert eta + 15 < 16
    assert eta**2 + Fraction(135, 15**4) < Fraction(1, 40)
    error = Fraction(6 * 6, 4 * BASE)
    assert Fraction(1, 40) < dimension - error == Fraction(23, 256)
    assert dimension + error == Fraction(41, 256) < Fraction(1, 3)


def observables(step, extra_depth):
    source = cantor_atoms(2 + extra_depth)
    phase_origin = 2 * BASE**2 / (BASE - 1)
    phase_grid = (np.arange(96) + 0.5) / 96
    predicted = np.mean(
        [normalized_mmse(source, phase_origin * BASE**phase, step) for phase in phase_grid]
    )

    samples = []
    for level, tolerance in ((2, 0.08), (3, 0.008), (4, 0.004)):
        atoms = cantor_atoms(level + extra_depth)
        mapped = image_atoms(atoms)
        gain = 2 * BASE**level / (BASE - 1)
        high = normalized_mmse(atoms, gain, step)
        low = normalized_mmse(atoms, gain * 16, step)
        image = np.array(
            [normalized_mmse(mapped, gain * BASE**phase, step) for phase in np.arange(8) / 8]
        )
        assert high > 1 / 3 and low < 1 / 40
        assert np.max(np.abs(image - predicted)) < tolerance
        samples.append((high, low, image.min(), image.max()))
    return predicted, np.array(samples)


if __name__ == "__main__":
    check_rational_margins()
    predicted, results = observables(step=1 / 8, extra_depth=3)
    finer_prediction, finer_results = observables(step=1 / 16, extra_depth=4)
    assert abs(finer_prediction - 1 / 8) < 0.0001
    assert abs(predicted - finer_prediction) < 0.0001
    assert np.max(np.abs(results - finer_results)) < 0.001
    print(f"Rational margins pass. Finite phase average: {finer_prediction:.8f}")
    for level, (high, low, image_min, image_max) in zip((2, 3, 4), finer_results):
        print(f"{level}: source {high:.6f}, {low:.6f}; image [{image_min:.6f}, {image_max:.6f}]")
