#!/usr/bin/env python3
"""Audit convexity consequences of Papailiopoulos's pinned capacity cells."""

import argparse
import bisect
import csv
import hashlib
from collections import defaultdict
from fractions import Fraction
from pathlib import Path


DATA_SHA256 = "c22be7142107849c2b6ccb89df8f84b4cf6a0a990a20c677aebe797c07aacc21"


def slope(left, right):
    return (right[1] - left[1]) / (right[0] - left[0])


def lower_hull(points):
    hull = []
    for point in points:
        while len(hull) >= 2 and slope(hull[-2], hull[-1]) >= slope(hull[-1], point):
            hull.pop()
        hull.append(point)
    return hull


def endpoint_values(path):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == DATA_SHA256
    lower = defaultdict(list)
    upper = defaultdict(list)
    preceding_right = Fraction(0)
    with path.open(newline="") as source:
        for index, row in enumerate(csv.DictReader(source), 1):
            left = Fraction(row["left"])
            right = Fraction(row["right"])
            lower_rate = Fraction(row["lower_ratio"])
            upper_rate = Fraction(row["upper_ratio"])
            assert left == preceding_right < right
            assert 0 <= lower_rate <= upper_rate <= 1
            assert index == int(row["cell"])
            for endpoint in (left, right):
                lower[endpoint].append((1 - endpoint) * lower_rate)
                upper[endpoint].append((1 - endpoint) * upper_rate)
            preceding_right = right
    assert index == 4931 and preceding_right == 1
    for endpoint in (Fraction(0), Fraction(1)):
        lower[endpoint].append(1 - endpoint)
        upper[endpoint].append(1 - endpoint)
    return lower, upper


def hull_values(hull, endpoints):
    xs = [point[0] for point in hull]
    for endpoint in endpoints:
        index = min(bisect.bisect_right(xs, endpoint) - 1, len(hull) - 2)
        left, right = hull[index : index + 2]
        yield left[1] + (endpoint - left[0]) * slope(left, right)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cells", type=Path)
    lower, upper = endpoint_values(parser.parse_args().cells)
    endpoints = sorted(lower)
    upper_hull = lower_hull((x, min(upper[x])) for x in endpoints)
    lower_hull_points = lower_hull((x, min(lower[x])) for x in endpoints)
    min_slack, min_at = min(
        (value - max(lower[x]), x)
        for x, value in zip(endpoints, hull_values(upper_hull, endpoints))
    )
    max_defect, max_at = max(
        (max(upper[x]) - value, x)
        for x, value in zip(endpoints, hull_values(lower_hull_points, endpoints))
    )
    print(f"cells={len(endpoints) - 1}")
    print(f"upper_hull_vertices={len(upper_hull)}")
    print(f"lower_hull_vertices={len(lower_hull_points)}")
    print(f"minimum_compatibility_slack={min_slack} at d={min_at}")
    print(f"maximum_defect_bound={max_defect} at d={max_at}")
    assert min_slack == 0
    assert upper_hull[0] == (0, 1) and upper_hull[-1] == (1, 0)


if __name__ == "__main__":
    main()
