"""Check all 36 old outer rays. Run with Python 3.10+ (stdlib only)."""
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path
from random import Random

from pyritohedral_slice_lib import candidate_cuts, norm_int, orbit_sum
from verify_symmetric_phase_transition import (
    dd_exact_dual, generate_group, orbits_of_group, rank_exact_rat, rank_vec_n,
    shannon_ineqs_full,
)

GROUP = generate_group([(0, 1, 2, 3, 5, 4), (1, 4, 3, 5, 0, 2)])
ORBITS, _ = orbits_of_group(GROUP)
PAIRS = [(0, 2), (1, 3), (4, 5)]


def load(name):
    return json.loads(Path(__file__).with_name(name).read_text())


def mirror(x):
    return x[:3] + (x[4], x[3]) + x[5:]


def averaged(spaces, prime):
    assert prime in (2, 10007)
    assert len(spaces) == 6 and len({len(v) for space in spaces for v in space}) == 1
    h = rank_vec_n(spaces, prime)
    return norm_int([sum(h[m] for m in o) * (24 // len(o)) for o in ORBITS])


def chiral(kind):
    # Three blocks in cyclic order. Each list below describes spanning rows.
    rng = Random(20261212)
    d = [5, 6, 9, 6, 7, 9, 6][kind]
    def vector():
        return [rng.randrange(10007) for _ in range(d)]

    def combine(rows, weights):
        return [sum(a*b for a, b in zip(col, weights)) for col in zip(*rows)]

    def mix(*rows):
        return combine(rows, [rng.randrange(10007) for _ in rows])

    line = [vector() for _ in range(3)]
    edge = [[vector(), vector()] for _ in range(3)]
    spaces = [None] * 6
    for i, pair in enumerate(PAIRS):
        prev, curr = edge[i-1], edge[i]
        nxt = line[(i+1) % 3]
        private = [vector() for _ in range(3)]
        for b, label in enumerate(pair):
            if kind <= 2:
                m = 2 if kind == 2 else 1
                spaces[label] = [line[i]] + [
                    mix(nxt, *private[:2*m-1]) for _ in range(m)]
            elif kind == 3:
                spaces[label] = [mix(*prev), mix(*prev, *curr)]
            elif kind == 4:
                spaces[label] = [mix(line[0], prev[0]),
                                 mix(line[0], prev[0], curr[0], private[0])]
            elif kind == 5:
                spaces[label] = [mix(*line), mix(*line, prev[0]),
                                 mix(*line, prev[0], curr[0], private[0])]
            else:
                # On prev the two functionals have rows (-1,1), (-1,-1).
                # Choose a kernel vector and a lift of 1 for each.
                spaces[label] = [combine(prev, [1, 1-2*b]),
                                 combine([prev[1], curr[b]], [1-2*b, -1])]
    return spaces


def separator():
    cert = load("pyritohedral_slice_cert.json")
    a, b = cert["A"], cert["B"]
    ci = [{a | 64: 1, a: -1}, {b | 64: 1, b: -1},
          {64: 1, a: -1, b: -1, a | b: 1}]
    shannon = shannon_ineqs_full(7)
    result = [Fraction(0)] * 128
    for terms, y in cert["support"]:
        assert dict(terms) in shannon and Fraction(y) > 0
        for m, v in dict(terms).items():
            result[m] += v * Fraction(y)
    for form, y in zip(ci, cert["lam"]):
        for m, v in form.items():
            result[m] += v * Fraction(y)
    assert not any(result[64:])
    cut = tuple(83*x for x in orbit_sum(dict(enumerate(result[1:64], 1)), ORBITS))
    assert cut == (0, -9, 0, 8, -3, 0, 13, -9, 0, 0)
    return cut


def dot(c, r):
    return sum(x*y for x, y in zip(c, r))


def main():
    assert len(GROUP) == 24 and [o[0] for o in ORBITS] == [1,3,5,7,11,15,19,23,31,63]
    cuts = candidate_cuts(ORBITS)
    active = [c for c, p in cuts if p[0] == "shannon"]
    while True:
        rays = set(map(tuple, dd_exact_dual(list(map(list, active)), 10)))
        missing = [c for c, _ in cuts if any(dot(c, r) < 0 for r in rays)]
        if not missing:
            break
        active.extend(missing[:20])
    assert len(rays) == 36
    facets = dd_exact_dual(list(map(list, sorted(rays))), 10)
    assert len(facets) == 29
    assert rank_exact_rat(list(rays), 10) == 10
    old = load("symmetric_phase_transition_certs.json")["exact_slices"]["(S2^3):S3"]
    realized = set()
    for obj in old["rays"]:
        w = obj["witness"]
        r = averaged([w["vecs"][i] for i in (0, 2, 1, 3, 4, 5)], w["p"])
        assert r == mirror(r) and r in rays
        realized.add(r)
    assert len(realized) == 18
    for k in range(7):
        r = averaged(chiral(k), 10007)
        print("Witness", k, r)
        assert r in rays and r[3] < r[4]
        realized.update((r, mirror(r)))
    assert rank_exact_rat(list(realized), 10) == 10
    c = separator()
    excluded = {r for r in rays if min(dot(c, r), dot(mirror(c), r)) < 0}
    assert len(realized) == 32 and len(excluded) == 4 and rays - realized == excluded
    print("Outer cone: 29 facets, 36 rays. Realized 32, separated 4.")
    faces = {frozenset(rays)}
    for f in facets:
        tight = {r for r in rays if dot(f, r) == 0}
        faces.update([face & tight for face in faces])
    exact = [face for face in faces if not (face & excluded)]
    # Every face is an intersection of facets. Discard smaller covered faces.
    maximal = []
    for face in sorted(exact, key=len, reverse=True):
        if not any(face <= other for other in maximal):
            maximal.append(face)
    dimensions = Counter(rank_exact_rat(list(f), 10) for f in maximal)
    assert (len(faces), len(exact)) == (8992, 7464)
    assert dimensions == {9: 12, 8: 7}
    print("Exact faces", len(exact), "of", len(faces), "maximal by dimension", dimensions)
    for f in facets:
        if all(dot(f, r) > 0 for r in excluded):
            print("Exact facet", f)
    for r in sorted(excluded):
        print("Excluded", r, min(dot(c, r), dot(mirror(c), r)))


if __name__ == "__main__":
    main()
