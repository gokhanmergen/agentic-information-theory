"""Check five-variable minors of the six-variable dihedral counterexample."""

import json
from itertools import combinations, permutations
from pathlib import Path


# DFZ v3, equations (1)-(24) and (36)-(39), in source order. AX/YZ/C
# denotes I(AX; YZ | C), and a leading digit gives its coefficient.
INEQUALITIES = {
    1: ("A/B", "A/B/C A/B/D C/D/E A/E"),
    2: ("A/B", "A/B/C A/C/D A/D/E B/E"),
    3: ("A/B", "A/C A/B/D B/E/C A/D/CE"),
    4: ("A/B", "A/C A/B/DE B/D/C A/E/CD"),
    5: ("A/B", "A/C B/D/C A/E/D A/B/CE B/C/DE"),
    6: ("A/B", "A/C B/D/E D/E/C A/B/CD A/C/DE"),
    7: ("A/B", "A/C/D A/E/C B/D B/D/CE A/B/DE"),
    8: ("2A/B", "A/B/C A/B/D A/B/E C/D CD/E"),
    9: ("2A/B", "A/C A/B/D A/B/E D/E B/DE/C"),
    10: ("2A/B", "A/B/C A/B/D C/D A/E B/D/E A/C/DE"),
    11: ("A/BC", "A/C/BD A/CE A/B/DE B/D/CE"),
    12: ("A/BC", "A/C A/B/D A/D/E B/E/C A/C/BE C/E/BD"),
    13: ("A/BC", "A/B/D A/CE B/D/CE A/C/BE C/E/BD"),
    14: ("A/BC", "A/D B/E/D A/B/CE A/C/BD A/C/DE"),
    15: ("A/BC", "A/D B/E/D A/C/E A/B/CD A/C/BD B/D/CE"),
    16: ("A/BC", "A/B/CD A/C/BD BC/D/E B/C/DE A/E"),
    17: ("AB/CD", "AB/D A/D/BC B/D/AC A/C/BE B/C/AE A/B/DE C/E/D"),
    18: ("A/B A/C", "B/C A/B/D A/C/D B/D/E C/D/E A/E"),
    19: ("A/B A/C", "B/D 2A/C/D A/B/E D/E B/E/CD C/D/BE"),
    20: ("A/B A/C", "B/C B/D A/C/D A/B/E A/E/B C/D/E B/E/CD"),
    21: ("A/B A/C", "B/D A/C/D A/D/E C/E A/B/CE B/C/DE B/E/CD"),
    22: ("2A/B A/C", "A/B/C A/B/D C/D A/C/E A/D/E 2B/E B/C/DE C/E/BD"),
    23: ("A/B A/BC", "A/B/D 2A/C/E B/E D/E A/B/CD 2B/D/CE C/E/BD"),
    24: ("A/CD B/CD", "B/D B/C/E C/E/D A/E A/C/BD AB/D/C A/D/BE A/B/DE"),
    36: ("A/B", "A/B/C A/B/D C/D"),
    37: ("A/B", "A/B/C A/B/DE C/DE"),
    38: ("A/BC", "A/BC/D A/BC/E D/E"),
    39: ("AB/AC", "AB/AC/AD AB/AC/AE AD/AE"),
}


def mutual_info(h, left, right, given=0):
    return h[left | given] + h[right | given] - h[left | right | given] - h[given]


def evaluate(expression, h, mapping):
    total = 0
    for term in expression.split():
        coefficient = 1
        if term[0].isdigit():
            coefficient = int(term[0])
            term = term[1:]
        masks = [sum(mapping[letter] for letter in group) for group in term.split("/")]
        total += coefficient * mutual_info(h, *masks)
    return total


def check_minor(h):
    full = 31
    for a in (1, 2, 4, 8, 16):
        assert h[full] >= h[full ^ a]
    for a, b in combinations((1, 2, 4, 8, 16), 2):
        for conditioned in range(32):
            if not conditioned & (a | b):
                assert mutual_info(h, a, b, conditioned) >= 0
    minimum = {}
    for number, (left, right) in INEQUALITIES.items():
        slacks = []
        for order in permutations((1, 2, 4, 8, 16)):
            mapping = dict(zip("ABCDE", order))
            slacks.append(evaluate(right, h, mapping) - evaluate(left, h, mapping))
        minimum[number] = min(slacks)
        assert minimum[number] >= 0, (number, minimum[number])
    return minimum


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("symmetric_phase_transition_certs.json").read_text())
    certificate = data["refutation_2ci"]["D6"]
    ranks = {0: 0}
    for orbit, value in zip(certificate["orbs"], certificate["ray_d6"]):
        ranks.update(dict.fromkeys(orbit, value))
    assert set(ranks) == set(range(64))
    for mask in range(64):
        rotation = (mask << 1 & 63) | (mask >> 5)
        reflection = sum(1 << (-i % 6) for i in range(6) if mask >> i & 1)
        assert ranks[mask] == ranks[rotation] == ranks[reflection]
    # The dihedral group is transitive on vertices, and pair orbits are the three distances.
    reductions = [
        ("deletion", [ranks[subset] for subset in range(32)]),
        ("contraction", [ranks[subset | 32] - ranks[32] for subset in range(32)]),
    ]
    for distance in range(1, 4):
        blocks = [1 | (1 << distance)] + [1 << i for i in range(1, 6) if i != distance]
        merged = [
            ranks[sum(block for i, block in enumerate(blocks) if subset >> i & 1)]
            for subset in range(32)
        ]
        reductions.append((f"merge at distance {distance}", merged))

    for operation, minor in reductions:
        minimum = check_minor(minor)
        print(f"{operation}: 85 elemental Shannon and 3,360 DFZ/Ingleton tests passed")
        print(f"minimum slacks by family (DFZ, Ingleton): "
              f"{min(minimum[i] for i in range(1, 25))}, "
              f"{min(minimum[i] for i in range(36, 40))}")
