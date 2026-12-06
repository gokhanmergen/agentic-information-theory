"""Exact certificates for cut-code normality with a bipartition of width <= 6."""

from fractions import Fraction
from itertools import combinations
from math import comb


# Each string is a signing's list of columns after fixing the top entry to +1.
# A digit is the mask of minus signs on the other entries. None lists each mask once.
CERTIFICATES = {
    5: (
        "069af",
        "0569af",
        "05589bf",
        "0167abcd",
        "0668abcdf",
        "035679abcd",
        "02345789bde",
        "00235678bcee",
        "00166678abcdf",
        "001356679abcdf",
        "0123456789abdef",
        None,
        "00234556789acdeef",
        "001123446779aaccde",
        "00335566789abbcddee",
        "00223345556889bcdeef",
    ),
    6: (
        "027klu",
        "07dhmrs",
        "06bdhnqs",
        "078behmrs",
        "077bbillpu",
        "09dejllmqrs",
        "02469bdfhnqs",
        "0279eejjkpqqs",
        "0279bcegilprsu",
        "069cfgjjllqqssv",
        "012469efijlnoqrs",
        "0256899effhjmnqrs",
        "02259eefjjknppqqss",
        "013579acegikmnoprtv",
        "02459bbeefhinnppqsss",
        "0136689bcdfgijllqrsuv",
        "01234689cffijllmopqrsu",
        "003569abcdefgjlmopqrstu",
        "01244499aeefhiillnpqrssv",
        "035679abcdefhijklmnpqrstu",
        "023456789bcefghijlmoqrstuv",
        "011224569abddeefhiknnopqrss",
        "0122344699ceffgijllnopqqrssu",
        "0123456789acefghijklmnprsstuv",
        "02345567899abeeggjjkmnoqrsttuv",
        "012346789abcdefghijklmnopqrstuv",
        None,
        "011222344599eeefijjkklnnoopqqrstv",
        "01122244499aceffhijjkllmnopqqrsstu",
        "01122244599bcdeeffhijkllnnoopqrrssu",
        "00245677999bceeffghjjjkllmnoqqqrsstu",
        "0122356779abbcccfgghikllmmnoppqqrtuvv",
    ),
}


def mean_abs(degree, offset=0):
    return Fraction(
        sum(comb(degree, j) * abs(degree - 2 * j + offset) for j in range(degree + 1)),
        1 << degree,
    )


def walsh(values):
    return [
        sum((-1 if (index & frequency).bit_count() % 2 else 1) * value
            for index, value in enumerate(values))
        for frequency in range(len(values))
    ]


def excludes_width_six(columns, kernel, ceiling, shift):
    """Exclude even signed integer multiplicities for the non-distinguished columns."""
    size = len(kernel)
    upper = [ceiling - abs(6 - 2 * index.bit_count() - shift) for index in range(size)]
    # Each H(x) and upper(x) is even.  Their difference divided by two is nonnegative.
    deficit_total = (sum(upper) - (columns - 1) * sum(kernel)) // 2
    assert deficit_total >= 0
    eigenvalues = walsh(kernel)
    assert all(eigenvalues)
    checked = 0
    for parity in range(2):
        # |3 - wt(x+a)| == 3 + wt(x) + wt(a) (mod 2).
        deficits = [
            (bound // 2 - (columns - 1) * (3 + index.bit_count()) - parity) % 2
            for index, bound in enumerate(upper)
        ]
        remaining = deficit_total - sum(deficits)
        if remaining < 0:
            continue
        assert remaining in (0, 2)
        for extra in (range(size) if remaining else (None,)):
            values = [
                bound - 2 * deficit - (4 if index == extra else 0)
                for index, (bound, deficit) in enumerate(zip(upper, deficits))
            ]
            checked += 1
            transform = walsh(values)
            if any(value % eigenvalue for value, eigenvalue in zip(transform, eigenvalues)):
                continue
            transformed_counts = [value // eigenvalue
                                  for value, eigenvalue in zip(transform, eigenvalues)]
            assert any(value % size for value in walsh(transformed_counts))
    return checked


def check_certificates():
    exceptional = []
    checked = 0
    for width, certificates in CERTIFICATES.items():
        size = 1 << (width - 1)
        assert len(certificates) == size
        kernel = [abs(width - 2 * index.bit_count()) for index in range(size)]
        mean = Fraction(sum(kernel), size)
        assert mean == mean_abs(width)
        for columns, encoding in enumerate(certificates, start=width):
            patterns = list(range(size)) if encoding is None else [
                int(digit, 32) for digit in encoding
            ]
            assert len(patterns) == columns
            assert all(0 <= pattern < size for pattern in patterns)
            peak = max(sum(kernel[row ^ pattern] for pattern in patterns)
                       for row in range(size))
            assert (width * columns - peak) % 2 == 0
            # The signing proves R >= (width * columns - peak) / 2.
            ceiling = peak - 2
            for shift in range(-2, -width - 1, -2):
                if ceiling < (columns - 1) * mean + mean_abs(width - 1, 1 - shift):
                    continue
                assert width == 6 and shift == -2
                exceptional.append(columns)
                checked += excludes_width_six(columns, kernel, ceiling, shift)
    assert exceptional == [10, 11, 13, 15, 17, 19, 27, 29, 33, 35]
    assert checked == 129
    print(f"48 radius certificates, {len(exceptional)} exceptional cases, "
          f"{checked} exact Walsh checks")


def check_small_graphs(vertices):
    """Check the bounds separately by direct Hamming distances."""
    possible_edges = list(combinations(range(vertices), 2))
    partitions = 0
    norm_checks = 0
    for edge_mask in range(1, 1 << len(possible_edges)):
        edges = [edge for i, edge in enumerate(possible_edges) if edge_mask >> i & 1]
        length = len(edges)
        cuts = {
            sum((((vertex_mask >> u) ^ (vertex_mask >> v)) & 1) << j
                for j, (u, v) in enumerate(edges))
            for vertex_mask in range(1 << vertices)
        }
        halves = [
            tuple([word for word in cuts if (word >> j) & 1 == bit] for bit in range(2))
            for j in range(length)
        ]
        radius = 0
        norms = [0] * length
        for received in range(1 << length):
            distances = {word: (received ^ word).bit_count() for word in cuts}
            radius = max(radius, min(distances.values()))
            for j, (zero, one) in enumerate(halves):
                norms[j] = max(norms[j], min(distances[word] for word in zero)
                               + min(distances[word] for word in one))
        for independent in range(1 << vertices):
            if any((independent >> u) & 1 and (independent >> v) & 1 for u, v in edges):
                continue
            degrees = {v: sum(v in edge for edge in edges) for v in range(vertices)
                       if independent >> v & 1}
            average = sum(mean_abs(d) for d in degrees.values())
            upper_radius = (length - average) // 2
            assert radius <= upper_radius
            partitions += 1
            for j, (u, v) in enumerate(edges):
                assert 2 * radius <= norms[j] <= 2 * upper_radius + 1
                degree = degrees.get(u, degrees.get(v))
                if degree is not None:
                    penalty = mean_abs(degree - 1, 3) - mean_abs(degree)
                    if length - 2 * radius - 2 < average + penalty:
                        assert norms[j] <= 2 * radius + 1
                if length - average == 2 * radius and degree != 1:
                    assert norms[j] == 2 * radius
                norm_checks += 1
    print(f"{partitions} graph and independent-set pairs, {norm_checks} norm checks")


if __name__ == "__main__":
    check_certificates()
    check_small_graphs(5)
