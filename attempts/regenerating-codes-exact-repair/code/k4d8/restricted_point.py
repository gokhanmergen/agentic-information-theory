"""An exact feasible point below 86 for one restricted LP, not a polymatroid.

The rows are those emitted by build_hybrid9.cpp at caps 8,10,10,0,0 and
u+E <= 12 on a little-endian host. Checking uses only the standard library.
"""
import argparse
from fractions import Fraction
from pathlib import Path
import struct


def load(prefix):
    def read(suffix):
        return Path(prefix + '_' + suffix).read_bytes()
    assert list(map(int, read('meta.txt').split())) == [
        9, 4, 27060, 1686824, 0, 27059, 5424, 1, 307489]
    sub = read('ineqs.bin')
    mono = read('monos.bin')
    assert len(sub) == 1686824 * 16 and len(mono) == 307489 * 8
    return sub, mono


def round_down(prefix, solution, sub, mono):
    import numpy as np
    masks = np.fromfile(prefix + '_orbits.bin', dtype='V16')
    size = np.array([int.from_bytes(m, 'little').bit_count() for m in masks])
    x = np.rint(np.load(solution)['x'] * 10**14).astype(np.int64)
    for raw, width in [(sub, 4), (mono, 2)]:
        a = np.frombuffer(raw, dtype='<i4').reshape(-1, width)
        assert np.all(size[a[:, :1]] < size[a[:, 1:]])
    # On every row, the base is strictly smaller than all its extensions.
    # Descending size order means no later change can spoil an earlier row.
    rows = [[] for _ in size]
    for i, j, k, l in struct.iter_unpack('<4i', sub):
        rows[i].append((j, k, l))
    for i, j in struct.iter_unpack('<2i', mono):
        rows[i].append((j, j, j))
    h = list(map(int, x))
    for i in np.argsort(-size):
        for j, k, l in rows[i]:
            h[i] = min(h[i], h[j] + h[k] - h[l])
    return [v - h[0] for v in h]


def check_missing_set(prefix, h):
    # Every extension to a full symmetric rank would have to satisfy
    # h(Z-c) <= h(Z) <= h(Z-a) + h(Z-b) - h(Z-a-b).
    from check_middle import key
    raw = Path(prefix + '_orbits.bin').read_bytes()
    assert len(raw) == 16 * len(h)
    ids = {key(int.from_bytes(raw[i:i+16], 'little')): i // 16
           for i in range(0, len(raw), 16)}
    assert len(ids) == len(h)
    z = (1 << 33) - (1 << 9) + 7
    z |= sum(1 << v for v in (39, 40, 48, 55, 62, 63, 70, 72, 78, 80))
    assert key(z) not in ids
    a, b, c = 1 << 39, 1 << 80, 1 << 70
    i, j, k, l = [ids[key(z ^ t)] for t in (a, b, a | b, c)]
    assert (i, j, k, l) == (24093, 24123, 23868, 24035)
    violation = h[l] + h[k] - h[i] - h[j]
    assert violation > 0
    print('omitted inequality violation', Fraction(violation, h[-1]))


def check(h, sub, mono):
    assert len(h) == 27060 and h[0] == 0 and h[-1] > 0
    assert all(0 <= v <= h[-1] for v in h)
    for i, j, k, l in struct.iter_unpack('<4I', sub):
        assert h[i] + h[l] <= h[j] + h[k]
    for i, j in struct.iter_unpack('<2I', mono):
        assert h[i] <= h[j]
    value = Fraction(227*h[5424] + 586*h[1], h[-1])
    assert value < 86
    print('restricted LP upper bound', value, float(value))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('prefix')
    parser.add_argument('point', type=Path)
    parser.add_argument('--export', metavar='SOLUTION')
    args = parser.parse_args()
    sub, mono = load(args.prefix)
    if args.export:
        vector = round_down(args.prefix, args.export, sub, mono)
        check(vector, sub, mono)
        args.point.write_text('\n'.join(map(str, vector))+'\n')
    else:
        vector = list(map(int, args.point.read_text().split()))
        check(vector, sub, mono)
    check_missing_set(args.prefix, vector)
