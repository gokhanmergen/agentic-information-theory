"""Independent, integer-only validation of the 9-node residual certificate.

Relabel only the active targets in every possible order, then sort sender
signatures. This does not import any of the LP, exporter or canonicalizer.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations
import json
import lzma
from pathlib import Path
import sys


@cache
def key(mask):
    # Each of the nine 8-bit sender blocks omits its diagonal.
    known = {i for i in range(9) if mask & (1 << i)}
    out = []
    for sender in range(9):
        block = (mask >> (9 + sender*8)) & 255
        word = (block % (1 << sender)) | ((block >> sender) << (sender+1))
        out.append({i for i in range(9) if word & (1 << i)})
    while len(known)<4:
        missing = set(range(9))-known
        new = {i for i in missing if all(i in out[j] for j in missing-{i})}
        if not new:
            break
        known.update(new)
    if len(known)>=4:
        return 'file'
    active = set().union(*(out[i] for i in missing))
    if not active:
        return len(known)
    # Encode the directed graph with one bit per target and a stored flag.
    # The target vertices are ordered first, including their outgoing arcs.
    def encode(order):
        def signature(i):
            if i in known:
                return -1
            return sum(1<<j for j,t in enumerate(order) if t in out[i])
        return (tuple(signature(i) for i in order),
                tuple(sorted(signature(i) for i in set(range(9))-active)))
    return min(encode(p) for p in permutations(active))


def bound(doc):
    d = doc['den']
    assert type(d) is int and d>0
    acc = Counter({key(1):227*d, key(512):586*d})
    for row in doc['rows']:
        assert len(row) in (3,4) and all(type(a) is int for a in row)
        w,x,*ij = row
        assert w>0 and 0<=x<2**81 and len(ij)==len(set(ij))
        acc[key(x)] += w
        for i in ij:
            assert 0<=i<81 and not (x>>i & 1)
            acc[key(x+2**i)] -= w
        if len(ij)==2:
            acc[key(x+sum(2**i for i in ij))] += w
    fixed = acc.pop('file',0)
    acc.pop(0,None)
    return Fraction(fixed-sum(abs(v) for v in acc.values() if v<0),d)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    path = Path(sys.argv[1])
    with (lzma.open if path.suffix == '.xz' else open)(path, 'rt') as f:
        doc = json.load(f)
    value = bound(doc)
    assert value == Fraction(doc['rhs'])
    print(value, 'deficit',86-value,'bandwidth gap',float((86-value)/586))
