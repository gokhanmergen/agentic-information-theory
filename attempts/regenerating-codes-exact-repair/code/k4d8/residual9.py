"""Export/check rounded duals on the original labeled 9-node repair variables.

Only export requires numpy. Verification is integer arithmetic, with exact
residual correction using 0 <= h(S) <= 1. No input from the LP is needed.
"""
import argparse
from collections import defaultdict
from fractions import Fraction
import json
import lzma
import struct
from pathlib import Path
from verify9 import make_ops


def verify(doc):
    close, canon, edge, full = make_ops(9, 4)
    den = doc['den']
    assert type(den) is int and den > 0
    balance = defaultdict(int)
    balance[canon(1)] += 227 * den
    balance[canon(1 << edge[0, 1])] += 586 * den
    for row in doc['rows']:
        assert len(row) in (3, 4) and all(type(x) is int for x in row)
        weight, base, a, *other = row
        assert weight > 0 and 0 <= base <= full
        assert 0 <= a < 81 and not (base >> a & 1)
        balance[canon(base)] += weight
        balance[canon(base | 1 << a)] -= weight
        if other:
            b, = other
            assert 0 <= b < 81 and b != a and not (base >> b & 1)
            balance[canon(base | 1 << b)] -= weight
            balance[canon(base | 1 << a | 1 << b)] += weight
    balance.pop(0, None)
    coefficient = balance.pop(full, 0)
    correction = sum(min(0, x) for x in balance.values())
    result = Fraction(coefficient + correction, den)
    print(len(doc['rows']), 'rows, residual penalty', -correction, '/', den,
          'lower bound', result, float(result))
    return result


def export(prefix, solution, threshold):
    import numpy as np
    n,k,nv,ns,empty,full,node,edge,nm = map(int, Path(prefix+'_meta.txt').read_text().split())
    assert (n,k) == (9,4)
    y = np.load(solution)['y']
    assert len(y) == ns + nm
    witness = Path(prefix+'_witness.bin').read_bytes()
    orbit = [int.from_bytes(b, 'little') for b in np.fromfile(prefix+'_orbits.bin', dtype='V16')]
    monos = np.fromfile(prefix+'_monos.bin', dtype=np.int32).reshape(-1,2)
    _,canon,_,_ = make_ops(n,k)
    rows = []
    den = 10**14
    for i in np.flatnonzero(y < -threshold):
        w = round(-float(y[i]) * den)
        if not w:
            continue
        if i < ns:
            lo,hi,a,b = struct.unpack_from('<QQii', witness, int(i)*24)
            rows.append([w, lo | (hi<<64), a, b])
        else:
            left,right = monos[i-ns]
            x,tgt = orbit[left],canon(orbit[right])
            a = next(a for a in range(81) if not (x>>a & 1) and canon(x | 1<<a)==tgt)
            rows.append([w,x,a])
    return {'den':den, 'rows':rows}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path)
    parser.add_argument('--export',nargs=2,metavar=('PREFIX','SOLUTION'))
    parser.add_argument('--threshold',type=float,default=1e-12)
    args = parser.parse_args()
    if args.export:
        cert = export(*args.export,args.threshold)
        cert['rhs'] = str(verify(cert))
        data = (json.dumps(cert, separators=(',',':'))+'\n').encode()
        if args.certificate.suffix == '.xz':
            data = lzma.compress(data, preset=4)
        args.certificate.write_bytes(data)
    else:
        data = args.certificate.read_bytes()
        if args.certificate.suffix == '.xz':
            data = lzma.decompress(data)
        cert = json.loads(data)
        assert verify(cert) == Fraction(cert['rhs'])
