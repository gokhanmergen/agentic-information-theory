"""Reconstruct the two witnesses of strict improvement from solve9's solution.

This is a discovery tool. The final verification uses check_middle.py and
restricted_point.py and does not require NumPy, SciPy, or numerical solvers.
"""
import argparse
import json
import lzma
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix, diags, vstack
from scipy.sparse.linalg import splu

from residual9 import export, verify

# Six old rows and a single projected row, in generator order (zero based).
OLD = [563371, 754101, 757887, 852214, 1136881, 1140165]
PROJECTED = 190443
WEIGHTS = np.array([1., 3., 3., 6., 1., 2., 3.]) / 19


def matrix(rows, signs, n):
    return csr_matrix((np.tile(signs, len(rows)), rows.ravel(),
                       np.arange(len(rows)+1)*len(signs)), (len(rows), n))


def eliminate(sub, mono, n):
    """Triangular form of the numerically active rows with fixed endpoints."""
    count = np.bincount(np.r_[sub.ravel(), mono.ravel()], minlength=n)
    order = np.argsort(-count)
    rank = np.empty_like(order)
    rank[order] = np.arange(n)
    rank[0], rank[-1] = -1, -2  # empty (drop) and full (keep as constant)
    piv = {}

    def insert(row):
        while row:
            j = max(row)
            if j not in piv:
                scale = -row.pop(j)
                piv[j] = [(i, c / scale) for i,c in row.items()]
                return
            b = row.pop(j)
            for i,c in piv[j]:
                q = row.get(i, 0) + c*b
                if abs(q) < 1e-9:
                    row.pop(i, None)
                else:
                    row[i] = q

    for rows, signs in ((mono, [1, -1]), (sub, [1, -1, -1, 1])):
        for entry in rank[rows].tolist():
            row = {}
            for i,c in zip(entry, signs):
                if i != -1:
                    row[i] = row.get(i, 0) + c
            insert({i:c for i,c in row.items() if c})
    return order, piv


def sharpen(prefix, sub, mono, raw, order, piv):
    # Refit the primal point to the active equalities, then repair integer
    # rounding in descending order of closed-set size, as in restricted_point.
    x = raw.copy()
    x[0], x[-1] = 0., 1.
    for i in sorted(piv):
        x[order[i]] = sum((x[order[j]] if j >= 0 else 1.)*c for j,c in piv[i])
    sizes = np.array([int.from_bytes(m, 'little').bit_count() for m in
                      np.fromfile(prefix+'_orbits.bin', dtype='V16')])
    rows = np.vstack([sub, mono[:,[0,1,1,1]]])
    rows = rows[np.argsort(sizes[rows[:,0]])]
    _, start = np.unique(sizes[rows[:,0]], return_index=True)
    y = np.rint(x*1e16).astype(np.int64)
    for lo,hi in reversed(list(zip(start, list(start[1:])+[len(rows)]))):
        i,j,k,l = rows[lo:hi].T
        np.minimum.at(y, i, y[j]+y[k]-y[l])
    return y-y[0]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('prefix')
    p.add_argument('boundary', type=Path)
    p.add_argument('output', help='output file prefix')
    args = p.parse_args()
    prefix = args.prefix
    sol = np.load(prefix+'_result.npz')
    sub = np.fromfile(prefix+'_ineqs.bin', np.int32).reshape(-1,4)
    mono = np.fromfile(prefix+'_monos.bin', np.int32).reshape(-1,2)
    ext = np.fromfile(args.boundary, np.int32).reshape(-1,4)
    assert tuple(ext[PROJECTED]) == (15601,15603,15604,15168)
    n = len(sol['x'])
    ids = np.flatnonzero(sol['y'] < -1e-7)
    v = -sol['y'][ids]
    a = sub[ids[ids<len(sub)]]
    b = mono[ids[ids>=len(sub)]-len(sub)]
    order, piv = eliminate(a,b,n)
    point = sharpen(prefix,sub,mono,sol['x'],order,piv)
    np.savetxt(args.output+'.txt', point, fmt='%d')
    print('old upper', (227*int(point[5424])+586*int(point[1]))/int(point[-1]),flush=True)

    signs = [1.,-1.,-1.,1.]
    T = vstack([matrix(a,signs,n),matrix(b,[1.,-1.],n)]).tocsr()
    grad = matrix(np.vstack([sub[OLD],ext[PROJECTED]]),signs,n).T @ WEIGHTS
    ix = np.sort(order[list(piv)])
    B = diags(v) @ T[:,ix]
    lu = splu((B.T @ B).tocsc(), permc_spec='MMD_AT_PLUS_A',
              diag_pivot_thresh=0, options=dict(SymmetricMode=True))

    def correct(g):
        u = np.zeros(len(ids))
        for _ in range(6):
            u += B @ lu.solve(-g[ix]-B.T@u)
        return u

    r = T.T@v
    r[1] += 586
    r[5424] += 227
    step = .00271
    y = np.zeros_like(sol['y'])
    y[ids] = -v*(1+correct(r)+step*correct(grad))
    y[OLD] -= step*WEIGHTS[:-1]
    assert y.max() <= 0
    np.savez(args.output+'.npz', y=y)
    doc = export(prefix, args.output+'.npz', 0)
    with open(str(args.boundary)+'.witness','rb') as f:
        f.seek(19*PROJECTED)
        z = int.from_bytes(f.read(16),'little')
        a,b,c = f.read(3)
    weight = round(step*WEIGHTS[-1]*doc['den'])
    doc['rows'] += [[weight,z^(1<<a)^(1<<b),a,b], [weight,z^(1<<c),c]]
    doc['rhs'] = str(verify(doc))
    with lzma.open(args.output+'.json.xz','wt',preset=4) as f:
        json.dump(doc,f,separators=(',',':'))


if __name__ == '__main__':
    main()
