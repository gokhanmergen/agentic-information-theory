"""Select a smaller subset of the original inequalities and save dual weights."""
import sys
import numpy as np
from scipy.sparse import csr_matrix, vstack
from scipy.optimize import linprog

prefix, cap, out = sys.argv[1:]
n,k,m,ns,empty,full,node,edge,nm = map(int, open(prefix+'_meta.txt').read().split())
assert (n,k)==(9,4)
orbits = [int.from_bytes(b, 'little') for b in np.fromfile(prefix+'_orbits.bin', dtype='V16')]
def keep(x):
    stored = (x & 511).bit_count()
    # Ignore the forced outgoing edges from stored nodes.
    e = x.bit_count()-9*stored
    targets = {j for i in range(9) if not (x>>i & 1)
               for j in range(9) if j!=i and x>>(9+8*i+j-(j>i)) & 1}
    return len(targets)<=2 or e<=int(cap)
valid = np.array(list(map(keep,orbits)))
def block(kind, count, coeff):
    ids = np.fromfile(prefix+'_'+kind+'.bin', dtype=np.int32).reshape(count,-1)
    rows = np.flatnonzero(valid[ids].all(axis=1))
    width = len(coeff)
    return rows,csr_matrix((np.tile(np.asarray(coeff, dtype=float), len(rows)), ids[rows].ravel(),
                       np.arange(len(rows)+1, dtype=np.int32)*width), shape=(len(rows),m))

i,A = block('ineqs',ns,[1,-1,-1,1])
j,B = block('monos',nm,[1,-1])
mat = vstack([A,B],format='csc')
print(valid.sum(),mat.shape,flush=True)
c=np.zeros(m)
c[node],c[edge]=227,586
bounds=[(0,1)]*m
bounds[empty],bounds[full]=(0,0),(1,1)
res=linprog(c,A_ub=mat,b_ub=np.zeros(mat.shape[0]),bounds=bounds,method='highs-ipm')
assert res.success,res.message
print(res.fun, flush=True)
y=np.zeros(ns+nm)
y[np.r_[i,j+ns]]=res.ineqlin.marginals
np.savez(out,y=y,x=res.x)
