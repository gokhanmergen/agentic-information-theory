"""Solve the 9,4,8 middle objective, retaining both primal and dual vectors."""
import sys
import numpy as np
import highspy as hs
from scipy.sparse import csr_matrix, vstack

if len(sys.argv) != 2:
    raise SystemExit('Usage: python3 solve9.py PREFIX')
prefix = sys.argv[1]
n,k,m,ns,empty,full,node,edge,nm = map(int, open(prefix+'_meta.txt').read().split())
assert (n,k)==(9,4)
def block(kind, count, coeff):
    ids = np.fromfile(prefix+'_'+kind+'.bin', dtype=np.int32)
    width = len(coeff)
    assert len(ids) == count*width
    return csr_matrix((np.tile(np.asarray(coeff, dtype=float), count), ids,
                       np.arange(count+1, dtype=np.int32)*width), shape=(count,m))

A = vstack((block('ineqs',ns,[1,-1,-1,1]),block('monos',nm,[1,-1])), format='csr')
A.sum_duplicates()
A.eliminate_zeros()
c = np.zeros(m)
c[node],c[edge] = 227,586
lb,ub = np.zeros(m),np.ones(m)
lb[full],ub[empty] = 1,0
h = hs.Highs()
h.setOptionValue('solver','ipm')
h.setOptionValue('threads',1)
h.setOptionValue('run_crossover','off')
h.setOptionValue('ipm_optimality_tolerance',1e-10)
h.addCols(m,c,lb,ub,0,np.zeros(m+1,dtype=np.int32),[],[])
rows = A.shape[0]
status = h.addRows(rows,np.full(rows,-hs.kHighsInf),np.zeros(rows),
                 A.nnz,A.indptr,A.indices,A.data)
assert status == hs.HighsStatus.kOk
del A
h.run()
assert h.getModelStatus() == hs.HighsModelStatus.kOptimal
sol = h.getSolution()
print(h.getModelStatus(),h.getObjectiveValue())
np.savez(prefix+'_result.npz',x=sol.col_value,w=sol.col_dual,y=sol.row_dual)
