# Random-greedy integer weights w for the fibre relaxation (lower bound on its optimum).
# Usage: python fiber_weight_greedy.py maxcliques10.txt seed   (seed 1 used in the attempt)
import sys, numpy as np
from scipy.sparse import csr_matrix
def dec(c): return (c%5,(c//5)%5,c//25)
def code(v): return v[0]+5*v[1]+25*v[2]
cl0=[tuple(map(int,l.split())) for l in open(sys.argv[1])]
allc=set()
for c in cl0:
    for t in range(125):
        tt=dec(t); allc.add(tuple(sorted(code(tuple((dec(v)[i]+tt[i])%5 for i in range(3))) for v in c)))
allc=np.array(sorted(allc))
N=csr_matrix((np.ones(allc.size),(np.repeat(np.arange(len(allc)),10),allc.ravel())),shape=(len(allc),125)).tocsc()
rng=np.random.default_rng(int(sys.argv[2]))
best=0
for trial in range(200):
    w=np.zeros(125,int); load=np.zeros(len(allc),int)
    while True:
        # slack per vertex = min over cliques containing x of 8-load
        cand=[x for x in range(125) if (load[N[:,x].indices]<8).all()]
        if not cand: break
        x=rng.choice(cand); w[x]+=1; load[N[:,x].indices]+=1
    if w.sum()>best: best=w.sum(); print(trial,best,np.bincount(w).tolist(),flush=True)
