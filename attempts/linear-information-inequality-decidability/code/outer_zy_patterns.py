# Usage: python3 outer_zy_patterns.py n kmax.  For each set N of <=kmax subsets, search for a valid
# inequality in cone(ZY instances on disjoint variable groups + elemental) with negatives only on N
# that is negative on one of 90 ZY-violating vertices of Gamma_n.  Run (5,3): none for k<=2 (k=3 not completed).

import itertools, numpy as np, sys
from scipy.optimize import linprog
n=int(sys.argv[1]); kmax=int(sys.argv[2])
subs=list(range(1,1<<n)); idx={m:i for i,m in enumerate(subs)}; D=len(subs); full=(1<<n)-1
def vec(terms):
    v=np.zeros(D)
    for c,m in terms:
        if m: v[idx[m]]+=c
    return v
def I(a,b,c=0): return vec([(1,a|c),(1,b|c),(-1,a|b|c),(-1,c)])
elem=[vec([(1,full),(-1,full&~(1<<i))]) for i in range(n)]
for i,j in itertools.combinations(range(n),2):
    rest=[k for k in range(n) if k not in (i,j)]
    for r in range(len(rest)+1):
        for K in itertools.combinations(rest,r):
            elem.append(I(1<<i,1<<j,sum(1<<k for k in K)))
elem=np.array(elem)
# ZY instances with A,B,C,D disjoint nonempty subsets (pairwise disjoint)
zys=set()
def assignments():
    for lab in itertools.product(range(5),repeat=n):  # label 4 = unused
        sets=[0]*4
        for v,l in enumerate(lab):
            if l<4: sets[l]|=1<<v
        if all(sets): yield sets
for A,B,C,Dd in assignments():
    zy=I(A,B)+I(A,C|Dd)+3*I(C,Dd,A)+I(C,Dd,B)-2*I(C,Dd)
    zys.add(tuple(zy))
zys=np.array(sorted(zys)); print("elem",len(elem),"zy",len(zys),flush=True)
out=np.vstack([elem,zys])
# test points: vertices of normalized Gamma_n minimizing ZY instances (+ small random perturbation)
rng=np.random.default_rng(1)
A_eq=np.zeros((1,D)); A_eq[0,idx[full]]=1
tests=[]
for z in zys[rng.permutation(len(zys))[:40]]:
    for t in range(3):
        r=linprog(z+1e-3*rng.normal(size=D),A_ub=-elem,b_ub=np.zeros(len(elem)),A_eq=A_eq,b_eq=[1],bounds=[(0,None)]*D,method='highs')
        if (zys@r.x).min()<-1e-7: tests.append(r.x)
tests=np.unique(np.round(np.array(tests),9),axis=0); print("tests",len(tests),flush=True)
def in_PN(h,N,cone):
    Aub=list(-cone); bub=[0]*len(cone)
    for s in range(D):
        e=np.zeros(D)
        if s in N: e[s]=-1; Aub.append(e); bub.append(-h[s])
        else: e[s]=1; Aub.append(e); bub.append(h[s])
    r=linprog(np.zeros(D),A_ub=np.array(Aub),b_ub=np.array(bub),bounds=[(0,None)]*D,method='highs')
    return r.status==0
for k in range(1,kmax+1):
    hits=[]
    for N in itertools.combinations(range(D),k):
        for h in tests:
            if not in_PN(h,N,out):
                hits.append(N); break
    print("k",k,"patterns with non-Shannon (outer ZY) witness:",len(hits),flush=True)
    for N in hits[:5]: print("   ",[format(subs[s],'0%db'%n)[::-1] for s in N])
    if hits: break
