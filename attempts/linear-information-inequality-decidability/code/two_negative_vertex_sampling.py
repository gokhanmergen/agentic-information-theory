import itertools, sys, numpy as np
from scipy.optimize import linprog
# usage: vsample.py n p trials seed
# Sample vertices y of the covering polyhedron P={y>=0: sum_{S meets U} y_S >= [U meets B]+[U meets C]}
# by minimising random positive objectives, then test whether y - e_B - e_C is Shannon-type (LP over Gamma_n).
n=int(sys.argv[1]); p=int(sys.argv[2]); trials=int(sys.argv[3]); seed=int(sys.argv[4])
subs=list(range(1,1<<n)); D=len(subs); idx={m:i for i,m in enumerate(subs)}; full=(1<<n)-1
Bm=(1<<p)-1; Cm=full&~Bm; iB,iC=idx[Bm],idx[Cm]
def vec(terms):
    v=np.zeros(D)
    for c,m in terms:
        if m: v[idx[m]]+=c
    return v
def I(a,b,c=0): return vec([(1,a|c),(1,b|c),(-1,a|b|c),(-1,c)])
elem=[vec([(1,full),(-1,full&~(1<<i))]) for i in range(n)]
for i,j in itertools.combinations(range(n),2):
    rest=[x for x in range(n) if x not in (i,j)]
    for r in range(len(rest)+1):
        for K in itertools.combinations(rest,r):
            elem.append(I(1<<i,1<<j,sum(1<<x for x in K)))
elem=np.array(elem)
M=np.array([[1.0 if (S&U) else 0.0 for S in subs] for U in subs])  # row U, col S
w=np.array([(1.0 if U&Bm else 0)+(1.0 if U&Cm else 0) for U in subs])
rng=np.random.default_rng(seed)
Aeq=np.zeros((1,D)); Aeq[0,idx[full]]=1
worst=0; seen=set()
for t in range(trials):
    mode=t%3
    if mode==0: r=rng.exponential(size=D)
    elif mode==1: r=rng.exponential(size=D)*(rng.random(D)<0.3)+1e-3
    else: r=rng.random(D)**4+1e-4
    ry=linprog(r,A_ub=-M,b_ub=-w,bounds=[(0,None)]*D,method='highs')
    y=np.round(ry.x,9); key=tuple(np.round(y,6))
    if key in seen: continue
    seen.add(key)
    c=y.copy(); c[iB]-=1; c[iC]-=1
    rh=linprog(c,A_ub=-elem,b_ub=np.zeros(len(elem)),A_eq=Aeq,b_eq=[1],bounds=[(0,None)]*D,method='highs')
    if rh.fun< worst-1e-9:
        worst=rh.fun
        print("VIOLATION",rh.fun,"y support",[(format(subs[s],'0%db'%n)[::-1],round(y[s],4)) for s in range(D) if y[s]>1e-9])
print("n",n,"p",p,"distinct vertices",len(seen),"worst",worst)
