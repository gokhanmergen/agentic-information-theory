import itertools, sys, numpy as np
from scipy.optimize import linprog
# usage: linsample.py p trials seed nlin
# n=6, B=first p elements, C=rest. Witness family L = normal polymatroids + rank vectors of random linear
# configurations over GF(2)^3, GF(2)^4, GF(3)^3.  Sample vertices y of {y>=0 : y.l >= l(B)+l(C), l in L}
# and test whether y - e_B - e_C is Shannon-type.
n=6; p=int(sys.argv[1]); trials=int(sys.argv[2]); seed=int(sys.argv[3]); nlin=int(sys.argv[4])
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
def rank_mod(rows,q):
    A=[[int(x) for x in r] for r in rows]; rk=0; ncol=len(A[0]) if A else 0
    for col in range(ncol):
        piv=next((i for i in range(rk,len(A)) if A[i][col]%q),None)
        if piv is None: continue
        A[rk],A[piv]=A[piv],A[rk]; inv=pow(A[rk][col],q-2,q)
        A[rk]=[(x*inv)%q for x in A[rk]]
        for i in range(len(A)):
            if i!=rk and A[i][col]%q:
                f=A[i][col]; A[i]=[(x-f*y)%q for x,y in zip(A[i],A[rk])]
        rk+=1
    return rk
rng=np.random.default_rng(seed)
L=set()
for U in subs: L.add(tuple(1 if (S&U) else 0 for S in subs))
for t in range(nlin):
    q,d=[(2,3),(2,4),(3,3)][t%3]
    V=rng.integers(0,q,size=(n,d))
    L.add(tuple(rank_mod([V[i] for i in range(n) if S>>i&1],q) for S in subs))
L=np.array(sorted(L),dtype=float)
w=L[:,iB]+L[:,iC]
print("witnesses",len(L))
Aeq=np.zeros((1,D)); Aeq[0,idx[full]]=1
worst=0; seen=set()
for t in range(trials):
    mode=t%3
    if mode==0: r=rng.exponential(size=D)
    elif mode==1: r=rng.exponential(size=D)*(rng.random(D)<0.3)+1e-3
    else: r=rng.random(D)**4+1e-4
    ry=linprog(r,A_ub=-L,b_ub=-w,bounds=[(0,None)]*D,method='highs')
    y=np.round(ry.x,9); key=tuple(np.round(y,6))
    if key in seen: continue
    seen.add(key)
    c=y.copy(); c[iB]-=1; c[iC]-=1
    rh=linprog(c,A_ub=-elem,b_ub=np.zeros(len(elem)),A_eq=Aeq,b_eq=[1],bounds=[(0,None)]*D,method='highs')
    if rh.fun< worst-1e-9:
        worst=rh.fun
        print("VIOLATION",rh.fun,"y",[(format(subs[s],'0%db'%n)[::-1],round(y[s],4)) for s in range(D) if y[s]>1e-9])
        hh=rh.x/max(rh.x); print("  minimiser singletons",np.round([hh[idx[1<<i]] for i in range(n)],3))
print("p",p,"distinct vertices",len(seen),"worst",worst)
