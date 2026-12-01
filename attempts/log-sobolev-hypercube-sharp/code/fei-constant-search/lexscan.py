# Hod-style biased fixed-point towers with ARBITRARY (incl. irrational) fixed point p of the gate g,
# leaves = lexicographic functions l<p> (approximated by l_16<round(p 2^16)>). Exhaustive over g on m<=4.
import numpy as np, sys
from biased import biased_stats
from fei import stats
from functools import lru_cache
NL=16
@lru_cache(maxsize=None)
def leaf(s):
    f=np.where(np.arange(1<<NL)<s,-1,1); H,I,_=stats(f); return H,I
def tower_value(g,m,p):
    mu=1-2*p; Hg,a,mean=biased_stats(g,m,mu)
    s2=1-mu*mu; h0=-(mu*mu)*np.log2(mu*mu) if abs(mu)>1e-15 else 0.0
    r=a/s2
    if r<=1+1e-9: return None
    D=(Hg+a*(np.log2(s2)-h0/s2))/(r-1)
    H0,I0=leaf(int(round(p*(1<<NL))))
    return (H0+D)/I0, D, r, H0, I0
m=int(sys.argv[1]); N=1<<m
W=np.array([bin(x).count('1') for x in range(N)])
grid=np.linspace(1e-4,1-1e-4,4001)
B=np.array([grid**w*(1-grid)**(m-w) for w in W])  # N x G
best=[]
seen=set()
for code in range(1,(1<<N)-1):
    tv=np.array([(code>>x)&1 for x in range(N)])
    P=tv@B - grid
    idx=np.nonzero(np.sign(P[:-1])*np.sign(P[1:])<0)[0]
    for i in idx:
        lo,hi=grid[i],grid[i+1]
        for _ in range(60):
            mid=(lo+hi)/2; v=sum(mid**W[x]*(1-mid)**(m-W[x]) for x in range(N) if tv[x])-mid
            vlo=sum(lo**W[x]*(1-lo)**(m-W[x]) for x in range(N) if tv[x])-lo
            if np.sign(v)==np.sign(vlo): lo=mid
            else: hi=mid
        p=(lo+hi)/2
        g=np.where(tv==1,-1,1)
        t=tower_value(g,m,p)
        if t: best.append((t[0],code,p,t[1],t[2],t[3],t[4]))
best.sort(reverse=True)
for b in best[:8]: print('m=%d value=%.9f code=%d p=%.9f D=%.6f r=%.6f leafH=%.6f leafI=%.6f'%((m,)+b))
