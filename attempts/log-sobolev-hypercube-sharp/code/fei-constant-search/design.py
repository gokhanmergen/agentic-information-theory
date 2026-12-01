import numpy as np, itertools, sys, time
from greedyhost2 import greedy_host_fast as _ghf
def greedy_host(f,m,verbose=False):
    cur,s,h=_ghf(f.astype(float),m,verbose=verbose); return cur,s
from blocks import Model
def core_from_design(m,A,B,TRUE=-1):
    k=(m-1)//2; N=1<<m; f=np.ones(N)
    Am=[sum(1<<i for i in a) for a in A]; Bm=[sum(1<<i for i in b) for b in B]; full=N-1
    for x in range(N):
        w=bin(x).count('1'); t=False
        if w<=k-2: t=False
        elif w==k-1: t= x in Am
        elif w==k: t= any((x&a)==a for a in Am)
        elif w==k+1: t= not any(((full^x)&b)==b for b in Bm)
        elif w==k+2: t= not ((full^x) in Bm)
        else: t=True
        f[x]=TRUE if t else -TRUE
    return f
def evaluate(m,A,B,verbose=False):
    f=core_from_design(m,A,B)
    if f.sum()!=0: return None
    mo=Model(m,[1]); mo.cval=f; H,I,_=mo.evaluate()
    cur,s=greedy_host(f,m,verbose=verbose)
    return H/(I-1),cur,sum(1 for x in s.gid if x>=0)//2
if __name__=='__main__':
    # AG(2,3): point i -> (i//3, i%3)
    pts=[(i//3,i%3) for i in range(9)]
    classes={}
    for d in [(0,1),(1,0),(1,1),(1,2)]:
        lines=set()
        for p in pts:
            l=frozenset(((p[0]+t*d[0])%3)*3+(p[1]+t*d[1])%3 for t in range(3)); lines.add(l)
        classes[d]=[tuple(sorted(l)) for l in lines]
    ds=list(classes)
    for ia in range(1,4):
      for Acl in itertools.combinations(ds,ia):
        for Bcl in itertools.combinations(ds,ia):
            A=[l for d in Acl for l in classes[d]]; B=[l for d in Bcl for l in classes[d]]
            r=evaluate(9,A,B)
            if r: print(Acl,Bcl,r,flush=True)
