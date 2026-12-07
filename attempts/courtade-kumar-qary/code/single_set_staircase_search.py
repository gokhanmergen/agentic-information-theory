# SSCI local search over two-coordinate staircases in [q]^2 (seed 0, 30 starts). Usage: python3 single_set_staircase_search.py 30 (run from code/).
import numpy as np, sys
from single_set_downsets import G
def ent2(r,q,rho):
    # A = {(x1,x2): x2 < r[x1]}, r nonincreasing; T1_A = rho^2 1_A + rho a (r/q + c/q) + a^2 p
    a=1-rho; A=(np.arange(q)[None,:]<r[:,None]).astype(float); p=A.mean()
    rr=A.mean(1); cc=A.mean(0)
    P=rho*rho*A+rho*a*(rr[:,None]+cc[None,:])+a*a*p
    with np.errstate(divide='ignore',invalid='ignore'):
        return np.where(P>0,P*np.log(P/p),0).mean()-G(p,rho), p
def cyl(r,q): return len(set(r.tolist())-{0,q})==0 or len(set(r.tolist()))==1
def search(q,rho,rng,starts=30):
    best=-1e9
    for s in range(starts):
        r=np.sort(rng.integers(0,q+1,q))[::-1].copy()
        if cyl(r,q): continue
        val,_=ent2(r,q,rho)
        improved=True
        while improved:
            improved=False
            for i in range(q):
                for d in (1,-1):
                    r2=r.copy(); r2[i]+=d
                    if r2[i]<0 or r2[i]>q: continue
                    if (i>0 and r2[i]>r2[i-1]) or (i<q-1 and r2[i]<r2[i+1]): continue
                    if cyl(r2,q) or r2.sum()==0 or r2.sum()==q*q: continue
                    v,_=ent2(r2,q,rho)
                    if v>val+1e-15: r,val,improved=r2,v,True
        best=max(best,val)
    return best
rng=np.random.default_rng(0)
q=int(sys.argv[1])
for rho in [0.05,0.3,0.6,0.85,0.95,0.99]:
    print(q,rho,"best noncylinder staircase gap",search(q,rho,rng),flush=True)
