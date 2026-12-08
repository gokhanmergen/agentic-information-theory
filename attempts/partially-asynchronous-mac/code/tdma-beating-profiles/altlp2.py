import numpy as np, sys
from scipy.optimize import linprog
n=int(sys.argv[1]); d=int(sys.argv[2]); seed=int(sys.argv[3]); T=int(sys.argv[4])
rng=np.random.default_rng(seed)
shifts=range(-d,d+1)
def best_a(b):
    B=b.mean(); nv=n+2
    c=np.zeros(nv); c[-1]=-1
    A_ub=[];b_ub=[]
    r=np.zeros(nv); r[:n]=-1/n; r[n]=1; r[-1]=1; A_ub.append(r); b_ub.append(0)
    r=np.zeros(nv); r[n]=1; r[-1]=1; A_ub.append(r); b_ub.append(B)
    for dl in shifts:
        r=np.zeros(nv); r[:n]=np.roll(b,-dl)/n; r[n]=-1; A_ub.append(r); b_ub.append(0)
    res=linprog(c,A_ub=np.array(A_ub),b_ub=b_ub,bounds=[(0,1)]*n+[(None,None)]*2,method='highs')
    return np.clip(res.x[:n],0,1)
def V(a,b): return min(a.mean(),b.mean())-max((a*np.roll(b,-dl)).mean() for dl in shifts)
best=-1
for trial in range(T):
    b=np.zeros(n); b[n//2:]=1
    noise=rng.random()*0.6
    m=rng.random(n)<noise
    b[m]=rng.random(m.sum())
    v=-1
    for it in range(80):
        a=best_a(b); b=best_a(a); vv=V(a,b)
        if vv<=v+1e-11: break
        v=vv
    if v>best: best=v; ba,bb=a.copy(),b.copy()
print(n,d,"best V",best,"TDMA",0.5-d/n,"gain",best-(0.5-d/n),"gain/alpha^2",(best-(0.5-d/n))/(d/n)**2)
np.save(f"prof_{n}_{d}.npy",np.vstack([ba,bb]))
