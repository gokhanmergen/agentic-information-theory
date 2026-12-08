import numpy as np, sys
from scipy.optimize import linprog
rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 0)
n=int(sys.argv[1]); d=int(sys.argv[2])
shifts=range(-d,d+1)
def best_a(b):
    # maximize t s.t. t <= A, t <= B (const), t <= A - ... wait: V=min(A,B)-max_delta <a,b_delta>
    # variables a (n), s (= max overlap), t
    # maximize t ; t <= sum a/n - s ; t <= B - s ; s >= <a,b_delta>/n
    B=b.mean()
    nv=n+2
    c=np.zeros(nv); c[-1]=-1
    A_ub=[];b_ub=[]
    r=np.zeros(nv); r[:n]=-1/n; r[n]=1; r[-1]=1; A_ub.append(r); b_ub.append(0)
    r=np.zeros(nv); r[n]=1; r[-1]=1; A_ub.append(r); b_ub.append(B)
    for dl in shifts:
        r=np.zeros(nv); r[:n]=np.roll(b,-dl)/n; r[n]=-1; A_ub.append(r); b_ub.append(0)
    res=linprog(c,A_ub=np.array(A_ub),b_ub=b_ub,bounds=[(0,1)]*n+[(None,None)]*2,method='highs')
    return res.x[:n], -res.fun
def V(a,b):
    return min(a.mean(),b.mean())-max((a*np.roll(b,-dl)).mean() for dl in shifts)
best=-1
for trial in range(int(sys.argv[4]) if len(sys.argv)>4 else 200):
    b=rng.random(n)
    if trial%3==0: b=(rng.random(n)<0.5).astype(float)
    v=-1
    for it in range(60):
        a,_=best_a(b)
        b,_=best_a(a)

        vv=V(a,b)
        if vv<=v+1e-10: break
        v=vv
    if v>best:
        best=v; ba,bb=a.copy(),b.copy()
print(n,d,"best V",best,"TDMA",0.5-d/n, "const",0.25)
np.set_printoptions(precision=2,linewidth=200)
np.save(f"alt_{n}_{d}.npy",np.vstack([ba,bb]))
