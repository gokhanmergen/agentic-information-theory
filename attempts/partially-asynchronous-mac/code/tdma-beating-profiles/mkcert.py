import numpy as np, json
from fractions import Fraction as F
from scipy.optimize import linprog
D=1000
def lp_a(b,n,d):
    B=b.mean(); nv=n+2; c=np.zeros(nv); c[-1]=-1; A=[];bu=[]
    r=np.zeros(nv); r[:n]=-1/n; r[n]=1; r[-1]=1; A.append(r); bu.append(0)
    r=np.zeros(nv); r[n]=1; r[-1]=1; A.append(r); bu.append(B)
    for dl in range(-d,d+1):
        r=np.zeros(nv); r[:n]=np.roll(b,-dl)/n; r[n]=-1; A.append(r); bu.append(0)
    res=linprog(c,A_ub=np.array(A),b_ub=bu,bounds=[(0,1)]*n+[(None,None)]*2,method='highs')
    return np.clip(res.x[:n],0,1)
def exactV(ai,bi,n,d):  # integer profiles on grid 1/D
    A=sum(ai); B=sum(bi)
    mx=max(sum(ai[j]*bi[(j+dl)%n] for j in range(n)) for dl in range(-d,d+1))
    # V = min(A,B)/(nD) - mx/(n D^2)
    return F(min(A,B),n*D)-F(mx,n*D*D)
out={}
for f,n,d in [("prof_100_10.npy",100,10),("alt_110_10.npy",110,10),("prof_200_17.npy",200,17)]:
    a,b=np.load(f)
    best=None
    for it in range(6):
        bi=[int(round(x*D)) for x in b]; b=np.array(bi)/D
        a=lp_a(b,n,d); ai=[int(round(x*D)) for x in a]; a=np.array(ai)/D
        v=exactV(ai,bi,n,d)
        if best is None or v>best[0]: best=(v,ai,bi)
        b=lp_a(a,n,d)
    v,ai,bi=best
    print(n,d,"exact V",v,float(v),"TDMA",F(1,2)-F(d,n),"gain",float(v-(F(1,2)-F(d,n))))
    out[f"{n},{d}"]={"D":D,"a":ai,"b":bi}
json.dump(out,open("profiles.json","w"))
