"""Common-information (linear-scheme) LP lower bounds on sigma(Gamma_3), claude-opus-5-5, 2026-12-07.
Variables: secret, 9 shares, one auxiliary Z forced to be the common information of a pair (A,B):
H(Z|A)=H(Z|B)=0, H(Z)=I(A;B) (valid for linear schemes). Shannon elemental inequalities on all 11 variables.
Usage: python3 gamma3_common_info_lp.py [pair names...]; output in gamma3_common_info_lp.log."""
import itertools, numpy as np, sys, time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack
k=3; npart=3*k; n=npart+2   # var 0 secret, 1..9 parts, 10 = Z (common info)
full=(1<<n)-1; nv=1<<n
X=lambda i:1+(i%k); Y=lambda i:1+k+(i%k); Hh=lambda s:1+2*k+(s%k)
ZB=1<<(n-1)
def auth(m):
    return any((m>>Hh(s)&1) and all((m>>Y(i)&1) or (m>>X(i+s)&1) for i in range(k)) for s in range(k))
R,C,V,b=[],[],[],[]; r=0
def add(d,rhs):
    global r
    for kk,vv in d.items():
        if vv: R.append(r); C.append(kk); V.append(vv)
    b.append(rhs); r+=1
for i in range(n): add({full^(1<<i):1, full:-1},0)
for i,j in itertools.combinations(range(n),2):
    rest=[t for t in range(n) if t not in (i,j)]
    for rr in range(len(rest)+1):
        for K in itertools.combinations(rest,rr):
            Km=sum(1<<t for t in K); add({Km|1<<i:-1,Km|1<<j:-1,Km|1<<i|1<<j:1,Km:1},0)
Aub=csr_matrix((V,(R,C)),shape=(r,nv+1)); bub=np.array(b,float)
def base_eq():
    E=[];be=[]
    E.append({0:1});be.append(0); E.append({1:1});be.append(1)
    for m in range(0,1<<(n-1),2):
        if m: E.append({m|1:1,m:-1}); be.append(0 if auth(m) else 1)
    return E,be
def solve(pairs, obj="max"):
    E,be=base_eq()
    for (A,B) in pairs:
        E.append({A|ZB:1,A:-1}); be.append(0)
        E.append({B|ZB:1,B:-1}); be.append(0)
        d={ZB:1}; 
        for key,val in ((A,-1),(B,-1),(A|B,1)): d[key]=d.get(key,0)+val
        E.append(d); be.append(0)
    ER,EC,EV=[],[],[]
    for e,dd in enumerate(E):
        for kk,vv in dd.items():
            if vv: ER.append(e);EC.append(kk);EV.append(vv)
    Aeq=csr_matrix((EV,(ER,EC)),shape=(len(E),nv+1))
    rows=[]
    if obj=="max":
        ex=np.zeros((npart,nv+1))
        for t in range(npart): ex[t,1<<(t+1)]=1; ex[t,nv]=-1
        Au=vstack([Aub,csr_matrix(ex)]); bu=np.r_[bub,np.zeros(npart)]
        c=np.zeros(nv+1); c[nv]=1
    else:
        Au=Aub;bu=bub; c=np.zeros(nv+1)
        for t in range(npart): c[1<<(t+1)]=1
    res=linprog(c,A_ub=Au,b_ub=bu,A_eq=Aeq,b_eq=np.array(be,float),bounds=[(0,None)]*(nv+1),method="highs")
    return res.fun
def S(*idx): return sum(1<<t for t in idx)
Xall=S(*[X(i) for i in range(k)]); Yall=S(*[Y(i) for i in range(k)]); Hall=S(*[Hh(s) for s in range(k)])
cands={
 "X,Y":(Xall,Yall),
 "X,H":(Xall,Hall),
 "Xh0,Yh0":(Xall|S(Hh(0)),Yall|S(Hh(0))),
 "Xh0,Yh1":(Xall|S(Hh(0)),Yall|S(Hh(1))),
 "X0X1,Y0Y1":(S(X(0),X(1)),S(Y(0),Y(1))),
 "X0Y0,X1Y1":(S(X(0),Y(0)),S(X(1),Y(1))),
 "h0X0,h1X1":(S(Hh(0),X(0)),S(Hh(1),X(1))),
 "h0,h1": (S(Hh(0)),S(Hh(1))),
 "h0Y,h1Y":(S(Hh(0))|Yall,S(Hh(1))|Yall),
}
which=sys.argv[1:] or list(cands)
t=time.time(); print("shannon max",solve([]), time.time()-t, flush=True)
for nm in which:
    t=time.time(); print(nm, solve([cands[nm]]), round(time.time()-t,1), flush=True)
