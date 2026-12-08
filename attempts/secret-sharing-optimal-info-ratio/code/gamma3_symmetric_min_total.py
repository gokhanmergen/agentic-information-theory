"""Shannon LP for Gamma_3: minimize H(all shares) subject to every share <= 2 H(S); then average the
optimum over the 36-element automorphism group (shifts, reflection, X<->Y swap) and print orbit values.
claude-opus-5-5, 2026-12-07. Output: gamma3_symmetric_min_total.log."""
import itertools, numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack
k=3; npart=3*k; n=npart+1; full=(1<<n)-1; nv=1<<n
X=lambda i:1+(i%k); Y=lambda i:1+k+(i%k); Hh=lambda s:1+2*k+(s%k)
def auth(m): return any((m>>Hh(s)&1) and all((m>>Y(i)&1) or (m>>X(i+s)&1) for i in range(k)) for s in range(k))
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
for t in range(npart): add({1<<(t+1):1},2)   # max share <= 2
Aub=csr_matrix((V,(R,C)),shape=(r,nv)); bub=np.array(b,float)
E=[];be=[]
E.append({0:1});be.append(0); E.append({1:1});be.append(1)
for m in range(0,nv,2):
    if m: E.append({m|1:1,m:-1}); be.append(0 if auth(m) else 1)
ER,EC,EV=[],[],[]
for e,dd in enumerate(E):
    for kk,vv in dd.items(): ER.append(e);EC.append(kk);EV.append(vv)
Aeq=csr_matrix((EV,(ER,EC)),shape=(len(E),nv))
import sys
obj=sys.argv[1] if len(sys.argv)>1 else "full"
c=np.zeros(nv)
if obj=="full": c[full^1]=1
elif obj=="sumall": c[:]=1
res=linprog(c,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=np.array(be,float),bounds=[(0,None)]*nv,method="highs")
h=res.x; print("status",res.status,"obj",res.fun)
# symmetrize over G: X_i->X_{e i+u}, Y_i->Y_{e i+v}, h_s->h_{e s+u-v}; also swap X_i<->Y_{-i}
def perm(u,v,e,sw):
    p={0:0}
    for i in range(k):
        if not sw: p[X(i)]=X(e*i+u); p[Y(i)]=Y(e*i+v)
        else: p[X(i)]=Y(-(e*i+u)); p[Y(i)]=X(-(e*i+v))
    for s in range(k): p[Hh(s)]=Hh(e*s+u-v)
    return p
perms=[perm(u,v,e,sw) for u in range(k) for v in range(k) for e in (1,-1) for sw in (0,1)]
# sanity: perms preserve auth
for p in perms:
    for m in range(0,nv,2):
        mm=sum(1<<p[t] for t in range(n) if m>>t&1)
        assert auth(m)==auth(mm)
hs=np.zeros(nv)
for p in perms:
    for m in range(nv):
        mm=sum(1<<p[t] for t in range(n) if m>>t&1); hs[mm]+=h[m]
hs/=len(perms)
np.save("sym_%s.npy"%obj,hs)
def Hn(names):
    m=0
    for nm in names:
        t,i=nm[0],int(nm[1:]); m|=1<<({'X':X,'Y':Y,'h':Hh,'S':lambda i:0}[t](i))
    return hs[m]
for g in [["X0"],["h0"],["X0","X1"],["X0","Y0"],["X0","Y1"],["X0","h0"],["Y0","h0"],["h0","h1"],["X0","X1","X2"],["X0","X1","X2","Y0","Y1","Y2"],["h0","h1","h2"],["X0","X1","X2","h0"],["X0","X1","X2","Y0","Y1","Y2","h0","h1","h2"],["X0","Y0","h0"],["X0","Y1","h1"]]:
    print(g, round(Hn(g),4), " +S:", round(Hn(g+["S0"]),4))
