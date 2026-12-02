"""Dead-end check 2 (NXY channel, eps = 1/2, lambda = 2): does a non-trivial U2 help in the
THREE-letter HK region?  Joint search over p(x1^3), |U2| = m in {2,3}, p(u2), p(x2^3|u2)
(L-BFGS on the smooth surrogate a1 + b1 + c2 = I(X1;Y1|U2) + I(X1,U2;Y1) + H(X2|U2), seed 1,
30 random starts per m), then the exact 2-D LP  max 2R1+R2  over all HK constraints with U1 = const.
Result (2026-12-01): best LP value 1.1102044, i.e. the TIN value of the 3-letter repetition scheme;
no improvement from U2 was found (limited random search, not a proof).
Needs numpy + scipy.  Usage: python hk3_u2_search.py
"""
import numpy as np, itertools
from scipy.optimize import minimize, linprog
P0 = {(0,0):1.0,(0,1):0.5,(1,0):1.0,(1,1):0.0}
def Wk(k):
    n=2**k; bits=[[(s>>(k-1-i))&1 for i in range(k)] for s in range(n)]
    W=np.ones((n,n,n))
    for a in range(n):
        for b in range(n):
            for c in range(n):
                pr=1.0
                for i in range(k):
                    p0=P0[(bits[a][i],bits[b][i])]; pr*= p0 if bits[c][i]==0 else 1-p0
                W[a,b,c]=pr
    return W
def Hs(p):
    p=np.asarray(p).ravel(); p=p[p>1e-300]; return float(-(p*np.log2(p)).sum())
def quants(p1,th,P2,W):
    # joint over (u,x1,x2,y)
    J=th[:,None,None,None]*p1[None,:,None,None]*P2[:,None,:,None]*W[None]
    Hy=Hs(J.sum((0,1,2))); Huy=Hs(J.sum((1,2))); Hu=Hs(th)
    Hx1y=Hs(J.sum((0,2))); Hux1y=Hs(J.sum(2)); Hx1=Hs(p1)
    Hux1=Hu+Hx1
    a1 = (Hux1 - Hu) + (Huy - Hu) - (Hux1y - Hu)   # I(X1;Y|U)
    b1 = Hy + Hux1 - Hux1y                          # I(X1 U;Y)
    px2=(th[:,None]*P2).sum(0); H2=Hs(px2)
    c2 = sum(th[u]*Hs(P2[u]) for u in range(len(th)))  # H(X2|U)
    return a1,b1,c2,H2
def lpval(a1,b1,c2,H2,k,lam=2.0):
    # max lam R1+R2 s.t. R1<=a1,R2<=H2,R1+R2<=b1+c2,R1+R2<=a1+H2,2R1+R2<=a1+b1+c2,R1+2R2<=H2+c2+b1 (all /k)
    A=[[1,0],[0,1],[1,1],[1,1],[2,1],[1,2]]; b=[a1,H2,b1+c2,a1+H2,a1+b1+c2,H2+c2+b1]
    r=linprog([-lam,-1],A_ub=A,b_ub=b,bounds=[(0,None),(0,None)],method='highs')
    return -r.fun/k, r.x/k

# ---- search ----
k=3; n=8; W=Wk(k)
wt=[bin(s).count('1') for s in range(n)]
a,b,c=0.434823,0.136205,0.154298
p1=np.zeros(n); p1[0]=a; p1[-1]=1-a
p2=np.array([0 if w==0 else b if w==1 else c if w==2 else 1-3*b-3*c for w in wt])
q=quants(p1,np.array([1.0]),p2[None],W); print('TIN',lpval(*q,k))
def sm(v): v=v-v.max(); e=np.exp(v); return e/e.sum()
rng=np.random.default_rng(1); best=-1
for m in (2,3):
  for r in range(30):
    z0=rng.normal(size=n+m+m*n)
    def unpack(z):
        return sm(z[:n]),sm(z[n:n+m]),np.array([sm(z[n+m+u*n:n+m+(u+1)*n]) for u in range(m)])
    def obj(z):
        p1,th,P2=unpack(z); qq=quants(p1,th,P2,W); return -(qq[0]+qq[1]+qq[2])/k
    res=minimize(obj,z0,method='L-BFGS-B',options=dict(maxiter=3000))
    p1_,th,P2=unpack(res.x); qq=quants(p1_,th,P2,W); v=lpval(*qq,k)
    if v[0]>best: best=v[0]; print(m,r,'surrogate',-res.fun,'LP',v, 'a1,b1,c2,H2',np.round(qq,4)); print(np.round(p1_,4),np.round(th,4)); print(np.round(P2,4))
