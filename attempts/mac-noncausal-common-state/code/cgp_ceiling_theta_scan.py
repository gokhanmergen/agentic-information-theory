# Scan F(theta) = sup over one U0-slice (sigma, P(V1|S), P(V2|S)) of g + theta*d (Nelder-Mead, 300 restarts).
# g = H(S|V1,V2,Y) - I(V1;V2), d = H(Y) - H(S). Attempt 2026-12-08, claude-opus-5-5.
import numpy as np
from scipy.optimize import minimize
def h(p):
    p=np.clip(p,1e-300,1); return -(p*np.log2(p)).sum()
def gd(z):
    s,a0,a1,b0,b1=1/(1+np.exp(-np.asarray(z)))
    J=np.zeros((2,2,2)) # s,v1,v2
    PS=[1-s,s]; A=[a0,a1]; B=[b0,b1]
    for S in range(2):
      for v1 in range(2):
        for v2 in range(2):
          J[S,v1,v2]=PS[S]*(A[S] if v1 else 1-A[S])*(B[S] if v2 else 1-B[S])
    # Y
    J4=np.zeros((2,2,2,2))
    for S in range(2):
      for v1 in range(2):
        for v2 in range(2):
          y=v1 if S==0 else v2; J4[S,v1,v2,y]=J[S,v1,v2]
    Hm=lambda keep: h(J4.sum(axis=tuple(i for i in range(4) if i not in keep)).ravel())
    HS_V1V2Y=Hm({0,1,2,3})-Hm({1,2,3})
    I12=Hm({1})+Hm({2})-Hm({1,2})
    g=HS_V1V2Y-I12; d=Hm({3})-Hm({0})
    return g,d,s
lphi=np.log2((1+5**.5)/2)
rng=np.random.default_rng(0)
for th in [0,0.25,0.5,0.75,1.0]:
    best=-9
    for r in range(300):
        res=minimize(lambda z: -(gd(z)[0]+th*gd(z)[1]), rng.normal(0,3,5),method='Nelder-Mead',options={'maxiter':4000,'xatol':1e-9,'fatol':1e-12})
        if -res.fun>best: best=-res.fun; bz=res.x
    g,d,s=gd(bz); print(th,best,'g',g,'d',d,'sigma',s, 'params',1/(1+np.exp(-bz)), 'logphi',lphi)
