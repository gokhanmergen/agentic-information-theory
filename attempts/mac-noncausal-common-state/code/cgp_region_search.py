"""CGP sum-rate search on the k-letter fair binary switch (attempt 2026-12-08, claude-opus-5-5).
Usage: python3 cgp_region_search.py k K seed restarts.  U_i = X_i (block symbols), U0 in [K].
Objective: max t s.t. t <= A1+A2, t <= A3, t <= A4, A1,A2 >= 0 (SLSQP, random restarts).
Reported value is per channel use (divided by k)."""
import numpy as np, itertools, sys
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 0)
k=int(sys.argv[1]); K=int(sys.argv[2])
nS=2**k; nX=2**k
# y = f(x1,x2,s): bitwise switch
def f(x1,x2,s):
    return (x1 & ~s | x2 & s) & (nX-1)
F=np.zeros((nX,nX,nS),dtype=int)
for a in range(nX):
  for b in range(nX):
    for s in range(nS): F[a,b,s]=f(a,b,s)
Yoh=np.zeros((nS,nX,nX,nX))  # s,v1,v2,y
for s in range(nS):
  for a in range(nX):
    for b in range(nX): Yoh[s,a,b,F[a,b,s]]=1
PS=np.ones(nS)/nS
def H(p):
    p=p[p>1e-300]; return -(p*np.log2(p)).sum()
def unpack(th):
    i=0
    a=th[i:i+nS*K].reshape(nS,K); i+=nS*K
    b=th[i:i+nS*K*nX].reshape(nS,K,nX); i+=nS*K*nX
    c=th[i:i+nS*K*nX].reshape(nS,K,nX)
    sm=lambda z: np.exp(z-z.max(-1,keepdims=True))/np.exp(z-z.max(-1,keepdims=True)).sum(-1,keepdims=True)
    return sm(a),sm(b),sm(c)
def terms(th):
    pu,p1,p2=unpack(th)
    J=PS[:,None,None,None]*pu[:,:,None,None]*p1[:,:,:,None]*p2[:,:,None,:]  # s,u,v1,v2
    J5=J[...,None]*Yoh[:,None,:,:,:]  # s,u,v1,v2,y
    def Hm(axes_keep):
        ax=tuple(i for i in range(5) if i not in axes_keep)
        return H(J5.sum(axis=ax).ravel())
    # entropies; index: s0 u1 v1=2 v2=3 y4
    h=lambda *a: Hm(set(a))
    Hu=h(1)
    I_V1V2_Y_U = h(1,2,3)+h(1,4)-h(1,2,3,4)-Hu
    I_V1_S_U = h(1,2)+h(0,1)-h(0,1,2)-Hu
    I_V2_S_U = h(1,3)+h(0,1)-h(0,1,3)-Hu
    I_V1_Y_UV2 = h(1,2,3)+h(1,3,4)-h(1,2,3,4)-h(1,3)
    I_V2_Y_UV1 = h(1,2,3)+h(1,2,4)-h(1,2,3,4)-h(1,2)
    I_U_Y=h(1)+h(4)-h(1,4); I_U_S=h(1)+h(0)-h(0,1)
    A3=I_V1V2_Y_U-I_V1_S_U-I_V2_S_U
    A4=A3+I_U_Y-I_U_S
    A1=I_V1_Y_UV2-I_V1_S_U; A2=I_V2_Y_UV1-I_V2_S_U
    return np.array([A1,A2,A3,A4])
nth=nS*K+2*nS*K*nX
best=-1
for r in range(int(sys.argv[4]) if len(sys.argv)>4 else 20):
    x0=np.concatenate([rng.normal(0,3,nth),[0.0]])
    cons=[{'type':'ineq','fun':(lambda z,j=j: terms(z[:-1])[j]-(z[-1] if j>=2 else 0))} for j in range(4)]
    cons.append({'type':'ineq','fun':lambda z: terms(z[:-1])[0]+terms(z[:-1])[1]-z[-1]})
    res=minimize(lambda z:-z[-1],x0,constraints=cons,method='SLSQP',options={'maxiter':500,'ftol':1e-10})
    T=terms(res.x[:-1]); val=min(T[0]+T[1],T[2],T[3]) if min(T[0],T[1])>=-1e-9 else -1
    if val>best:
        best=val; bx=res.x
        print(r,val/k,T/k,flush=True)
np.save('cgp_best_k%d_K%d.npy'%(k,K),bx)
print('best per-symbol',best/k, 'logphi',np.log2((1+5**.5)/2))
