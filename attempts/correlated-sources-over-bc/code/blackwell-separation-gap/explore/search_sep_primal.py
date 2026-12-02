import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(1)
L2=np.log(2)
def H(p):
    p=np.asarray(p); p=p[p>1e-300]; return -(p*np.log(p)).sum()/L2
def h(q): return H([q,1-q])
P=np.array([1/3,1/3,1/3])  # source on (00,01,11)
def src(theta,K):
    M=np.exp(theta.reshape(3,K)); M/=M.sum(1,keepdims=True)  # p(ws|uv)
    J=P[:,None]*M; pw=J.sum(0)
    a=0;HU=0;HV=0;HUV=0
    for k in range(K):
        if pw[k]<1e-15: continue
        s=J[:,k]/pw[k]
        HUV+=pw[k]*H(s); HU+=pw[k]*h(s[0]+s[1]); HV+=pw[k]*h(s[0])
    a=np.log2(3)-HUV; b=HU+HV-HUV
    return a,HU,HV,b
def chan(phi,K):
    pw=np.exp(phi[:K]); pw/=pw.sum()
    S=np.exp(phi[K:].reshape(K,3)); S/=S.sum(1,keepdims=True)
    pi=pw@S
    I1=h(pi[2])-sum(pw[k]*h(S[k,2]) for k in range(K))
    I2=h(pi[0])-sum(pw[k]*h(S[k,0]) for k in range(K))
    HYW=sum(pw[k]*H(S[k]) for k in range(K))
    return min(I1,I2),h(pi[2]),h(pi[0]),min(I1,I2)+HYW
def rho(z,Ks,Kc):
    a,HU,HV,b=src(z[:3*Ks],Ks); c0,c1,c2,cS=chan(z[3*Ks:],Kc)
    r=[c1/(a+HU),c2/(a+HV),cS/(np.log2(3)+b)]
    if a>1e-12: r.append(c0/a)
    return min(r)
best=0
for Ks,Kc in [(1,1),(2,2),(3,3),(4,4),(5,5)]:
    n=3*Ks+Kc+3*Kc
    for t in range(60):
        z0=rng.normal(size=n)*2
        res=minimize(lambda z:-rho(z,Ks,Kc),z0,method='Nelder-Mead',options={'maxiter':20000,'xatol':1e-10,'fatol':1e-12})
        res=minimize(lambda z:-rho(z,Ks,Kc),res.x,method='Nelder-Mead',options={'maxiter':20000,'xatol':1e-10,'fatol':1e-12})
        if -res.fun>best:
            best=-res.fun; bz=(Ks,Kc,res.x)
    print(Ks,Kc,best,flush=True)
Ks,Kc,z=bz
print('src',src(z[:3*Ks],Ks)); print('chan',chan(z[3*Ks:],Kc))
M=np.exp(z[:3*Ks].reshape(3,Ks)); M/=M.sum(1,keepdims=True); print(np.round(M,4))
phi=z[3*Ks:]; pw=np.exp(phi[:Kc]); pw/=pw.sum(); S=np.exp(phi[Kc:].reshape(Kc,3)); S/=S.sum(1,keepdims=True); print(np.round(pw,4)); print(np.round(S,4))
