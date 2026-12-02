import numpy as np
from scipy.optimize import minimize
L2=np.log(2)
def H(p):
    p=np.asarray(p); p=p[p>1e-300]; return -(p*np.log(p)).sum()/L2
def h(q): return H([q,1-q])
def chanv(phi,K):
    pw=np.exp(phi[:K]-phi[:K].max()); pw/=pw.sum()
    S=np.exp(phi[K:].reshape(K,3)); S/=S.sum(1,keepdims=True)
    pi=pw@S
    I1=h(pi[2])-sum(pw[k]*h(S[k,2]) for k in range(K))
    I2=h(pi[0])-sum(pw[k]*h(S[k,0]) for k in range(K))
    HYW=sum(pw[k]*H(S[k]) for k in range(K))
    return min(I1,I2),h(pi[2]),h(pi[0]),min(I1,I2)+HYW,H(pi)
rng=np.random.default_rng(2)
for q in [1/8,1/4,1/3,1/2,2/3,3/4]:
    HC=h(q);HU=HC+(1-q);HUV=HC+2*(1-q)
    def rs(z,K):
        c0,c1,c2,cS,Hp=chanv(z,K); return min(c0/HC,c1/HU,c2/HU,cS/HUV)
    def rcs(z):
        pi=np.exp(z);pi/=pi.sum(); return min(h(pi[2])/HU,h(pi[0])/HU,H(pi)/HUV)
    bcs=max(-minimize(lambda z:-rcs(z),rng.normal(size=3),method='Nelder-Mead').fun for _ in range(20))
    best=0
    for K in [2,3,4]:
        for t in range(15):
            r=minimize(lambda z:-rs(z,K),rng.normal(size=4*K)*2,method='Nelder-Mead',options={'maxiter':20000,'xatol':1e-10,'fatol':1e-12})
            r=minimize(lambda z:-rs(z,K),r.x,method='Nelder-Mead',options={'maxiter':20000,'xatol':1e-10,'fatol':1e-12})
            best=max(best,-r.fun)
    print(f"q={q:.4f} HC={HC:.4f} HU={HU:.4f} HUV={HUV:.4f} rho_cs={bcs:.6f} rho*={best:.6f}",flush=True)
