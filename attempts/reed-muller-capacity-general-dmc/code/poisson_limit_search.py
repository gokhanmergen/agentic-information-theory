"""Multi-start local search (SLSQP) over q->0 (Poisson-limit) comparison channels for Z_q.

k pairs of report symbols swapped by the involution; nu0, nu1 = aligned report intensities
(per unit q).  Maximizes C (comparison BMS capacity) subject to the more-capable constraint
phi(p) <= p ln(1/p) and the transfer criterion eta <= C (bits).  Prints best ratio C/I_unif.
Local search only: results are lower bounds on the route optimum, not a ceiling proof.
Usage: python3 poisson_limit_search.py [seeds]   (2026-12-08, claude-opus-5-5)
"""
import numpy as np, sys
from scipy.optimize import minimize
LN2=np.log(2)
# p grid: dense near 0,1
t=np.concatenate([np.logspace(-8,-1,80),np.linspace(0.1,0.9,161),1-np.logspace(-1,-8,80)])
P=np.unique(np.clip(t,1e-9,1-1e-9))
P_eta=P[np.abs(P-0.5)>1e-4]
def xlogy(x,y):
    with np.errstate(all='ignore'):
        r=np.where(x>0,x*np.log(np.where(x>0,x,1)/np.where(y>0,y,1)),0.0)
    return r
def unpack(z,k):
    v=np.exp(z); return v[:2*k],v[2*k:]
def sigma(v,k): return np.concatenate([v[k:],v[:k]])
def phi(nu0,nu1,k,p):
    mu0=nu0; mu1=sigma(nu1,k)
    m=p[:,None]*mu1[None]+(1-p[:,None])*mu0[None]
    return (p[:,None]*xlogy(mu1[None],m)+(1-p[:,None])*xlogy(mu0[None],m)).sum(1)
def cap(nu0,nu1,k):
    Q=(nu0+nu1)/2; Qs=sigma(Q,k)
    return (xlogy(Q,(Q+Qs)/2)).sum()
def Dp(m,Q): return (xlogy(m,Q)-m+Q).sum(-1)
def eta(nu0,nu1,k,p):
    Q=(nu0+nu1)/2
    m=(1-p[:,None])*nu0[None]+p[:,None]*nu1[None]
    hp=-(p*np.log(p)+(1-p)*np.log(1-p))
    return Dp(m,Q[None])/(LN2-hp)
def run(k,seed):
    rng=np.random.default_rng(seed)
    z0=rng.normal(-1,1.5,4*k)
    obj=lambda z: -cap(*unpack(z,k),k)
    cons=[{'type':'ineq','fun':lambda z: -P*np.log(P)-phi(*unpack(z,k),k,P)},
          {'type':'ineq','fun':lambda z: cap(*unpack(z,k),k)/LN2-eta(*unpack(z,k),k,P_eta)}]
    r=minimize(obj,z0,constraints=cons,method='SLSQP',options={'maxiter':2000,'ftol':1e-12})
    nu0,nu1=unpack(r.x,k)
    c=cap(nu0,nu1,k); feas=min((-P*np.log(P)-phi(nu0,nu1,k,P)).min(), (c/LN2-eta(nu0,nu1,k,P_eta)).min())
    return 2*c/LN2,feas,nu0,nu1
if __name__=='__main__':
    for k in [1,2,3,4]:
        best=None
        for s in range(int(sys.argv[1]) if len(sys.argv)>1 else 20):
            try: R=run(k,s)
            except Exception as e: continue
            if R[1]>-1e-7 and (best is None or R[0]>best[0]): best=R
        print(k,best[0],best[1]); print(' nu0',np.round(best[2],4)); print(' nu1',np.round(best[3],4))
