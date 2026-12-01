"""BT Lagrangian sweep over posterior-mean laws (mixtures of k=3 zero-mean two-point laws per encoder).
Usage: python bt_lagrangian.py p seed ; writes btpts_<p>.npy with rows (lam, T=(D1+D2)/2, Rsum, D1, D2)."""
import sys
from bt_posterior_lib import *
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
p=float(sys.argv[1]); rho=1-2*p
k=3
def laws(x):
    s=lambda t: 1/(1+np.exp(-t))
    al=s(x[0:k]); be=s(x[k:2*k]); c=np.exp(x[2*k:3*k]-x[2*k:3*k].max()); c/=c.sum()
    a,wa=twopoint_mix(al,be,c)
    al=s(x[3*k:4*k]); be=s(x[4*k:5*k]); c=np.exp(x[5*k:6*k]-x[5*k:6*k].max()); c/=c.sum()
    b,wb=twopoint_mix(al,be,c)
    return a,wa,b,wb
def obj(x,lam):
    a,wa,b,wb=laws(x)
    S,R1,R2,D1,D2=bt_point(a,wa,b,wb,rho)
    return S+lam*(D1+D2)/2
pts=[]
for lam in np.concatenate([np.linspace(0.05,2,25),np.linspace(2,12,30),[15,20,30,50]]):
    best=None
    for t in range(12):
        x=rng.normal(size=6*k)*2
        r=minimize(obj,x,args=(lam,),method='Nelder-Mead',options={'maxiter':6000,'xatol':1e-9,'fatol':1e-12})
        r=minimize(obj,r.x,args=(lam,),method='BFGS')
        if best is None or r.fun<best.fun: best=r
    a,wa,b,wb=laws(best.x)
    S,R1,R2,D1,D2=bt_point(a,wa,b,wb,rho)
    pts.append((lam,(D1+D2)/2,S,D1,D2))
    print(f"{lam:7.3f} T={(D1+D2)/2:.5f} S={S:.6f} D1={D1:.4f} D2={D2:.4f}", flush=True)
np.save(f'btpts_{p}.npy',np.array(pts))
