# General single-letter private information P^(1)(T_p): optimize over ensembles of K qubit states.
import numpy as np, sys
from scipy.optimize import minimize
from np_scan import chan, priv, bloch
def unpack(x,K):
    w=np.exp(x[:K]); w/=w.sum()
    ens=[]
    for k in range(K):
        v=x[K+3*k:K+3*k+3]; n=np.linalg.norm(v); r=np.tanh(n)
        v=v/n*r if n>0 else v
        ens.append((w[k],bloch(v)))
    return ens
def best(p,K,trials=40,seed=0):
    rng=np.random.default_rng(seed); Kr=chan(p); b=-1
    for t in range(trials):
        x0=rng.normal(size=4*K)
        r=minimize(lambda x:-priv(unpack(x,K),Kr),x0,method='Nelder-Mead',options={'maxiter':4000,'xatol':1e-9,'fatol':1e-12})
        if -r.fun>b: b=-r.fun; bx=r.x
    return b,bx
if __name__=="__main__":
    K=int(sys.argv[1])
    for p in [float(a) for a in sys.argv[2:]]:
        b,bx=best(p,K)
        print(p,K,b,[ (round(w,4),np.round(np.real([np.trace(r@s) for s in [np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]]),4)) for w,r in unpack(bx,K)])
