# float: bound from cut-set-type channel constraints only: S<=log3, 2R0+R1+R2<=2 (H(Y1)+H(Y2)<=2)
import numpy as np
from scipy.optimize import minimize
L2=np.log(2)
def H(p):
    p=np.asarray(p,float); p=p[p>1e-300]; return -(p*np.log(p)).sum()/L2
def h(t): return H([t,1-t])
def sm(z): e=np.exp(z-z.max()); return e/e.sum()
P=np.ones(3)/3; l3=np.log2(3)
def f(z,K):
    M=np.array([sm(z[K*i:K*i+K]) for i in range(3)]); J=P[:,None]*M; pw=J.sum(0); HUV=HU=HV=0
    for k in range(K):
        s=J[:,k]/pw[k]; HUV+=pw[k]*H(s); HU+=pw[k]*h(s[2]); HV+=pw[k]*h(s[0])
    a=l3-HUV; b=HU+HV-HUV
    # also individual: R0+R1 <= 1
    return min(l3/(l3+b), 2/(l3+a+b), 1/(a+HU), 1/(a+HV))
rng=np.random.default_rng(0); best=0
for K in [2,3,4]:
    for t in range(30):
        r=minimize(lambda z:-f(z,K),rng.normal(size=3*K)*2,method='Nelder-Mead',options={'maxiter':20000,'xatol':1e-11,'fatol':1e-13})
        best=max(best,-r.fun)
    print(K,best)
