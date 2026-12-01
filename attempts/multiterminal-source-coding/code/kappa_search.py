"""Low-rate BT constant: maximize kappa = (E|A+rho B|+E|rho A+B|)^2 / (4(EA^2+EB^2)) over independent zero-mean
finite-support A,B (m atoms each), random restarts. Compare with max((1+rho)^2/4, 1/2) and CW (1+rho^2)/2."""
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(1)
def unpack(x,m):
    a=x[:m]; wa=np.exp(x[m:2*m]); wa/=wa.sum()
    b=x[2*m:3*m]; wb=np.exp(x[3*m:]); wb/=wb.sum()
    a=a-(wa*a).sum(); b=b-(wb*b).sum()
    return a,wa,b,wb
def negk(x,m,rho):
    a,wa,b,wb=unpack(x,m)
    W=np.outer(wa,wb)
    F=(W*np.abs(a[:,None]+rho*b[None,:])).sum()+(W*np.abs(rho*a[:,None]+b[None,:])).sum()
    S=(wa*a*a).sum()+(wb*b*b).sum()
    return -F*F/(4*S)
for rho in [0.1,0.2,0.3,0.36,0.4,0.414,0.45,0.5,0.6,0.8,0.9]:
    best=0
    for m in [2,3,4,6]:
        for t in range(60):
            x=rng.normal(size=4*m)
            r=minimize(negk,x,args=(m,rho),method='Nelder-Mead',options={'maxiter':20000,'xatol':1e-10,'fatol':1e-13})
            r=minimize(negk,r.x,args=(m,rho),method='Powell')
            best=max(best,-r.fun)
    print(rho, best, max((1+rho)**2/4,0.5), (1+rho**2)/2)
