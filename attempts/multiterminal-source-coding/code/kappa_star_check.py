"""Key inequality (*) at rho*=sqrt(2)-1 over two-point laws: E|A+rho B|+E|rho A+B| <= sqrt(2) sqrt(EA^2+EB^2).
Prints max of LHS/RHS (grid over skews uA,uB and scale ratio r=sigma_B/sigma_A in [0,1], plus local refinement)."""
import numpy as np
rho=np.sqrt(2)-1
def F(uA,uB,r):
    # A two-point with sigma=1, skew uA; B two-point sigma=r, skew uB
    al,be=np.exp(uA),np.exp(-uA); ga,de=r*np.exp(uB),r*np.exp(-uB)
    pa=be/(al+be); pb=de/(ga+de)
    A=[(al,pa),(-be,1-pa)]; B=[(ga,pb),(-de,1-pb)]
    s=0
    for a,wa in A:
        for b,wb in B:
            s=s+wa*wb*(np.abs(a+rho*b)+np.abs(rho*a+b))
    return s/np.sqrt(2*(1+r*r))
u=np.linspace(-5,5,401); r=np.linspace(0,1,401)
UA,UB,R=np.meshgrid(u,u,r,indexing='ij')
V=F(UA,UB,R)
i=np.unravel_index(V.argmax(),V.shape)
print('max ratio',V.max(),'at uA,uB,r=',u[i[0]],u[i[1]],r[i[2]])
# local refine from many random starts
from scipy.optimize import minimize
rng=np.random.default_rng(0); best=0
for t in range(3000):
    x0=np.array([rng.uniform(-6,6),rng.uniform(-6,6),rng.uniform(0,1)])
    res=minimize(lambda x:-F(x[0],x[1],min(max(x[2],0),1)),x0,method='Nelder-Mead',options={'xatol':1e-12,'fatol':1e-15})
    best=max(best,-res.fun)
print('refined max',best, 'excess',best-1)
