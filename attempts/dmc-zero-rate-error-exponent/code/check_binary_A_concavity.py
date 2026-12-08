# Random search for violations of global concavity of A_W(rho)=max_q E_0(rho,q;W)
# for binary-input DMCs (2 x k, k=2..5, Dirichlet rows with concentration 10^U(-1.5,0.5)).
# Prints the largest positive change of the slope of A_W over the rho grid.
# Seed 1, 1500 channels; output in check_binary_A_concavity.log.

import numpy as np
from scipy.optimize import minimize_scalar
rng=np.random.default_rng(1)
def Z(rho,q,W):
    b=1/(1+rho)
    inner=q*W[0]**b+(1-q)*W[1]**b
    return np.sum(inner**(1+rho))
def A(rho,W):
    r=minimize_scalar(lambda q:Z(rho,q,W),bounds=(0,1),method='bounded',options={'xatol':1e-13})
    v=min(r.fun,Z(rho,0.5,W))
    return -np.log2(v)
worst=(0,None)
rhos=np.concatenate([np.linspace(0.02,3,60),np.linspace(3.2,30,40)])
for trial in range(1500):
    k=rng.integers(2,6)
    conc=10**rng.uniform(-1.5,0.5)
    W=rng.dirichlet([conc]*k,size=2)+1e-300
    W=W/W.sum(1,keepdims=True)
    a=np.array([A(r,W) for r in rhos])
    # concavity via slopes
    s=np.diff(a)/np.diff(rhos)
    d=np.diff(s)
    m=d.max()
    if m>worst[0]: worst=(m,W.copy()); print(trial,m,W.round(4).tolist(),flush=True)
print("worst",worst[0])
