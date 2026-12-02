import numpy as np
from scipy.optimize import minimize
from dual_search import Nbound
q=1/8
h=lambda t:-(t*np.log2(t)+(1-t)*np.log2(1-t))
HC=h(q);HU=HC+(1-q);HUV=HC+2*(1-q)
def ub(m):
    m0,m=abs(m[0]),abs(m[1])
    N,e=Nbound(m0,m,1.0); return N/(m0*HC+2*m*HU+HUV)
best=None
for st in [[0.2,0.1],[0.5,0.3],[0.1,0.5],[1,0.2]]:
    r=minimize(ub,st,method='Nelder-Mead',options={'xatol':1e-5,'fatol':1e-8})
    print(st,r.x,r.fun,flush=True)
