import numpy as np
from scipy.optimize import minimize
L2=np.log(2); log3=np.log2(3)
def phi(x):
    x=np.clip(x,0,1); out=np.zeros_like(x); m=x>0; out[m]=-x[m]*np.log(x[m])/L2; return out
def grid(n):
    i,j=np.meshgrid(np.arange(n+1),np.arange(n+1),indexing='ij'); m=i+j<=n
    s0=i[m]/n; s2=j[m]/n; s1=np.clip(1-s0-s2,0,1); return s0,s1,s2
s0,s1,s2=grid(500)
Hs=phi(s0)+phi(s1)+phi(s2); hh=phi(s0)+phi(1-s0)+phi(s2)+phi(1-s2)
def Nbound(l0,l,lS):
    A=(l+(l0+lS)/2)*hh; B=-((l0+lS)/2)*hh+lS*Hs
    g=lambda e:(A+e[0]*s0+e[1]*s2).max()+(B-e[0]*s0-e[1]*s2).max()
    r=minimize(g,[0,0],method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-13,'maxiter':5000})
    r=minimize(g,r.x,method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-13,'maxiter':5000})
    return r.fun,r.x
def Dbound(l0,l,lS):
    cc=l0+2*l+lS; d=-cc*Hs+(l+lS)*hh
    g=lambda e:-((d-e[0]*s0-e[1]*s2).min()+(e[0]+e[1])/3)
    r=minimize(g,[0,0],method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-13,'maxiter':5000})
    r=minimize(g,r.x,method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-13,'maxiter':5000})
    return cc*log3-r.fun,r.x
if __name__=='__main__':
    for l0 in [0.36,0.38,0.39,0.40,0.41,0.42,0.44]:
        N,e=Nbound(l0,0,1); D,L=Dbound(l0,0,1); print(l0,N,D,N/D,e,L,flush=True)
