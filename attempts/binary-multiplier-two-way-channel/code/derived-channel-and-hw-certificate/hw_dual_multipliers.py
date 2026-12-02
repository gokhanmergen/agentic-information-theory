#!/usr/bin/env python3
"""Float optimisation of the Lagrange multipliers (lam, t0) of the HW dual (see
hw_dual_certificate_upper.py for the definition of g).  Not rigorous; only used to pick
the rational multipliers passed to the certificate.  Usage: hw_dual_multipliers.py"""
import numpy as np
from scipy.optimize import minimize
def h(x):
    x=np.clip(x,1e-300,1-1e-16); return -(x*np.log2(x)+(1-x)*np.log2(1-x))
def g(a,b,lam,t0):
    D=(1-a)*b+a*(1-b); p=np.where(D>0,a*(1-b)/np.maximum(D,1e-300),0)
    r1=b*h(a)+(1-b)*(h((1-a)*(1-p))-(1-a)*h(p))
    r2=a*h(b)+(1-a)*(h((1-b)*p)-(1-b)*h(p))
    c1=-np.log2(1-t0); c2=np.log2((1-t0)/t0)
    return lam/2*(r1+r2)+(1-lam)/2*(c1*(a+b)+2*c2*a*b)
G=np.linspace(0,1,801); A,B=np.meshgrid(G,G,indexing='ij')
def Dval(x):
    lam,t0=x
    v=g(A,B,lam,t0); i=np.unravel_index(np.argmax(v),v.shape)
    best=v[i]
    # refine around top few local candidates
    flat=np.argsort(v.ravel())[-40:]
    for f in flat:
        a0,b0=A.ravel()[f],B.ravel()[f]
        r=minimize(lambda z:-g(np.clip(z[0],0,1),np.clip(z[1],0,1),lam,t0),[a0,b0],method='Nelder-Mead',options={'xatol':1e-12,'fatol':1e-15})
        best=max(best,-r.fun)
    return best
r=minimize(Dval,[0.2906,0.6635],method='Nelder-Mead',options={'xatol':1e-9,'fatol':1e-13})
print(r.x, r.fun)
lam,t0=r.x
v=g(A,B,lam,t0); idx=np.argsort(v.ravel())[-5:]
print([(A.ravel()[i],B.ravel()[i],v.ravel()[i]) for i in idx])
