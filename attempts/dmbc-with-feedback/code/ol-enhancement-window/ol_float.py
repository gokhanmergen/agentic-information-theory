"""Floating-point (NON-certified) evaluation of the enhancement outer bound; used only to
choose the multipliers mu that cert_ol_window.py then certifies. Usage: python ol_float.py
"""
import numpy as np
from scipy.optimize import minimize_scalar
def eta(t): t=np.asarray(t,float); return np.where(t>0,-t*np.log2(np.where(t>0,t,1)),0.0)
def bsc_sym(p):
    # rows x: distribution over Y'=(y1,y2) (4) and Y2 (2)
    Wp=np.array([[ (1-p)**2,(1-p)*p,p*(1-p),p*p],[p*p,p*(1-p),(1-p)*p,(1-p)**2]])
    W2=np.array([[1-p,p],[p,1-p]]); return Wp,W2
def bec_sym(e):
    # Y'=(y1,y2) collapse: both erased (e^2) -> 'E', else x
    Wp=np.array([[1-e*e,0,e*e],[0,1-e*e,e*e]]); W2=np.array([[1-e,0,e],[0,1-e,e]]); return Wp,W2
def H(q,W): return eta((1-q)*W[0]+q*W[1]).sum(-1)
def T(mu,Wp,W2,N=4001):
    qs=np.linspace(0,1,N)
    Hc=np.array([eta(W[0]).sum() for W in [Wp]])  # cond entropies symmetric
    g=mu*(np.array([H(q,Wp) for q in qs])-eta(Wp[0]).sum()) - np.array([H(q,W2) for q in qs])
    # upper concave envelope
    hull=[]
    for i in range(N):
        while len(hull)>=2:
            i1,i2=hull[-2],hull[-1]
            if (g[i2]-g[i1])*(qs[i]-qs[i1]) <= (g[i]-g[i1])*(qs[i2]-qs[i1]): hull.pop()
            else: break
        hull.append(i)
    env=np.interp(qs,qs[hull],g[hull])
    return np.max(np.array([H(q,W2) for q in qs])+env)
for name,mk,ps in [("bsc",bsc_sym,[0.01,0.05,0.1,0.2,0.3,0.4]),("bec",bec_sym,[0.2,0.5,0.8])]:
    for p in ps:
        Wp,W2=mk(p)
        f=lambda mu: T(mu,Wp,W2,1001)/(1+mu)
        r=minimize_scalar(f,bounds=(0.0,5),method='bounded',options={'xatol':1e-6})
        mu=r.x; U=2*T(mu,Wp,W2)/(1+mu)
        coop=H(0.5,Wp)-eta(Wp[0]).sum()
        if name=="bsc":
            h=lambda x:-x*np.log2(x)-(1-x)*np.log2(1-x); lo=1-h(p); ref=None
        else: lo=1-p; ref=2*(1-p*p)/(2+p)
        print(name,p,"mu=%.4f OLsum=%.6f coop=%.6f NFsum=%.6f"%(mu,U,coop,lo), "" if ref is None else "GT=%.6f"%ref)
