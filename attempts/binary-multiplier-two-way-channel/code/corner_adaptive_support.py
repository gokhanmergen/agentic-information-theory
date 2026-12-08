#!/usr/bin/env python3
"""Corner test of adaptive (Shannon derived-channel) strategies on the BMC.

For a slope kappa (large: near the corner R2 ~ 1) compute support-function values
  V(kappa) = sup (R1 + kappa*R2)
for (i)  independent one-letter inputs  (Shannon inner bound; time sharing does not change sup),
     V_in = max_{a,b} b h(a) + kappa a h(b);
(ii) n-step derived-channel (behavioural Shannon strategy) schemes, exact rates
     R1 = (1/n) sum_t E[X2_t h(P(X1_t=1|X2^{t-1},Y^{t-1}))], R2 likewise (achievable, see
     2026-12-01 attempt Claim 3), maximised with L-BFGS-B from the iid optimum + random perturbations;
(iii) the Hekstra-Willems parallel-channel outer region (problem-file closed form),
     V_HW = sup_{w,alpha,beta} min(r1,O1) + kappa*min(r2,O2), |U|<=3, SLSQP multistart.
Prints the gaps V_n - V_in and V_HW - V_in together with d* = argmax-point reverse deficit.
Usage: corner_adaptive_support.py nmax nstarts seed kappa1 kappa2 ...
"""
import numpy as np, sys
from scipy.optimize import minimize
LN2=np.log(2)
def hb(x):
    x=np.clip(x,1e-300,1-1e-16); return -(x*np.log2(x)+(1-x)*np.log2(1-x))
def dhb(x):
    x=np.clip(x,1e-15,1-1e-15); return np.log2((1-x)/x)
def offsets(n):
    off=[0]
    for j in range(n): off.append(off[-1]+3**j)
    return off
X1=np.array([0,0,1,1]); X2=np.array([0,1,0,1])
O1=np.array([0,0,1,2]); O2=np.array([0,1,0,2])
def term(prob,hh,pp,qq,nc):
    D=np.bincount(hh,weights=prob,minlength=nc); N=np.bincount(hh,weights=prob*pp,minlength=nc)
    A=np.where(D>0,N/np.maximum(D,1e-300),0.5)
    T=np.sum(prob*qq*hb(A)[hh]); Ah=A[hh]
    return T,qq*(hb(Ah)+dhb(Ah)*(pp-Ah)),prob*qq*dhb(Ah),prob*hb(Ah)
def val_grad(n,p1,p2,w1,w2):
    """returns R1,R2 and gradient of w1*R1+w2*R2 wrt p1,p2"""
    off=offsets(n)
    probs=[np.array([1.0])]; H1=[np.array([0])]; H2=[np.array([0])]
    for j in range(n-1):
        prob,h1,h2=probs[-1],H1[-1],H2[-1]
        a=p1[off[j]+h1]; b=p2[off[j]+h2]
        fa=np.where(X1[None,:]==1,a[:,None],1-a[:,None]); fb=np.where(X2[None,:]==1,b[:,None],1-b[:,None])
        probs.append((prob[:,None]*fa*fb).ravel()); H1.append((3*h1[:,None]+O1[None,:]).ravel()); H2.append((3*h2[:,None]+O2[None,:]).ravel())
    R1=R2=0.0; terms=[]
    for j in range(n):
        prob,h1,h2=probs[j],H1[j],H2[j]; a=p1[off[j]+h1]; b=p2[off[j]+h2]
        T1=term(prob,h2,a,b,3**j); T2=term(prob,h1,b,a,3**j)
        R1+=T1[0]; R2+=T2[0]; terms.append((T1,T2))
    g1=np.zeros_like(p1); g2=np.zeros_like(p2); gnext=None
    for j in range(n-1,-1,-1):
        prob,h1,h2=probs[j],H1[j],H2[j]; a=p1[off[j]+h1]; b=p2[off[j]+h2]
        (T1,T2)=terms[j]
        gp=w1*T1[1]+w2*T2[1]; ga=w1*T1[2]+w2*T2[3]; gb=w1*T1[3]+w2*T2[2]
        if gnext is not None:
            G=gnext.reshape(-1,4)
            fa=np.where(X1[None,:]==1,a[:,None],1-a[:,None]); fb=np.where(X2[None,:]==1,b[:,None],1-b[:,None])
            gp=gp+np.sum(G*fa*fb,1)
            sa=np.where(X1==1,1.0,-1.0); sb=np.where(X2==1,1.0,-1.0)
            ga=ga+np.sum(G*prob[:,None]*sa[None,:]*fb,1); gb=gb+np.sum(G*prob[:,None]*fa*sb[None,:],1)
        g1[off[j]:off[j+1]]+=np.bincount(h1,weights=ga,minlength=3**j)
        g2[off[j]:off[j+1]]+=np.bincount(h2,weights=gb,minlength=3**j)
        gnext=gp
    return R1/n,R2/n,g1/n,g2/n
def iid_opt(k):
    f=lambda z: -(z[1]*hb(z[0])+k*z[0]*hb(z[1]))
    best=None
    for a0 in [0.9,0.99,0.999,0.9999]:
        r=minimize(f,[a0,0.5],method='L-BFGS-B',bounds=[(1e-12,1-1e-12)]*2,options={'ftol':1e-15,'gtol':1e-13})
        if best is None or r.fun<best.fun: best=r
    a,b=best.x; return -best.fun,a,b
def derived_opt(n,k,a,b,nst,rng):
    N=offsets(n)[-1]; sig=lambda z:1/(1+np.exp(-z)); lg=lambda p:np.log(p/(1-p))
    def f(z):
        p=sig(z[:N]); q=sig(z[N:])
        R1,R2,g1,g2=val_grad(n,p,q,1.0,k)
        return -(R1+k*R2), -np.concatenate([g1*p*(1-p),g2*q*(1-q)])
    z0=np.concatenate([np.full(N,lg(a)),np.full(N,lg(b))])
    best=None
    for s in range(nst):
        z=z0+(0 if s==0 else rng.normal(0,[0.5,1.0,2.0][s%3],2*N))
        r=minimize(f,z,jac=True,method='L-BFGS-B',options={'maxiter':20000,'maxfun':40000,'ftol':1e-16,'gtol':1e-12})
        if best is None or r.fun<best.fun: best=r
    p=sig(best.x[:N]); q=sig(best.x[N:]); R1,R2,_,_=val_grad(n,p,q,1,k)
    return R1+k*R2,R1,R2,p,q
def hw_terms(x,K):
    w=np.abs(x[:K]); w=w/w.sum(); al=np.clip(x[K:2*K],1e-12,1-1e-12); be=np.clip(x[2*K:],1e-12,1-1e-12)
    D=(1-al)*be+al*(1-be); p=al*(1-be)/D
    r1=np.sum(w*(be*hb(al)+(1-be)*(hb((1-al)*(1-p))-(1-al)*hb(p))))
    r2=np.sum(w*(al*hb(be)+(1-al)*(hb((1-be)*p)-(1-be)*hb(p))))
    P1=np.sum(w*al); P2=np.sum(w*be); P11=np.sum(w*al*be)
    return r1,P2*hb(P11/P2),r2,P1*hb(P11/P1)
def hw_opt(k,a,b,nst,rng,K=3):
    # epigraph: max s1 + k s2 s.t. s1<=r1,O1 ; s2<=r2,O2
    def obj(y): return -(y[-2]+k*y[-1])
    def cons(y):
        r1,O1,r2,O2=hw_terms(y[:-2],K); return np.array([r1-y[-2],O1-y[-2],r2-y[-1],O2-y[-1]])
    bnds=[(1e-6,1)]*K+[(1e-9,1-1e-9)]*(2*K)+[(0,1),(0,1)]
    best=None
    for s in range(nst):
        w=rng.dirichlet(np.ones(K)); al=np.clip(a+rng.normal(0,0.05+0.3*(s%2),K),0.01,0.99999)
        be=np.clip(b+rng.normal(0,0.3,K),0.01,0.999999)
        if s==0: al[:]=a; be[:]=b
        if s%4==3: be[0]=1-1e-6; al[0]=1-np.sqrt(1-a)
        r1,O1,r2,O2=hw_terms(np.concatenate([w,al,be]),K)
        y0=np.concatenate([w,al,be,[min(r1,O1)-1e-6,min(r2,O2)-1e-6]])
        r=minimize(obj,y0,constraints=[{'type':'ineq','fun':cons}],bounds=bnds,method='SLSQP',options={'maxiter':2000,'ftol':1e-15})
        if not r.success and r.status not in (8,9): pass
        if np.all(cons(r.x)>-1e-10) and (best is None or r.fun<best.fun): best=r
    r1,O1,r2,O2=hw_terms(best.x[:-2],K)
    return min(r1,O1)+k*min(r2,O2),min(r1,O1),min(r2,O2)
if __name__=="__main__":
    nmax=int(sys.argv[1]); nst=int(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3]))
    for k in map(float,sys.argv[4:]):
        Vin,a,b=iid_opt(k); d=1-a*hb(b)
        print(f"kappa={k}: iid V={Vin:.12f} a={a:.6g} b={b:.6g} reverse deficit d={d:.4g}  d^1.5={d**1.5:.3g}  d^2log2(1/d)={d*d*np.log2(1/d):.3g}",flush=True)
        Vh,s1,s2=hw_opt(k,a,b,4*nst,rng)
        print(f"   HW  : V-Vin={Vh-Vin:.3e}  (R1,R2)=({s1:.8f},{s2:.8f})",flush=True)
        for n in range(2,nmax+1):
            V,R1,R2,p,q=derived_opt(n,k,a,b,nst,rng)
            print(f"   n={n}: V-Vin={V-Vin:.3e}  (R1,R2)=({R1:.8f},{R2:.8f})",flush=True)
