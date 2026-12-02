#!/usr/bin/env python3
"""Shannon n-th derived-channel inner bound for the BMC Y = X1 X2 (float optimiser, exact gradient).

Block of n channel uses; user i uses a behavioural policy p_i[off[t] + h] = P(X_i,t = 1 | h),
h = base-3 index of its in-block local observations o_s (0: x_s=0, 1: x_s=1,y_s=0, 2: x_s=1,y_s=1),
off[t] = (3^t-1)/2.  val_grad returns R1 = (1/n) sum_t E[X2_t h(P(X1_t=1 | X2^{t-1},Y^{t-1}))]
= (1/n) I(S1;Y^n|S2), R2 likewise, and the gradient of R1+R2 (reverse mode over the history tree).
Policies are parametrised by logits and optimised with L-BFGS-B from random starts.
Usage: derived_channel_opt.py n seed nstarts {sym|asym}; saves best_n{n}_{mode}_s{seed}.npy (logits).
"""
import numpy as np, sys, time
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
# pair code c = 2*x1+x2 ; local obs
X1=np.array([0,0,1,1]); X2=np.array([0,1,0,1])
O1=np.array([0,0,1,2]); O2=np.array([0,1,0,2])
def term(prob,hh,pp,qq,nc):
    D=np.bincount(hh,weights=prob,minlength=nc); N=np.bincount(hh,weights=prob*pp,minlength=nc)
    A=np.where(D>0,N/np.maximum(D,1e-300),0.5)
    T=np.sum(prob*qq*hb(A)[hh])
    Ah=A[hh]
    g_prob=qq*(hb(Ah)+dhb(Ah)*(pp-Ah)); g_pp=prob*qq*dhb(Ah); g_qq=prob*hb(Ah)
    return T,g_prob,g_pp,g_qq
def val_grad(n,p1,p2,want_grad=True):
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
    if not want_grad: return R1/n,R2/n
    g1=np.zeros_like(p1); g2=np.zeros_like(p2)  # gradient of (R1+R2)
    gnext=None
    for j in range(n-1,-1,-1):
        prob,h1,h2=probs[j],H1[j],H2[j]; a=p1[off[j]+h1]; b=p2[off[j]+h2]
        (T1,T2)=terms[j]
        gp=T1[1]+T2[1]; ga=T1[2]+T2[3]; gb=T1[3]+T2[2]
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
if __name__=="__main__":
    n=int(sys.argv[1]); seed=int(sys.argv[2]); nst=int(sys.argv[3]); mode=sys.argv[4]
    N=offsets(n)[-1]; rng=np.random.default_rng(seed)
    sig=lambda z:1/(1+np.exp(-z))
    def f(z):
        if mode=='sym': p=sig(z); q=p
        else: p=sig(z[:N]); q=sig(z[N:])
        R1,R2,g1,g2=val_grad(n,p,q)
        if mode=='sym': g=(g1+g2)*p*(1-p)
        else: g=np.concatenate([g1*p*(1-p),g2*q*(1-q)])
        return -(R1+R2)/2, -g/2
    dim=N if mode=='sym' else 2*N
    # grad check
    z=rng.normal(0,1,dim); v,g=f(z); e=1e-6; i=rng.integers(dim); z2=z.copy(); z2[i]+=e
    print('gradcheck',g[i],(f(z2)[0]-v)/e)
    best=None; t0=time.time()
    for s in range(nst):
        r=minimize(f,rng.normal(0.8,2.0,dim),jac=True,method='L-BFGS-B',options={'maxiter':20000,'maxfun':40000})
        if best is None or r.fun<best.fun: best=r
        print(s,-r.fun,round(time.time()-t0,1),flush=True)
    print('best',-best.fun)
    np.save(f'best_n{n}_{mode}_s{seed}.npy',best.x)
