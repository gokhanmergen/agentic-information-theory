import numpy as np, sys
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix, vstack, hstack, identity, coo_matrix
def h(x):
    x=np.clip(x,0,1)
    with np.errstate(divide='ignore',invalid='ignore'):
        r=-np.where(x>0,x*np.log(np.where(x>0,x,1)),0)-np.where(x<1,(1-x)*np.log(np.where(x<1,1-x,1)),0)
    return r
def a_jiang(x):
    x=np.asarray(x,float)
    out=np.where(x<=0.5,1.0,0.0)
    mid=(x>0.5)&(x<2**-0.5)
    out=np.where(mid,np.sqrt(np.clip((1-2*x**2)/(2*x*(1-x)+1e-300),0,1)),out)
    return out
def kernel(a,X,Y):
    return h(X*Y+a(X)*a(Y)*(np.minimum(X,Y)-X*Y))
def solve(N=120, use_gamma=True, psis=(), a=a_jiang):
    # grid: dense near 0,1
    t=np.linspace(0,1,N+1); x=0.5-0.5*np.cos(np.pi*t)
    X,Y=np.meshgrid(x,x,indexing='ij'); iu=np.triu_indices(N+1)
    Xs,Ys=X[iu],Y[iu]; M=len(Xs)
    K=kernel(a,Xs,Ys); H=h(Xs*Ys); R=Xs*h(Ys)+Ys*h(Xs)
    # variables: alpha, beta, gamma_0..N, lam_j
    J=len(psis); nv=2+(N+1)+J
    I=np.arange(M)
    rows=[];cols=[];vals=[]
    def G(sign):  # gamma(x)+gamma(y) term coefficients * sign
        r=np.concatenate([I,I]); c=np.concatenate([2+iu[0],2+iu[1]]); v=np.full(2*M,sign,float)
        return r,c,v
    # (M'): -2 alpha H -2(gam x + gam y) -2 sum lam psi psi <= -R
    r1=[I];c1=[np.zeros(M,int)];v1=[-2*H]
    if use_gamma:
        r,c,v=G(-2.0); r1.append(r);c1.append(c);v1.append(v)
    for j,ps in enumerate(psis):
        r1.append(I);c1.append(np.full(M,2+N+1+j));v1.append(-2*ps(Xs)*ps(Ys))
    A1=coo_matrix((np.concatenate(v1),(np.concatenate(r1),np.concatenate(c1))),shape=(M,nv))
    b1=-R
    # (K'): -beta K + gam x + gam y + sum lam psi psi <= 0
    r2=[I];c2=[np.ones(M,int)];v2=[-K]
    if use_gamma:
        r,c,v=G(1.0); r2.append(r);c2.append(c);v2.append(v)
    for j,ps in enumerate(psis):
        r2.append(I);c2.append(np.full(M,2+N+1+j));v2.append(ps(Xs)*ps(Ys))
    A2=coo_matrix((np.concatenate(v2),(np.concatenate(r2),np.concatenate(c2))),shape=(M,nv))
    A=vstack([A1,A2]).tocsr(); b=np.concatenate([b1,np.zeros(M)])
    cost=np.zeros(nv); cost[0]=1; cost[1]=1
    bounds=[(0,None),(0,None)]+[(None,None) if use_gamma else (0,0)]*(N+1)+[(0,None)]*J
    res=linprog(cost,A_ub=A,b_ub=b,bounds=bounds,method='highs')
    return res, x
if __name__=="__main__":
    for N in [60,120,240]:
        res,x=solve(N,use_gamma=False,psis=())
        print(N,"iid only (gamma=0, no psi): m=",res.fun,"c=",1-res.fun)
        res,x=solve(N,use_gamma=True)
        print(N,"additive gamma: m=",res.fun,"c=",1-res.fun, res.status)
