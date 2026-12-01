"""Grid dual LP: min K s.t. |a+rho b|+|rho a+b|-a^2-b^2 + f1(a) b + f2(b) a <= K on a grid (certificate shape for kappa)."""
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
def solve(rho,N=121,M=1.5):
    x=np.linspace(-M,M,N)
    A=lil_matrix((N*N,2*N+1)); ub=np.zeros(N*N)
    r=0
    for i,a in enumerate(x):
        for j,b in enumerate(x):
            g=abs(a+rho*b)+abs(rho*a+b)-a*a-b*b
            A[r,i]=b; A[r,N+j]=a; A[r,2*N]=-1; ub[r]=-g; r+=1
    c=np.zeros(2*N+1); c[-1]=1
    res=linprog(c,A_ub=A.tocsr(),b_ub=ub,bounds=[(None,None)]*(2*N)+[(None,None)],method='highs')
    return res.fun, x, res.x
for rho in [0.1,0.2,0.25,0.3,0.35,0.4,0.414,0.45,0.6,0.8]:
    v,x,sol=solve(rho)
    print(rho, v, max((1+rho)**2/4,0.5))
