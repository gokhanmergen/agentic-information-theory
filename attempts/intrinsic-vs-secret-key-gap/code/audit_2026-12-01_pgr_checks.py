import numpy as np
from fractions import Fraction as F
rng=np.random.default_rng(20261201)
# exact rebuild of the source from latent construction
pL=lambda x,y: F(x+y,2)          # P(L=1|x,y)
pXY=lambda x,y: F(4+(x==y),18)
P={}
for x in (0,1):
  for y in (0,1):
    q=pL(x,y); w=pXY(x,y)
    P[(x,y,0)]=w*(1-q)/2; P[(x,y,1)]=w*q/2; P[(x,y,2)]=w/2
assert sum(P.values())==1
for z in range(3): print("M_%d*36 ="%z,[[P[(x,y,z)]*36 for y in (0,1)] for x in (0,1)])
# L marginal uniform, J = BSC(1/5)(L): slices rank one?
for j in (0,1):
  M=[[pXY(x,y)*((1-pL(x,y))*(F(4,5) if j==0 else F(1,5))+pL(x,y)*(F(1,5) if j==0 else F(4,5))) for y in (0,1)] for x in (0,1)]
  print("J=%d slice*18"%j,[[m*18 for m in r] for r in M],"det",M[0][0]*M[1][1]-M[0][1]*M[1][0])
# less-noisy single-letter: g(q)=h(1/5+3q/5)-h(q)/2 convex <=> p(1-p) >= (18/25) q(1-q)
qs=np.linspace(1e-9,1-1e-9,200001); p=0.2+0.6*qs
print("min of p(1-p)-(18/25)q(1-q):",(p*(1-p)-0.72*qs*(1-qs)).min())
# brute random check of I(U;J)<=I(U;Z) for random U-L
def h(t):
  t=np.clip(t,1e-300,1); s=1-t; return -(t*np.log2(t)+np.where(s>0,s*np.log2(np.clip(s,1e-300,1)),0))
worst=-1
for _ in range(20000):
  k=rng.integers(2,6); pu=rng.dirichlet(np.ones(k)); q=rng.random(k)  # P(L=1|u)
  qb=pu@q
  IUL=h(qb)-pu@h(q); IUZ=IUL/2; IUJ=h(0.2+0.6*qb)-pu@h(0.2+0.6*q)
  worst=max(worst,IUJ-IUZ)
print("max I(U;J)-I(U;Z) over 20000 random U:",worst)
# intrinsic bound: random channels, incl. near-deterministic and large alphabets
Pa=np.zeros((2,2,3))
for (x,y,z),v in P.items(): Pa[x,y,z]=float(v)
def cmi(Q):
  tot=0.0
  for k in range(Q.shape[2]):
    N=Q[:,:,k]; m=N.sum()
    if m<=0: continue
    px=N.sum(1); py=N.sum(0)
    with np.errstate(divide='ignore',invalid='ignore'):
      t=N*np.log2(N*m/np.outer(px,py))
    tot+=np.nansum(t)
  return tot
b=1/(5832*np.log(2)); mn=1
for i in range(30000):
  k=rng.integers(1,9); a=rng.choice([0.05,0.3,1,5])
  W=rng.dirichlet(np.ones(k)*a,size=3)
  mn=min(mn,cmi(Pa@W))
print("bound",b,"min CMI over 30000 random channels",mn)
# local optimization estimate of I-down with |Zbar|=3 via softmax param
from scipy.optimize import minimize
def f(th):
  t=th.reshape(3,3); t=t-t.max(1,keepdims=True); W=np.exp(t); W/=W.sum(1,keepdims=True); return cmi(Pa@W)
best=min(minimize(f,rng.normal(size=9)*3,method='Nelder-Mead',options={'maxiter':20000,'xatol':1e-10,'fatol':1e-13}).fun for _ in range(40))
print("I-down estimate (|Zbar|=3, 40 starts):",best)
