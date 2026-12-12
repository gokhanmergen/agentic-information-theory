import sys, pickle, numpy as np
from fractions import Fraction as F
from math import gcd
from scipy.optimize import linprog
# usage: randcheck.py n p facets.pkl trials seed
# Independent (HiGHS) completeness check of the facet list: minimise random objectives over the cone cut out by the
# listed facets, sliced by sum(h)=1; each optimal vertex must lie in N = cone{r_U} + cone{e_S : S not in {B,C}}.
n=int(sys.argv[1]); p=int(sys.argv[2]); rows,lin=pickle.load(open(sys.argv[3],"rb"))
trials=int(sys.argv[4]); rng=np.random.default_rng(int(sys.argv[5]))
subs=list(range(1,1<<n)); D=len(subs); full=(1<<n)-1; Bm=(1<<p)-1; Cm=full&~Bm
G=[[1.0 if (S&U) else 0.0 for S in subs] for U in subs]+[[1.0 if S==T else 0.0 for S in subs] for T in subs if T not in (Bm,Cm)]
G=np.array(G).T
H=[]
for row in rows:
    c=[F(x).limit_denominator(1000) for x in row[1:]]
    den=1
    for x in c: den=den*x.denominator//gcd(den,x.denominator)
    H.append([int(x*den) for x in c])
H=np.array(H,dtype=float)
bad=0
for t in range(trials):
    w=rng.normal(size=D)
    r=linprog(w,A_ub=-H,b_ub=np.zeros(len(H)),A_eq=np.ones((1,D)),b_eq=[1],bounds=[(None,None)]*D,method='highs')
    h=r.x
    rr=linprog(np.zeros(G.shape[1]),A_eq=G,b_eq=h,bounds=[(0,None)]*G.shape[1],method='highs')
    if rr.status!=0: bad+=1; print("vertex outside N",np.round(h,4))
print("trials",trials,"vertices outside N",bad)
