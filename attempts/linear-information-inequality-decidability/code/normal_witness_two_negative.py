# Usage: python3 normal_witness_two_negative.py n trials k [seed]
# For random extreme rays h of Gamma_n (random LP objectives on {h(full)=1}) and every set N of k
# nonempty subsets, test (LP) whether some normal polymatroid g = sum_U lam_U r_U (lam>=0) has
# g<=h off N and g>=h on N.  Runs reported: (4,30,2),(5,10,2),(6,2,2),(4,30,3): 0 failures.

import itertools, numpy as np, sys
from scipy.optimize import linprog
n=int(sys.argv[1]); trials=int(sys.argv[2]); k=int(sys.argv[3]) if len(sys.argv)>3 else 2
subs=list(range(1,1<<n)); idx={m:i for i,m in enumerate(subs)}; D=len(subs); full=(1<<n)-1
def vec(terms):
    v=np.zeros(D)
    for c,m in terms:
        if m: v[idx[m]]+=c
    return v
def I(a,b,c=0): return vec([(1,a|c),(1,b|c),(-1,a|b|c),(-1,c)])
elem=[vec([(1,full),(-1,full&~(1<<i))]) for i in range(n)]
for i,j in itertools.combinations(range(n),2):
    rest=[x for x in range(n) if x not in (i,j)]
    for r in range(len(rest)+1):
        for K in itertools.combinations(rest,r):
            elem.append(I(1<<i,1<<j,sum(1<<x for x in K)))
elem=np.array(elem)
R=np.array([[1.0 if (S&U) else 0.0 for S in subs] for U in subs]).T  # column U = r_U
rng=np.random.default_rng(int(sys.argv[4]) if len(sys.argv)>4 else 0)
A_eq=np.zeros((1,D)); A_eq[0,idx[full]]=1
fails=0; tested=0
for t in range(trials):
    r=linprog(rng.normal(size=D),A_ub=-elem,b_ub=np.zeros(len(elem)),A_eq=A_eq,b_eq=[1],bounds=[(0,None)]*D,method='highs')
    h=r.x
    for N in itertools.combinations(range(D),k):
        # lambda>=0: (R lam)_S <= h_S for S not in N, (R lam)_T >= h_T for T in N
        sgn=np.array([-1.0 if s in N else 1.0 for s in range(D)])
        Aub=R*sgn[:,None]; bub=h*sgn+1e-9
        rr=linprog(np.zeros(D),A_ub=Aub,b_ub=bub,bounds=[(0,None)]*D,method='highs')
        tested+=1
        if rr.status!=0:
            fails+=1
            if fails<=3: print("FAIL",[format(subs[s],'0%db'%n)[::-1] for s in N],np.round(h,4))
print("n",n,"k",k,"tested",tested,"fails",fails)
