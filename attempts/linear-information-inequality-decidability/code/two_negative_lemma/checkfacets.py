import itertools, sys, pickle, numpy as np, sympy
from fractions import Fraction as F
from scipy.optimize import linprog, nnls
# usage: checkfacets.py n p facets.pkl
n=int(sys.argv[1]); p=int(sys.argv[2]); rows,lin=pickle.load(open(sys.argv[3],"rb"))
subs=list(range(1,1<<n)); D=len(subs); idx={m:i for i,m in enumerate(subs)}; full=(1<<n)-1
Bm=(1<<p)-1; Cm=full&~Bm
gens=[[1 if (S&U) else 0 for S in subs] for U in subs]
gens+=[[1 if S==T else 0 for S in subs] for T in subs if T not in (Bm,Cm)]
def vec(terms):
    v=[0]*D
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
E=np.array(elem,dtype=float).T
bad=0; nonsh=0
for k,row in enumerate(rows):
    assert row[0]==0
    c=[F(x).limit_denominator(1000) for x in row[1:]]
    den=1
    for x in c: den=den*x.denominator//np.gcd(den,x.denominator)
    c=[int(x*den) for x in c]
    vals=[sum(ci*gi for ci,gi in zip(c,g)) for g in gens]
    if min(vals)<0: bad+=1; print("facet",k,"not valid on N"); continue
    tight=[g for g,v in zip(gens,vals) if v==0]
    if sympy.Matrix(tight).rank()!=D-1: bad+=1; print("facet",k,"not a facet"); continue
    # Shannon certificate: c = E mu, mu>=0 ; solve LP then exact-verify on support
    r=linprog(np.zeros(E.shape[1]),A_eq=E,b_eq=np.array(c,dtype=float),bounds=[(0,None)]*E.shape[1],method='highs')
    if r.status!=0: nonsh+=1; print("NON-SHANNON facet",k,c); continue
    supp=[j for j in range(E.shape[1]) if r.x[j]>1e-9]
    Ms=sympy.Matrix([[elem[j][s] for j in supp] for s in range(D)])
    sol=None
    mu=[F(r.x[j]).limit_denominator(10**6) for j in supp]
    if all(sum(mu[t]*elem[supp[t]][s] for t in range(len(supp)))==c[s] for s in range(D)) and min(mu)>=0:
        sol=mu
    else:
        # exact solve on support via least-norm basic solution
        Mr=Ms; sol_s=Mr.gauss_jordan_solve(sympy.Matrix(c))[0]
        free=sol_s.free_symbols
        sol_s=sol_s.subs({f:0 for f in free})
        if all(x>=0 for x in sol_s): sol=list(sol_s)
    if sol is None: bad+=1; print("facet",k,"certificate not exact")
print("n",n,"p",p,"facets",len(rows),"bad",bad,"non-shannon",nonsh)
