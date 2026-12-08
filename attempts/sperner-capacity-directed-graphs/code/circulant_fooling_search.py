# Exhaustive search over binary circulant fooling (fitting) matrices.
# For odd m <= M and every g in GF(2)[x]/(x^m-1) whose circulant has GF(2)-rank <= RMAX
# (equivalently g lies in a cyclic code whose check polynomial q | x^m-1 has deg q <= RMAX),
# test whether some cyclic shift of supp(g) contains 0 and meets its negative only in 0
# (fooling condition M_uv M_vu = 0), and report the max theta = ln(m/rank)/ln(weight).
# Usage: python3 circulant_fooling_search.py M RMAX   (run used: M=129, RMAX=13; ~2 min)

import math, sys
def pmod(a,b):
    db=b.bit_length()-1
    while a and a.bit_length()-1>=db:
        a^=b<<(a.bit_length()-1-db)
    return a
def pmul(a,b):
    r=0
    while b:
        if b&1: r^=a
        a<<=1; b>>=1
    return r
def pdiv(a,b):
    q=0; db=b.bit_length()-1
    while a and a.bit_length()-1>=db:
        s=a.bit_length()-1-db; q|=1<<s; a^=b<<s
    return q,a
def pgcd(a,b):
    while b: a,b=b,pmod(a,b)
    return a
best=[]
RMAX=int(sys.argv[2]) if len(sys.argv)>2 else 16
for m in range(3,int(sys.argv[1])+1,2):
    X=(1<<m)|1
    full=(1<<m)-1
    qs=[q for q in range(2,1<<(RMAX+1)) if pmod(X,q)==0]
    seen=set()
    bestm=None
    for q in qs:
        r=q.bit_length()-1
        h,_=pdiv(X,q)
        for a in range(1,1<<r):
            g=pmod(pmul(h,a),X) if pmul(h,a).bit_length()>m else pmul(h,a)
            if g in seen: continue
            seen.add(g)
            A=[i for i in range(m) if g>>i&1]
            w=len(A)
            if w<2: continue
            sums=set()
            for i in range(w):
                for j in range(i+1,w): sums.add((A[i]+A[j])%m)
            if not any((2*t)%m not in sums for t in A): continue
            rank=m-(pgcd(X,g).bit_length()-1)
            if rank>=m: continue
            th=math.log(m/rank)/math.log(w)
            if bestm is None or th>bestm[0]: bestm=(th,m,rank,w,g)
    if bestm: print("m=%d best theta=%.4f rank=%d weight=%d supp=%s"%(bestm[1],bestm[0],bestm[2],bestm[3],[i for i in range(m) if bestm[4]>>i&1]),flush=True)
