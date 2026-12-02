# Independent re-implementation (no flint): find a circulant fitting matrix of G=C5^{v3} over F_p whose
# Fourier support is 4 punctured lines, and compute its rank by own Gaussian elimination mod p.
import itertools, numpy as np
PTS=list(itertools.product(range(5),repeat=3)); idx={v:i for i,v in enumerate(PTS)}
D=[d for d in itertools.product((0,2,3),repeat=3) if any(d)]
LINES=[]; seen=set()
for v in PTS:
    if any(v) and v not in seen:
        LINES.append(v); seen.update(tuple((a*k)%5 for a in v) for k in range(1,5))
def rank_mod(M,p):
    M=[[x%p for x in r] for r in M]; r=0; n=len(M[0])
    for c in range(n):
        piv=next((i for i in range(r,len(M)) if M[i][c]),None)
        if piv is None: continue
        M[r],M[piv]=M[piv],M[r]; inv=pow(M[r][c],p-2,p); M[r]=[(x*inv)%p for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]:
                f=M[i][c]; M[i]=[(x-f*y)%p for x,y in zip(M[i],M[r])]
        r+=1
    return r,M
def nullspace_mod(A,p):
    r,R=rank_mod(A,p); n=len(A[0]); piv=[]
    for row in R[:r]: piv.append(next(j for j,x in enumerate(row) if x))
    out=[]
    for fj in [j for j in range(n) if j not in piv]:
        v=[0]*n; v[fj]=1
        for i,pj in enumerate(piv): v[pj]=(-R[i][fj])%p
        out.append(v)
    return out
Didx=[idx[d] for d in D]
for p in (2,3,7):
    done=False
    for lines in itertools.combinations(LINES,4):
        Bm=np.array([[1 if sum(a*b for a,b in zip(xi,d))%5==t else 0 for d in PTS] for xi in lines for t in range(5)]).T
        cons=Bm[Didx].tolist()+[Bm.sum(0).tolist()]
        for v in nullspace_mod(cons,p):
            f=(Bm@np.array(v))%p
            if f[0]%p:
                M=[[int(f[idx[tuple((y[i]-x[i])%5 for i in range(3))]]) for y in PTS] for x in PTS]
                fits=all(M[i][i]%p for i in range(125)) and all(M[idx[x]][idx[y]]%p==0 for x in PTS for y in PTS if tuple((y[k]-x[k])%5 for k in range(3)) in set(D))
                print(f"F_{p}: fits={fits}, rank={rank_mod(M,p)[0]}"); done=True; break
        if done: break
