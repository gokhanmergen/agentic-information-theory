import itertools, sys
n=int(sys.argv[1])  # usage: python3 xor_eve_linear_code_search.py n   (n<=3; exhaustive over subspace pairs U<=V of GF(2)^(2n))
D=2*n
# coordinates: bit i = X1_i, bit n+i = X2_i
def views(i):
    return {'a':1<<i,'b':1<<(n+i),'c':(1<<i)|(1<<(n+i))}
def par(x): return bin(x).count('1')&1
# enumerate subspaces as sorted tuple of basis? use frozenset of elements via closure
subs={}
def span(vecs):
    S={0}
    for v in vecs:
        S|={s^v for s in S}
    return frozenset(S)
# BFS
from collections import deque
start=frozenset({0})
seen={start}
dq=deque([start])
while dq:
    S=dq.popleft()
    for v in range(1,1<<D):
        if v in S: continue
        T=frozenset(S|{s^v for s in S})
        if T not in seen:
            seen.add(T); dq.append(T)
subsL=list(seen)
print("subspaces",len(subsL),file=sys.stderr)
patterns=list(itertools.product('abc',repeat=n))
def imgdim(S,funcs):
    imgs=set()
    for v in S:
        imgs.add(tuple(par(v&f) for f in funcs))
    return len(imgs).bit_length()-1
F1=[1<<i for i in range(n)]; F2=[1<<(n+i) for i in range(n)]
info={}
for S in subsL:
    r1=imgdim(S,F1); r2=imgdim(S,F2)
    re=[imgdim(S,[views(i)[pt[i]] for i in range(n)]) for pt in patterns]
    info[S]=(r1,r2,re)
# pattern -> (#ab, #c) ; Eve prob symmetric p for a,b
pats=[(sum(1 for t in pt if t!='c'), sum(1 for t in pt if t=='c'), pt.count('a'),pt.count('b')) for pt in patterns]
ps=[i/40 for i in range(0,21)]
best={p:(-1,None) for p in ps}
idx={S:i for i,S in enumerate(subsL)}
for V in subsL:
    rV=info[V]
    for U in subsL:
        if len(U)>len(V) or not U<=V: continue
        rU=info[U]
        I1=rV[0]-rU[0]; I2=rV[1]-rU[1]
        if min(I1,I2)<=0: continue
        d=[rV[2][k]-rU[2][k] for k in range(len(patterns))]
        for p in ps:
            leak=sum(d[k]*(p**(pats[k][2]+pats[k][3]))*((1-2*p)**pats[k][1]) for k in range(len(patterns)))
            val=(min(I1,I2)-leak)/n
            if val>best[p][0]+1e-12: best[p]=(val,(sorted(V),sorted(U)))
for p in ps:
    print(f"p={p:.3f} best={best[p][0]:.4f} conj={max(0.5,1-2*p):.4f}", best[p][1] if best[p][0]>max(0.5,1-2*p)+1e-9 else "")
