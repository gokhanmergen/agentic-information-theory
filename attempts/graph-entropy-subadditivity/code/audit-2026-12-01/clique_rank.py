# Independent check of Claim 3's rank step: 10-cliques of G=C5^{v3} (adjacent iff some coord diff is +-1),
# incidence matrix rank 125 over F_7 -> "all 10-cliques have weight 8" forces w = 0.8 uniformly.
import itertools, random
V=list(itertools.product(range(5),repeat=3)); idx={v:i for i,v in enumerate(V)}
def adj(a,b): return a!=b and any((x-y)%5 in (1,4) for x,y in zip(a,b))
random.seed(1)
cl=set()
def extend(S,cands):
    if len(S)==10: cl.add(frozenset(S)); return True
    random.shuffle(cands)
    for i,v in enumerate(cands[:6]):
        if extend(S+[v],[w for w in cands if w!=v and adj(v,w)]): return True
    return False
for _ in range(400):
    v0=random.choice(V); extend([v0],[w for w in V if adj(v0,w)])
print("distinct 10-cliques found:",len(cl), "omega check: all size 10, verified cliques:",all(all(adj(a,b) for a,b in itertools.combinations(K,2)) for K in cl))
rows=[[1 if v in K else 0 for v in V] for K in cl]
p=7; M=[r[:] for r in rows]; rank=0; col=0
ncol=125
for c in range(ncol):
    piv=next((i for i in range(rank,len(M)) if M[i][c]%p),None)
    if piv is None: continue
    M[rank],M[piv]=M[piv],M[rank]; inv=pow(M[rank][c],p-2,p)
    M[rank]=[(x*inv)%p for x in M[rank]]
    for i in range(len(M)):
        if i!=rank and M[i][c]%p:
            f=M[i][c]; M[i]=[(x-f*y)%p for x,y in zip(M[i],M[rank])]
    rank+=1
print("rank over F_7 of incidence matrix:",rank)
