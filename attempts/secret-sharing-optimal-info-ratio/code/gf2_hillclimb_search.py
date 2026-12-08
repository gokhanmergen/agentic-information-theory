# GF(2) hill-climbing search for a linear scheme realizing Williamson Gamma_k (claude-opus-5-5, 2026-12-07).
# Usage: python3 gf2_hillclimb_search.py k d m r seed iters  (secret dim d, share dim m, randomness dim r).
# Cost = sum over minimal qualified sets of missing secret rank + over maximal forbidden sets of leaked rank.
# Cost 0 => valid scheme (then a full 2^(3k) check is run). See gf2_hillclimb_search.log.
import random, itertools, sys
k=int(sys.argv[1]); d=int(sys.argv[2]); m=int(sys.argv[3]); r=int(sys.argv[4]); seed=int(sys.argv[5]); iters=int(sys.argv[6])
random.seed(seed)
N=3*k  # participants: X_i=i, Y_i=k+i, h_s=2k+s
def auth(A):
    return any((A>>(2*k+s))&1 and all(((A>>(k+i))&1) or ((A>>((i+s)%k))&1) for i in range(k)) for s in range(k))
allA=range(1<<N)
Q=[A for A in allA if auth(A)]
F=[A for A in allA if not auth(A)]
minQ=[A for A in Q if all(not auth(A&~(1<<j)) for j in range(N) if A>>j&1)]
maxF=[A for A in F if all(auth(A|(1<<j)) for j in range(N) if not A>>j&1)]
print(len(minQ),len(maxF))
W=d+r  # columns; secret = first d coords
Smask=[1<<j for j in range(d)]
def rank(rows):
    basis=[]  # gf2 elimination with ints
    for v in rows:
        for b in basis:
            v=min(v,v^b)
        if v: basis.append(v)
    return len(basis)
def rank_red(rows):
    basis=[]
    for v in rows:
        for b in basis: v=min(v,v^b)
        if v: basis.append(v); basis.sort(reverse=True)
    return basis
def cost(sh):
    c=0
    for A in minQ:
        rows=[x for j in range(N) if A>>j&1 for x in sh[j]]
        ra=rank(rows); c+= rank(rows+Smask)-ra
    for A in maxF:
        rows=[x for j in range(N) if A>>j&1 for x in sh[j]]
        ra=rank(rows); c+= d-(rank(rows+Smask)-ra)
    return c
sh=[[random.getrandbits(W) for _ in range(m)] for _ in range(N)]
cur=cost(sh); best=cur
for it in range(iters):
    j=random.randrange(N); t=random.randrange(m); old=sh[j][t]
    sh[j][t]^= 1<<random.randrange(W)
    if random.random()<0.3: sh[j][t]^=1<<random.randrange(W)
    c=cost(sh)
    if c<=cur or random.random()<0.002:
        cur=c
        if c<best: best=c; print(it,best,flush=True)
        if c==0: break
    else: sh[j][t]=old
print("final",cur)
if cur==0:
    # full verification
    ok=True
    for A in allA:
        rows=[x for j in range(N) if A>>j&1 for x in sh[j]]
        diff=rank(rows+Smask)-rank(rows)
        ok&= diff==(0 if auth(A) else d)
    print("fullcheck",ok, [rank(s) for s in sh]); print(sh)
