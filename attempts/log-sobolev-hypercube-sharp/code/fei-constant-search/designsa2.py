# Design SA with packing constraint: lines within A (and within B) pairwise meet in <= k-3 points,
# so |A|=|B| guarantees balance. Moves: replace a line by a compatible one; grow/shrink both.
import numpy as np, itertools, sys, random, pickle
from designsa import score
def compatible(x,S,lim):
    return all(bin(x&y).count('1')<=lim for y in S if y!=x)
def run(m,iters,T0,seed,size,log=sys.stdout):
    rnd=random.Random(seed); k=(m-1)//2; lim=k-3
    lines=[sum(1<<i for i in c) for c in itertools.combinations(range(m),k-1)]
    def randpack(n):
        for _ in range(1000):
            S=set(); L=lines[:]; rnd.shuffle(L)
            for x in L:
                if len(S)>=n: break
                if compatible(x,S,lim): S.add(x)
            if len(S)==n: return S
        return None
    A=randpack(size); B=randpack(size); sc,nh=score(m,A,B)
    cur=sc; best=(sc,set(A),set(B),nh)
    for it in range(iters):
        T=T0*(0.01)**(it/iters)
        A2,B2=set(A),set(B); r=rnd.random()
        if r<0.8:
            X=A2 if rnd.random()<0.5 else B2
            X.remove(rnd.choice(sorted(X)))
            opts=[x for x in lines if x not in X and compatible(x,X,lim)]
            if not opts: continue
            X.add(rnd.choice(opts))
        elif r<0.9:
            oa=[x for x in lines if x not in A2 and compatible(x,A2,lim)]; ob=[x for x in lines if x not in B2 and compatible(x,B2,lim)]
            if not oa or not ob: continue
            A2.add(rnd.choice(oa)); B2.add(rnd.choice(ob))
        else:
            if len(A2)<=1: continue
            A2.remove(rnd.choice(sorted(A2))); B2.remove(rnd.choice(sorted(B2)))
        sc,nh=score(m,A2,B2)
        if sc is None: continue
        if sc>=cur or rnd.random()<np.exp((sc-cur)/T):
            A,B,cur=A2,B2,sc
            if cur>best[0]+1e-12:
                best=(cur,set(A),set(B),nh); print(it,'best',cur,'|A|',len(A),'hosted',nh,flush=True,file=log)
    return best
if __name__=='__main__':
    m=int(sys.argv[1]); iters=int(sys.argv[2]); T0=float(sys.argv[3]); seed=int(sys.argv[4]); size=int(sys.argv[5])
    best=run(m,iters,T0,seed,size)
    print('FINAL',best[0],best[3],sorted(best[1]),sorted(best[2]))
    pickle.dump(best,open('design2_m%d_s%d.pkl'%(m,seed),'wb'))
