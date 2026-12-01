# Local search (SA) over "design cores": majority of m=2k+1 with promoted (k-1)-sets A
# (and their k-supersets) and demoted complements of (k-1)-sets B, then greedy edge hosting.
import numpy as np, itertools, sys, time, pickle, random
from greedyhost2 import greedy_host_fast
def core_from_design(m,Am,Bm):
    k=(m-1)//2; N=1<<m; full=N-1; f=np.ones(N)
    W=np.array([bin(x).count('1') for x in range(N)])
    t=W>=k+1
    for a in Am:
        X=np.arange(N); t|=((X&a)==a)&(W<=k)&(W>=k-1)
    for b in Bm:
        X=np.arange(N); t&=~((((full^X)&b)==b)&(W>=k+1)&(W<=k+2))
    return np.where(t,-1.0,1.0)
def score(m,Am,Bm):
    f=core_from_design(m,Am,Bm)
    if f.sum()!=0: return None,None
    cur,s,h=greedy_host_fast(f,m)
    return cur,len(h)
def run(m,iters,T0,T1,seed,A0=None,B0=None,nA=6,log=sys.stdout):
    rnd=random.Random(seed); k=(m-1)//2
    lines=[sum(1<<i for i in c) for c in itertools.combinations(range(m),k-1)]
    if A0 is None:
        while True:
            A=set(rnd.sample(lines,nA)); B=set(rnd.sample(lines,nA))
            sc,nh=score(m,A,B)
            if sc is not None: break
    else: A,B=set(A0),set(B0); sc,nh=score(m,A,B)
    cur=sc; best=(sc,set(A),set(B),nh)
    for it in range(iters):
        T=T0*(T1/T0)**(it/iters)
        A2,B2=set(A),set(B); r=rnd.random()
        X=A2 if rnd.random()<0.5 else B2
        if r<0.6: # swap one line
            X.remove(rnd.choice(sorted(X))); X.add(rnd.choice(lines))
        elif r<0.8: # add one to each
            A2.add(rnd.choice(lines)); B2.add(rnd.choice(lines))
        else:
            if len(A2)>1 and len(B2)>1:
                A2.remove(rnd.choice(sorted(A2))); B2.remove(rnd.choice(sorted(B2)))
        sc,nh=score(m,A2,B2)
        if sc is None: continue
        if sc>=cur or rnd.random()<np.exp((sc-cur)/T):
            A,B,cur=A2,B2,sc
            if cur>best[0]+1e-12:
                best=(cur,set(A),set(B),nh); print(it,'best',cur,'|A|',len(A),'|B|',len(B),'hosted',nh,flush=True,file=log)
    return best
if __name__=='__main__':
    m=int(sys.argv[1]); iters=int(sys.argv[2]); T0=float(sys.argv[3]); seed=int(sys.argv[4]); nA=int(sys.argv[5])
    best=run(m,iters,T0,T0/100,seed,nA=nA)
    print('FINAL',best[0],best[3],sorted(best[1]),sorted(best[2]))
    pickle.dump(best,open('design_m%d_s%d.pkl'%(m,seed),'wb'))
