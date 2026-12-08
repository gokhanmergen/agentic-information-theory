import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1]))
def span(G):
    C=[0]
    for g in G: C=C+[c^g for c in C]
    return np.array(sorted(set(C)),dtype=np.int64)
hist={}; trials=int(sys.argv[2]); bad=0
for t in range(trials):
    n=int(rng.integers(10,13)); k=int(rng.integers(4,7))
    G=[int(rng.integers(1,1<<n)) for _ in range(k)]
    C=span(G)
    if len(C)<2**k: continue
    X=np.arange(1<<n,dtype=np.int64); Z=X[:,None]^C[None,:]
    D=np.zeros(Z.shape,dtype=np.int16)
    for j in range(n): D+=((Z>>j)&1).astype(np.int16)
    R=int(D.min(1).max())
    for i in range(n):
        m0=((C>>i)&1)==0
        if m0.all(): continue
        d0=D[:,m0].min(1); d1=D[:,~m0].min(1)
        N=int((d0+d1).max()); T=int(np.minimum(np.maximum(d0,d1),np.minimum(d0,d1)+1).max())
        key=(N-2*R,T-R); hist[key]=hist.get(key,0)+1
        if N>2*T or T!=min(R+1,(N+1)//2):
            bad+=1; print("CASE",n,k,G,i,R,N,T,flush=True)
print(hist,"bad",bad)
