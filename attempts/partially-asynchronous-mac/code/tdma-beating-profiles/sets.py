import numpy as np, itertools, sys
def run(n,d):
    best=-10; arg=None
    for m in range(1,n//2+1+1):
        if m>n: break
        sets=[sum(1<<i for i in c) for c in itertools.combinations(range(n),m)]
        S=np.array(sets,dtype=np.int64)
        mask=(1<<n)-1
        def rot(x,k):
            k%=n; return ((x<<k)|(x>>(n-k)))&mask
        # canonical T under rotation: min over rotations
        canon=set()
        for t in sets:
            canon.add(min(rot(t,k) for k in range(n)))
        for t in canon:
            mx=np.zeros(len(S),dtype=np.int64)
            for dl in range(-d,d+1):
                rt=rot(t,dl)
                ov=np.array([bin(x).count("1") for x in (S & rt)]) if False else np.bitwise_count((S & rt).astype(np.uint64)).astype(np.int64)
                mx=np.maximum(mx,ov)
            v=m-mx.min()
            if v>best: best=v; arg=(m,t,int(S[mx.argmin()]))
    return best,arg
for n in range(8,int(sys.argv[1])+1):
    for d in range(1,n//4+1):
        b,arg=run(n,d)
        flag = "" if b<=n/2-d+1e-9 else "  <-- beats TDMA"
        print(n,d,"best n*V",b,"TDMA n/2-d",n/2-d,flag,arg if flag else "")
