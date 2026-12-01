"""Core+blocks class: f(x,z) on core x in {0,1}^m and tail blocks Z_j (k_j vars each).
Cell x is either constant cval[x] in {+1,-1} or hosted by group gid[x] with a function
u_x : {0,1}^{k_j} -> {+-1} (truth table, int bitmask with bit t set => value -1)."""
import numpy as np
def hadamard(m):
    Hm=np.array([[1.0]])
    for _ in range(m): Hm=np.block([[Hm,Hm],[Hm,-Hm]])
    return Hm
def phi(v):
    p=v*v; nz=p>0; out=np.zeros_like(p); out[nz]=-p[nz]*np.log2(p[nz]); return out
class Model:
    def __init__(s,m,ks):
        s.m=m; s.N=1<<m; s.Had=hadamard(m)/s.N; s.sizes=np.array([bin(i).count('1') for i in range(s.N)])
        s.ks=list(ks)
        s.cval=np.ones(s.N); s.gid=-np.ones(s.N,dtype=int); s.ftab=np.zeros(s.N,dtype=int)
    def ufour(s,k,tab):
        v=np.array([1-2*((tab>>t)&1) for t in range(1<<k)],float)
        c=np.array([sum(v[t]*(-1)**bin(t&T).count('1') for t in range(1<<k)) for T in range(1<<k)])/(1<<k)
        return c
    def evaluate(s):
        M=np.where(s.gid<0,s.cval,0.0)
        vecs={}
        for x in np.nonzero(s.gid>=0)[0]:
            j=s.gid[x]; k=s.ks[j]; c=s.ufour(k,s.ftab[x]); M[x]=c[0]
            for T in range(1,1<<k):
                vecs.setdefault((j,T),np.zeros(s.N))[x]=c[T]
        Mh=s.Had@M; H=phi(Mh).sum(); I=(s.sizes*Mh*Mh).sum(); mean=Mh[0]
        for (j,T),v in vecs.items():
            vh=s.Had@v; H+=phi(vh).sum(); I+=((s.sizes+bin(T).count('1'))*vh*vh).sum()
        return H,I,mean
    def to_truth(s):
        """explicit truth table on n=m+sum k vars; core bits low, block j bits after."""
        offs=np.cumsum([0]+s.ks); n=s.m+offs[-1]; Nn=1<<n; X=np.arange(Nn)
        x=X&(s.N-1); f=s.cval[x].copy()
        for j,k in enumerate(s.ks):
            z=(X>>(s.m+offs[j]))&((1<<k)-1); sel=s.gid[x]==j
            f[sel]=1-2*((s.ftab[x[sel]]>>z[sel])&1)
        return f.astype(int),n
