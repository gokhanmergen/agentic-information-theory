"""Single-set comparator inequality (SSCI) checks for the q-ary Courtade-Kumar problem.

For A in [q]^n of mass p, compares Ent(T_rho 1_A) = E phi_p(T_rho 1_A) with the comparator
G_rho(p) = ln(1-rho) + (rho+(1-rho)p) ln(1 + rho/((1-rho)p)), over ALL down-sets of [q]^n
(compression reduces SSCI to down-sets). Reports the largest gap over non-cylinders.
Usage (from repo root):  python3 attempts/courtade-kumar-qary/code/single_set_downsets.py q n
                         python3 attempts/courtade-kumar-qary/code/single_set_downsets.py check
Double precision; evidence only, not a certificate. Parameters: rho grid below; numpy RNG seed 1
for the compression sanity check.
"""
import numpy as np, itertools, sys, time
def downsets(q,n):
    """Return list of downsets of [q]^n as numpy bool arrays (index = mixed radix, coord 0 most significant? use itertools.product order)."""
    if n==1:
        return [np.array([i<k for i in range(q)]) for k in range(q+1)]
    prev=downsets(q,n-1)
    M=np.array(prev)  # m x q^{n-1}
    m=len(prev)
    # sup[i,j] = prev[i] superset of prev[j]
    sizes=M.sum(1)
    Mi=M.astype(np.int32)
    inter=Mi@Mi.T
    sup=(inter==sizes[None,:])   # |Di∩Dj|==|Dj| => Dj subset Di
    out=[]
    def rec(chain):
        if len(chain)==q:
            out.append(np.concatenate([prev[c] for c in chain])); return
        last=chain[-1]
        for j in np.nonzero(sup[last])[0]:
            rec(chain+[j])
    for i in range(m): rec([i])
    return out
# layout: x = (x_n, x_{n-1},...,) with first coordinate most significant -- consistent with kron
def kernel(q,n,rho):
    a=1-rho; W=np.full((q,q),a/q)+rho*np.eye(q); K=np.ones((1,1))
    for _ in range(n): K=np.kron(K,W)
    return K
def G(p,rho):
    a=1-rho; p=np.asarray(p,float)
    with np.errstate(divide='ignore',invalid='ignore'):
        v=p*np.log(a)+a*p*(p+rho/a)*np.log1p(rho/(a*p))
    return np.where(p>0,v,0.0)
def is_cylinder(A,q,n):
    T=A.reshape((q,)*n)
    dep=0
    for i in range(n):
        other=[j for j in range(n) if j!=i]
        # depends on coordinate i?
        if not np.all(T==np.take(T,[0],axis=i)): dep+=1
    return dep<=1
def run(q,n,rhos):
    t=time.time(); D=downsets(q,n); N=q**n
    M=np.array(D,dtype=float)
    cyl=np.array([is_cylinder(A,q,n) for A in D])
    s=M.sum(1)/N
    print(f"q={q} n={n} downsets={len(D)} noncyl={int((~cyl).sum())} enum {time.time()-t:.1f}s",flush=True)
    for rho in rhos:
        K=kernel(q,n,rho)
        best=-1e9;arg=None
        for st in range(0,len(D),20000):
            P=M[st:st+20000]@K
            p=s[st:st+20000]
            with np.errstate(divide='ignore',invalid='ignore'):
                E=np.where(P>0,P*np.log(P/np.maximum(p[:,None],1e-300)),0).mean(1)
            gap=E-G(p,rho)
            gap[cyl[st:st+20000]]=-np.inf
            i=np.argmax(gap)
            if gap[i]>best: best=gap[i];arg=st+i
        A=D[arg].reshape((q,)*n).astype(int)
        print(f"  rho={rho}: max noncyl gap={best:.3e} (rel {best/G(s[arg],rho):.3e}) mass={s[arg]*N:.0f}/{N}",flush=True)
def ent(A,K):
    p=A.mean(); P=A.reshape(-1)@K
    with np.errstate(divide='ignore',invalid='ignore'):
        return np.where(P>0,P*np.log(P/p),0).mean()
def compress(A,i):
    B=np.moveaxis(A,i,-1); s=B.sum(-1,keepdims=True)
    return np.moveaxis((np.arange(B.shape[-1])<s).astype(float),-1,i)
def compression_check(trials=3000):
    rng=np.random.default_rng(1); worst=1.0
    for _ in range(trials):
        q=int(rng.integers(2,6)); n=int(rng.integers(2,4)); rho=float(rng.uniform(0.01,0.99))
        K=kernel(q,n,rho); A=(rng.random((q,)*n)<rng.uniform(0.1,0.9)).astype(float)
        if A.sum()==0: continue
        i=int(rng.integers(n)); worst=min(worst,ent(compress(A,i),K)-ent(A,K))
    print("min change of noisy entropy under one compression:",worst)
if __name__=="__main__":
    if sys.argv[1]=="check":
        compression_check(); sys.exit()
    q,n=int(sys.argv[1]),int(sys.argv[2])
    run(q,n,[0.01,0.1,0.3,0.5,0.7,0.9,0.97,0.995])
