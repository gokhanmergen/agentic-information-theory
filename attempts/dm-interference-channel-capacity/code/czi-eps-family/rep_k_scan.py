"""Dead-end check 1 (NXY channel, eps = 1/2, lambda = 2): k-letter TIN with X1 restricted to the
repetition code {0^k, 1^k} and X2 arbitrary on {0,1}^k, for k = 2..8.  Value
(1/k)[2 I(X1^k;Y1^k) + H(X2^k)]; L-BFGS on softmax parameters, seed = k, 1 structured + 8 random
starts.  Result (2026-12-01): k = 3 (1.1102046) is the best; longer repetition codes are worse.
Needs numpy + scipy.  Usage: python rep_k_scan.py KMIN KMAX
"""
import numpy as np, sys, time
from scipy.optimize import minimize
# T in {0^k,1^k} w.p. (a,1-a). Y|T=1^k: Y=S exactly. Y|T=0^k: Y = S AND N, N uniform.
def Hs(p):
    p=p[p>1e-300]; return float(-(p*np.log2(p)).sum())
def setup(k):
    n=2**k
    # M0[s,y] = P(Y=y|S=s,T=0^k): y subset of s, prob 2^-|s|
    pc=np.array([bin(s).count('1') for s in range(n)])
    M0=np.zeros((n,n))
    for s in range(n):
        for y in range(n):
            if y & ~s == 0: M0[s,y]=2.0**(-pc[s])
    return M0
def val(a,ps,M0,k):
    y1=ps; y0=ps@M0
    py=a*y0+(1-a)*y1
    I=Hs(py)-a*Hs(y0)-(1-a)*Hs(y1)
    return (2*I+Hs(ps))/k, I/k, Hs(ps)/k
def sm(v): v=v-v.max(); e=np.exp(v); return e/e.sum()
for k in range(int(sys.argv[1]),int(sys.argv[2])+1):
    n=2**k; M0=setup(k); rng=np.random.default_rng(k); best=(-1,)
    t0=time.time()
    # structured init: iid q=0.43 with 0^k removed
    q=0.43; pc=np.array([bin(s).count('1') for s in range(n)])
    base=q**(k-pc)*(1-q)**pc; base[0]=1e-6; base/=base.sum()
    inits=[np.concatenate([[0.0],np.log(base)])]+[rng.normal(size=n+1) for _ in range(8)]
    for z0 in inits:
        f=lambda z: -val(1/(1+np.exp(-z[0])),sm(z[1:]),M0,k)[0]
        r=minimize(f,z0,method='L-BFGS-B',options=dict(maxiter=20000))
        if -r.fun>best[0]: best=(-r.fun,r.x)
    a=1/(1+np.exp(-best[1][0])); ps=sm(best[1][1:])
    v=val(a,ps,M0,k)
    print(f"k={k} rep-T best {v[0]:.8f} R1={v[1]:.6f} R2={v[2]:.6f} a={a:.5f} [{time.time()-t0:.0f}s]")
    # print weights by popcount summary
    for w in range(k+1):
        idx=np.where(pc==w)[0]; print('  wt',w,'min/max/sum', ps[idx].min().round(5), ps[idx].max().round(5), ps[idx].sum().round(5))
