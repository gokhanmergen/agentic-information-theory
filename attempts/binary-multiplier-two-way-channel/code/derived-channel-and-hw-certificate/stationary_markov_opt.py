#!/usr/bin/env python3
"""Stationary finite-memory ("clockless") Shannon-strategy schemes for the BMC (float, NOT rigorous).

User i sends X_i,t = 1 w.p. pol_i[last k local observations], local observation
o = 0 (x=0), 1 (x=1,y=0), 2 (x=1,y=1).  The joint window of the last k input pairs is a finite
Markov chain.  For user 1 the directed-information rate is lim (1/n) sum_t H(Y_t | Y^{t-1}, X2^t);
rate_bounds returns
  L_m = H(Y_t | W_{t-m}, X2_{t-m+1..t}, Y_{t-m+1..t-1})  (<= rate; extra conditioning on the
        full joint window at time t-m), and
  U_m = H(Y_t | X2_{t-m..t}, Y_{t-m..t-1})                (>= rate; less conditioning),
both under the stationary law.  The optimiser maximises the symmetric value (R1+R2)/2 of L_m.
Usage: stationary_markov_opt.py k m seed nstarts {sym|asym}
"""
import numpy as np, itertools, sys
from scipy.optimize import minimize

def hb(x):
    x=np.clip(x,1e-300,1-1e-16)
    return -(x*np.log2(x)+(1-x)*np.log2(1-x))

def build(k, pol1, pol2):
    # joint window states: tuple of k pairs (x1,x2), index base 4, oldest first
    S=4**k
    pairs=[(0,0),(0,1),(1,0),(1,1)]
    states=list(itertools.product(range(4),repeat=k))
    idx={s:i for i,s in enumerate(states)}
    def o1(p): x1,x2=pairs[p]; return 0 if x1==0 else (1 if x2==0 else 2)
    def o2(p): x1,x2=pairs[p]; return 0 if x2==0 else (1 if x1==0 else 2)
    # local obs window index base 3
    a=np.zeros(S); b=np.zeros(S)
    for i,s in enumerate(states):
        w1=0; w2=0
        for p in s: w1=3*w1+o1(p); w2=3*w2+o2(p)
        a[i]=pol1[w1]; b[i]=pol2[w2]
    T=np.zeros((S,S)); newest_o2=np.zeros(S,dtype=int)
    for i,s in enumerate(states):
        newest_o2[i]=o2(s[-1])
        for x1 in (0,1):
            for x2 in (0,1):
                pr=(a[i] if x1 else 1-a[i])*(b[i] if x2 else 1-b[i])
                ns=s[1:]+(2*x1+x2,)
                T[i,idx[ns]]+=pr
    return a,b,T,newest_o2

def stationary(T):
    w,v=np.linalg.eig(T.T); j=np.argmin(abs(w-1)); p=np.real(v[:,j]); return p/p.sum()

def rate_bounds(k,pol1,pol2,m):
    a,b,T,no2=build(k,pol1,pol2)
    S=len(a); pi=stationary(T)
    To=[T*(no2[None,:]==o) for o in range(3)]
    # lower: classes start with W
    V=np.diag(pi)
    for _ in range(m-1):
        V=np.concatenate([V@To[o] for o in range(3)]); V=V[V.sum(1)>1e-300]
    tot=V.sum(1); pa=(V@a)/tot; pb=(V@b)
    L=np.sum(pb*hb(pa))
    U_=pi[None,:]
    for _ in range(m):
        U_=np.concatenate([U_@To[o] for o in range(3)]); U_=U_[U_.sum(1)>1e-300]
    tot=U_.sum(1); pa=(U_@a)/tot; pb=U_@b
    Uv=np.sum(pb*hb(pa))
    return L,Uv

if __name__ == "__main__":
    k, m, seed, nst, mode = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    rng = np.random.default_rng(seed); n = 3**k
    sig = lambda z: 1/(1+np.exp(-z))
    def pols(z):
        return (sig(z), sig(z)) if mode == "sym" else (sig(z[:n]), sig(z[n:]))
    def f(z):
        p, q = pols(z)
        return -(rate_bounds(k, p, q, m)[0] + rate_bounds(k, q, p, m)[0])/2
    dim = n if mode == "sym" else 2*n
    best = None
    for s in range(nst):
        r = minimize(f, rng.normal(0.5 if mode == "asym" else 0.8, 1.5 if mode == "asym" else 1.0, dim), method="L-BFGS-B")
        if best is None or r.fun < best.fun: best = r
        print(s, -r.fun, flush=True)
    p, q = pols(best.x)
    print("best symmetric L_m", -best.fun)
    print("pol1", np.round(p, 4).tolist()); print("pol2", np.round(q, 4).tolist())
    for mm in (m, m+2):
        print("m=%d user1 (L,U)=%s user2 (L,U)=%s" % (mm, rate_bounds(k, p, q, mm), rate_bounds(k, q, p, mm)))
