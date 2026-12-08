#!/usr/bin/env python3
"""Second-order test at the iid point for n-step derived-channel strategies on the BMC.

At slope kappa, x0 = iid optimiser (a,b) of b h(a) + kappa a h(b), replicated in every history state.
Gradient of L = R1 + kappa R2 w.r.t. the behavioural policy vector is (numerically) zero there.
We compute the Hessian H (central differences of the exact gradient) and the generalised
eigenvalues of H v = mu M v, M = diag(reach probability of each history state); by Sylvester's law
of inertia the signs equal those of H, but the scaling removes the trivial smallness of rarely
reached states.  mu_max > 0  <=>  iid is a saddle (local adaptive gain exists).
Usage: corner_local_hessian.py nmax kappa1 kappa2 ...
"""
import numpy as np, sys
from scipy.linalg import eigh
from corner_adaptive_support import val_grad, offsets, iid_opt, X1, X2, O1, O2
def reach(n,a,b):
    off=offsets(n); r1=np.zeros(off[-1]); r2=np.zeros(off[-1])
    P1=np.array([1-a,a*(1-b),a*b]); P2=np.array([1-b,b*(1-a),a*b])  # local obs probs (iid)
    for t in range(n):
        for h in range(3**t):
            digs=[(h//3**(t-1-s))%3 for s in range(t)]
            r1[off[t]+h]=np.prod([P1[o] for o in digs]); r2[off[t]+h]=np.prod([P2[o] for o in digs])
    return r1,r2
if __name__=="__main__":
    nmax=int(sys.argv[1])
    for k in map(float,sys.argv[2:]):
        V,a,b=iid_opt(k)
        out=[]
        for n in range(2,nmax+1):
            N=offsets(n)[-1]
            g=lambda x: np.concatenate(val_grad(n,x[:N],x[N:],1.0,k)[2:])
            x0=np.concatenate([np.full(N,a),np.full(N,b)]); e=1e-5
            H=np.zeros((2*N,2*N))
            for i in range(2*N):
                xp=x0.copy(); xp[i]+=e; xm=x0.copy(); xm[i]-=e; H[:,i]=(g(xp)-g(xm))/(2*e)
            H=(H+H.T)/2; r1,r2=reach(n,a,b); M=np.diag(np.concatenate([r1,r2]))
            mu=eigh(H,M,eigvals_only=True)
            out.append(f"n={n}: mu_max={mu[-1]:+.3e}")
        print(f"kappa={k} (a={a:.5f}, b={b:.5f}, d={1-a*__import__('corner_adaptive_support').hb(b):.4g}): "+"  ".join(out),flush=True)
