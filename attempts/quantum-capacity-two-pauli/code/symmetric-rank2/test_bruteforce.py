"""Cross-check symcoh.coh_info (Schur-Weyl formula) against direct density-matrix computation."""
import numpy as np, itertools, sys
from math import comb
from symcoh import build_L, coh_info, total_trace

I2=np.eye(2); X=np.array([[0,1],[1,0]]); Z=np.diag([1.,-1])

def dicke_vec(n, s):
    v=np.zeros(2**n)
    for w in itertools.combinations(range(n), s):
        idx=sum(1<<(n-1-q) for q in w); v[idx]=1
    return v/np.sqrt(comb(n,s))

def apply_channel_all(rho, n, p, extra=1):
    # rho on (extra-dim R) x (2^n); apply N_p to each of the n qubits
    K=[np.sqrt(1-p)*I2, np.sqrt(p/2)*X, np.sqrt(p/2)*Z]
    d=rho.shape[0]//2**n
    for q in range(n):
        out=np.zeros_like(rho)
        for k in K:
            op=np.kron(np.eye(d), np.kron(np.eye(2**q), np.kron(k, np.eye(2**(n-q-1)))))
            out+=op@rho@op.conj().T
        rho=out
    return rho

def S(r):
    w=np.linalg.eigvalsh((r+r.conj().T)/2); w=w[w>1e-15]; return -np.sum(w*np.log2(w))

rng=np.random.default_rng(1)
for n in [1,2,3,4,5,6]:
    for p in [0.1, 0.23, 0.3]:
        psi=rng.normal(size=(2,n+1))+1j*rng.normal(size=(2,n+1)); psi/=np.linalg.norm(psi)
        D=np.array([dicke_vec(n,s) for s in range(n+1)]).T
        vecs=[D@psi[i] for i in range(2)]
        Psi=np.kron(np.array([1,0]),vecs[0])+np.kron(np.array([0,1]),vecs[1])
        rhoRB=apply_channel_all(np.outer(Psi,Psi.conj()), n, p)
        rhoB=rhoRB[:2**n,:2**n]+rhoRB[2**n:,2**n:]
        Ic_bf=S(rhoB)-S(rhoRB)
        Ls=build_L(n,p)
        Ic=coh_info(Ls,psi)
        print(n,p,f"{Ic_bf:.12f} {Ic:.12f} diff={abs(Ic-Ic_bf):.2e} trace={total_trace(Ls,psi):.12f}")
# gradient check
n=5;p=0.2;Ls=build_L(n,p)
psi=rng.normal(size=(2,n+1))+1j*rng.normal(size=(2,n+1)); psi/=np.linalg.norm(psi)
f0,g=coh_info(Ls,psi,grad=True)
h=1e-6; E=np.zeros_like(psi); E[1,3]=1
fr=(coh_info(Ls,psi+h*E)-coh_info(Ls,psi-h*E))/(2*h); fi=(coh_info(Ls,psi+1j*h*E)-coh_info(Ls,psi-1j*h*E))/(2*h)
print('grad check', fr, 2*g[1,3].real, fi, 2*g[1,3].imag)
