"""Rare-event (Poisson) limit class for a(4,3): global search over one bomb row,
three heavy rows and two rare target letters.

In the rare-event limit of 2026-12-01-gemini-4-neon-higher-M-and-audit.md, a law
with heavy row weights w (3 rows), rare-column row profiles V[c] (distributions on
the 3 heavy rows, c = 1, 2) with column weights pi[c], and one "bomb" row of
strength gamma has normalised information J + gamma with
    J = sum_c pi[c] * D(V[c] || w),
every merge of the bomb with a heavy row keeps J, and every heavy-pair merge (i,j)
keeps gamma + J_ij.  With gamma optimised the best 3-cell ratio is 1/(2 - rho),
rho = max_{i<j} J_ij / J.  This script minimises rho over (w, V, pi) by
scipy differential_evolution (6 seeds, popsize 40, maxiter 3000, tol 1e-12),
allowing exact zeros in V.

Usage: python3 poisson_limit_43.py 3 2
Observed output (2026-12-07): rho* = 0.4361341 for every seed, i.e.
1/(2 - rho*) = 0.6394410, the value of Family B; the optimiser recovers the
Family B structure (w ~ (0.4679, 0.0646, 0.4676), each rare column zero on one
heavy row).  This is numerical evidence only, restricted to this limit class.
"""
import numpy as np
from scipy.optimize import differential_evolution, minimize
from itertools import combinations
def kl(p,q):
    m=p>1e-15
    return np.sum(p[m]*np.log(p[m]/q[m]))
def rho_from(w,V,pi):
    n=len(w);k=len(V)
    J=sum(pi[c]*kl(V[c],w) for c in range(k))
    best=0
    for i,j in combinations(range(n),2):
        idx=[t for t in range(n) if t not in (i,j)]
        wm=np.array([w[i]+w[j]]+[w[t] for t in idx])
        Jm=sum(pi[c]*kl(np.array([V[c,i]+V[c,j]]+[V[c,t] for t in idx]),wm) for c in range(k))
        best=max(best,Jm/J)
    return best
def f(x,n=3,k=2):
    w=np.maximum(x[:n],1e-9); w=w/w.sum()
    V=np.maximum(x[n:n+n*k].reshape(k,n),0)+1e-300; V=V/V.sum(1,keepdims=True)
    pi=np.array(list(x[n+n*k:])+[1.0])
    return rho_from(w,V,pi)
import sys
n=int(sys.argv[1]); k=int(sys.argv[2])
bounds=[(0,1)]*(n+n*k)+[(0.01,10)]*(k-1)
best=None
for seed in range(6):
    r=differential_evolution(lambda x:f(x,n,k),bounds,seed=seed,maxiter=3000,tol=1e-12,polish=True,popsize=40)
    print(seed,r.fun,1/(2-r.fun),flush=True)
    if best is None or r.fun<best.fun: best=r
x=best.x
w=np.maximum(x[:n],1e-9); w=w/w.sum(); V=np.maximum(x[n:n+n*k].reshape(k,n),0); V=V/V.sum(1,keepdims=True)
print(w);print(V);print(x[n+n*k:])
