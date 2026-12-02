# Independent audit checks for zero-error-broadcast-channel (C5, n=2).
import itertools, math
import numpy as np
from scipy.optimize import brentq
def adj1(a,b): return (a-b)%5 in (1,4)
V=list(itertools.product(range(5),repeat=2))
def adj(x,y): return x!=y and all(a==b or adj1(a,b) for a,b in zip(x,y))
N=len(V); A=[[adj(V[i],V[j]) for j in range(N)] for i in range(N)]
nb=[sum(1<<j for j in range(N) if A[i][j]) for i in range(N)]
# max |S| with induced max degree <=1  (=> alpha_2(C5^2) = floor(best/2))
best=0
def rec(i,S,deg):
    global best
    if len(S)+(N-i)<=best: return
    if i==N:
        best=max(best,len(S)); return
    # include i
    ns=[s for s in S if A[s][i]]
    if len(ns)<=1 and all(deg[s]==0 for s in ns):
        d2=dict(deg); d2[i]=len(ns)
        for s in ns: d2[s]+=1
        rec(i+1,S+[i],d2)
    rec(i+1,S,deg)
rec(0,[],{})
print("max induced-maxdeg<=1 set in C5^{x2}:",best,"=> alpha_2 =",best//2)
# explicit (M1,M2)=(2,4) code: pairs with no edges between different pairs
pairs=[(i,j) for i in range(N) for j in range(i+1,N)]
found=None
def ok(p,q): return not any(A[a][b] for a in p for b in q) and not set(p)&set(q)
def search(chosen,start):
    global found
    if found: return
    if len(chosen)==4: found=list(chosen); return
    for k in range(start,len(pairs)):
        p=pairs[k]
        if all(ok(p,q) for q in chosen): search(chosen+[p],k+1)
search([],0)
print("(2,4) code clusters:",[[V[a],V[b]] for a,b in found])
# Gram matrix of umbrella
g=(math.sqrt(5)-1)/2
G=np.array([[1 if a==b else (g if adj1(a,b) else 0) for b in range(5)] for a in range(5)])
print("gamma eigenvalues:",np.round(np.linalg.eigvalsh(G),12),"row sums:",G.sum(1))
# key_ineq numerically on the (2,4) code
Gam=lambda x,y: np.prod([G[a][b] for a,b in zip(x,y)])
s=sum(Gam(V[a],V[b]) for p in found for a in p for b in p)
print("key_ineq at n=2:",(8)**2,"<=",5*s)
# closed form gap q*log2(phi), h(q)+q=rho
h=lambda q:-q*math.log2(q)-(1-q)*math.log2(1-q)
phi=(1+math.sqrt(5))/2
for rho in (0.01,0.1,0.5,1.0):
    q=brentq(lambda q:h(q)+q-rho,1e-15,2/(2+phi))
    print(f"rho={rho}: upper bound {0.5*math.log2(5)-q*math.log2(phi):.5f}, gap {q*math.log2(phi):.3e}")
print("time-sharing slope -(log2 5 - 2) =",-(math.log2(5)-2))
