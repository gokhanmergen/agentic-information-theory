# float search for explicit distributions used by the certified LOWER bounds (not load-bearing)
import numpy as np
from scipy.optimize import minimize
from fractions import Fraction
L2=np.log(2)
def H(p):
    p=np.asarray(p,float); p=p[p>1e-300]; return -(p*np.log(p)).sum()/L2
def h(t): return H([t,1-t])
def sm(z): e=np.exp(z-z.max()); return e/e.sum()
def chan(pw,S):
    pi=pw@S; I1=h(pi[2])-sum(pw[k]*h(S[k,2]) for k in range(len(pw))); I2=h(pi[0])-sum(pw[k]*h(S[k,0]) for k in range(len(pw)))
    HYW=sum(pw[k]*H(S[k]) for k in range(len(pw))); return min(I1,I2),h(pi[2]),h(pi[0]),min(I1,I2)+HYW
def unpackc(z,K): pw=sm(z[:K]); S=np.array([sm(z[K+3*k:K+3*k+3]) for k in range(K)]); return pw,S
# Part I : triangular source, K=3 both
P=np.ones(3)/3
def src(M):
    J=P[:,None]*M; pw=J.sum(0); HUV=HU=HV=0
    for k in range(M.shape[1]):
        s=J[:,k]/pw[k]; HUV+=pw[k]*H(s); HU+=pw[k]*h(s[2]); HV+=pw[k]*h(s[0])
    a=np.log2(3)-HUV; return a,HU,HV,HU+HV-HUV
def r1(z):
    M=np.array([sm(z[3*i:3*i+3]) for i in range(3)]); pw,S=unpackc(z[9:],3)
    a,HU,HV,b=src(M); c0,c1,c2,cS=chan(pw,S)
    return min(c0/a,c1/(a+HU),c2/(a+HV),cS/(np.log2(3)+b))
rng=np.random.default_rng(5); best=None
for t in range(40):
    r=minimize(lambda z:-r1(z),rng.normal(size=21)*2,method='Nelder-Mead',options={'maxiter':40000,'xatol':1e-12,'fatol':1e-14})
    for _ in range(3): r=minimize(lambda z:-r1(z),r.x,method='Nelder-Mead',options={'maxiter':40000,'xatol':1e-12,'fatol':1e-14})
    if best is None or r.fun<best.fun: best=r
z=best.x; print('PartI rho',-best.fun)
M=np.array([sm(z[3*i:3*i+3]) for i in range(3)]); pw,S=unpackc(z[9:],3)
def rat(v,D=10**6): return [Fraction(int(round(x*D)),D) for x in v]
print('M rows (p(ws|uv) for uv=00,01,11):'); [print([str(f) for f in rat(row)]) for row in M]
print('pw',[str(f) for f in rat(pw)]); [print('S',[str(f) for f in rat(row)]) for row in S]
# Part II : q=1/8 block source
q=1/8; HC=h(q);HU=HC+(1-q);HUV=HC+2*(1-q)
def r2(z,K):
    pw,S=unpackc(z,K); c0,c1,c2,cS=chan(pw,S); return min(c0/HC,c1/HU,c2/HU,cS/HUV)
best=None
for K in [2,3]:
    for t in range(30):
        r=minimize(lambda z:-r2(z,K),rng.normal(size=4*K)*2,method='Nelder-Mead',options={'maxiter':40000,'xatol':1e-12,'fatol':1e-14})
        for _ in range(3): r=minimize(lambda z:-r2(z,K),r.x,method='Nelder-Mead',options={'maxiter':40000,'xatol':1e-12,'fatol':1e-14})
        if best is None or r.fun<best[0].fun: best=(r,K)
r,K=best; print('PartII rho*',-r.fun,'K',K); pw,S=unpackc(r.x,K)
print('pw',[str(f) for f in rat(pw)]); [print('S',[str(f) for f in rat(row)]) for row in S]
def rcs(p): pi=np.array([p,1-2*p,p]); return min(h(p)/HU,H(pi)/HUV)
from scipy.optimize import minimize_scalar
m=minimize_scalar(lambda p:-rcs(p),bounds=(0.2,0.5),method='bounded',options={'xatol':1e-12}); print('cutset sym',-m.fun,m.x)
