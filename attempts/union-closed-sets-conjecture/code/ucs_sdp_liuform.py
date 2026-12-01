import numpy as np, cvxpy as cp, sys
from ucs_lp import h, a_jiang, kernel
qs=0.6909077387254078
def grid(N):
    t=np.linspace(0,1,N+1); x=0.5-0.5*np.cos(np.pi*t)
    return np.unique(np.concatenate([x,[qs]]))
def solve(c, N=40, coupled=True, a=a_jiang):
    x=grid(N); n=len(x); X,Y=np.meshgrid(x,x,indexing='ij')
    K=kernel(a,X,Y); H=h(X*Y); hh=(h(X)+h(Y))/2; L=(X+Y)/2-(1-c)
    al=cp.Variable(nonneg=True); be=cp.Variable(nonneg=True); lam=cp.Variable((n,1),nonneg=True)
    cons=[]; one=np.ones((n,1))
    if coupled:
        g=cp.Variable((n,1)); S=cp.Variable((n,n),PSD=True); G=g@one.T+one@g.T+S
        cons.append(be*K-G>=0)
    else:
        G=0; cons.append(be==0)
    Lx=(x-(1-c)).reshape(-1,1)
    Mult=(Lx@lam.T+lam@Lx.T)/2
    cons.append(al*H+G-hh-Mult>=0)
    p=cp.Problem(cp.Minimize(al+be),cons); p.solve(solver='CLARABEL')
    f=lambda v: float(v) if v is not None else float("nan")
    return p.value, f(al.value), f(be.value), float(np.max(lam.value)) if lam.value is not None else float('nan')
if __name__=="__main__":
    N=int(sys.argv[1]); coupled=sys.argv[2]=='1'
    for c in [float(s) for s in sys.argv[3:]]:
        v,al,be,lam=solve(c,N,coupled)
        print(f"N={N} coupled={coupled} c={c}: alpha+beta={v:.7f} ({'OK' if v<1 else 'fail'}) al={al:.4f} be={be:.4f} lam={lam:.4f}",flush=True)
