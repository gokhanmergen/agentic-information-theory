import numpy as np, cvxpy as cp, sys, time
from ucs_lp import h, a_jiang, kernel
def grid(N):
    t=np.linspace(0,1,N+1); return 0.5-0.5*np.cos(np.pi*t)
def solve(N=40, coupled=True, Kmode='dnn', Mmode='dnn', a=a_jiang, verbose=False):
    x=grid(N); n=len(x)
    X,Y=np.meshgrid(x,x,indexing='ij')
    K=kernel(a,X,Y); H=h(X*Y); R=X*h(Y)+Y*h(X)
    al=cp.Variable(nonneg=True); be=cp.Variable(nonneg=True)
    cons=[]
    ones=np.ones((n,1))
    if coupled:
        g=cp.Variable((n,1)); S=cp.Variable((n,n),PSD=True)
        G=g@ones.T+ones@g.T+S
        cons.append(be*K-G>=0)   # pointwise K-G>=0 with G CPD  (== K-G' DNN)
    else:
        G=np.zeros((n,n)); cons.append(be==0)
    F=al*H+G-R/2
    if Mmode=='dnn':
        S3=cp.Variable((n,n),PSD=True); cons.append(F-S3>=0)
    else:
        cons.append(F>=0)
    prob=cp.Problem(cp.Minimize(al+be),cons)
    prob.solve(solver='CLARABEL',verbose=verbose)
    return prob.value, al.value, be.value
if __name__=="__main__":
    for N in [int(s) for s in sys.argv[1:]] or [30]:
        for coupled,Mm in [(False,'pw'),(False,'dnn'),(True,'pw'),(True,'dnn')]:
            t0=time.time(); m,al,be=solve(N,coupled=coupled,Mmode=Mm)
            print(f"N={N} coupled={coupled} M={Mm}: m={m:.8f} c={1-m:.8f} alpha={al:.5f} beta={be:.5f} ({time.time()-t0:.1f}s)",flush=True)
