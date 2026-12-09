import numpy as np
from scipy.optimize import brentq
y = np.linspace(-40,40,32001); dy=y[1]-y[0]
def logcosh(t): t=np.abs(t); return t+np.log1p(np.exp(-2*t))-np.log(2)
def logM(A,a,al):
    t1 = np.log(1-al)-A*A/2+logcosh(A*y) if al<1 else -np.inf*y
    t2 = np.log(al)-a*a/2+logcosh(a*y) if al>0 else -np.inf*y
    return np.logaddexp(t1,t2)
def phi(z): return np.exp(-z*z/2)/np.sqrt(2*np.pi)
def i_(x,L): return x*x/2-np.sum(phi(y-x)*L)*dy
def ip(x,L): return x-np.sum((y-x)*phi(y-x)*L)*dy
def h(A,a,al):
    L=logM(A,a,al); return i_(a,L)-i_(A,L)
def alstar(A,a):
    if h(A,a,1e-14)<=0: return 0.0
    return brentq(lambda al:h(A,a,al),1e-14,1-1e-12,xtol=1e-15)
import sys
for A in [4.0213,4.05,4.1,4.3,4.6,5.0,5.4,5.87]:
    out=[]
    prev=None
    for a in np.linspace(0.01,A-0.01,240):
        al=alstar(A,a)
        if al==0: out.append((a,al,None,None)); continue
        L=logM(A,a,al)
        out.append((a,al,ip(a,L),i_(0,L)-i_(A,L)))
    crit=[]
    for (a1,al1,d1,g1),(a2,al2,d2,g2) in zip(out,out[1:]):
        if d1 is not None and d2 is not None and np.sign(d1)!=np.sign(d2): crit.append((round(a1,3),round(al1,4),g1))
    rB=[o[0] for o in out if o[1]==0][:1]
    print(A,"rB~",rB,"crit:",crit, "sign i'(a) first:",np.sign(out[0][2]))
print("----")
for A in [4.0213,5.0]:
    Lb=logM(A,1.0,0.0)
    print([round(i_(x,Lb)-i_(A,Lb),4) for x in np.linspace(0,A,11)])
def dJ(A,a):
    al=alstar(A,a); L=logM(A,a,al); return ip(a,L)
for A in [4.0212753222,4.022,4.03,4.05,4.1,4.3,4.6,5.0,5.4,5.87]:
    grid=np.linspace(0.05,A-0.05,120); vals=[dJ(A,a) for a in grid]
    roots=[]
    for k in range(len(grid)-1):
        if np.sign(vals[k])!=np.sign(vals[k+1]):
            r=brentq(lambda a:dJ(A,a),grid[k],grid[k+1],xtol=1e-13); al=alstar(A,r); L=logM(A,r,al)
            roots.append((r,al,i_(0,L)-i_(A,L)))
    print(A,roots, "min i'(a) over grid near A:", min(vals[-20:]))
