#!/usr/bin/env python3
"""Rare-state perturbation of independent signaling on the BMC (attempt 2026-12-08, Claims 1-3).

Block of n = m+1 uses.  Both terminals use iid Bern(a) / Bern(b) inputs, except at the last use:
terminal 1 uses Bern(a') if it sent 0 in all m earlier uses (state s1), terminal 2 uses Bern(b')
if it sent 1 and saw 0 in all m earlier uses (state s2, i.e. it knows that terminal 1 is in s1).
Closed form of the change of n*(R1 + kappa*R2) (derived-channel rates):
  D(a',b') = (1-a)^m b^m [b' h(a') - b h(a)]
           + sum_{j=1}^m C(m,j) (1-b)^j (b(1-a))^(m-j) b [h(a + (1-a)^j (a'-a)) - h(a)]
           + kappa (1-a)^m [a' h(b + b^m (b'-b)) - a h(b)].
Checks: (A) D against the exact derived-channel evaluator for random (a,b,a',b',m);
(B) the Hessian criterion  (h'(a)+kappa h'(b))^2 > kappa a b h''(a) h''(b) (1-a(1-b))^m  at the iid
optimiser, its threshold m*(kappa), and the (positive) value of D along the unstable direction;
(C) decimal evaluation (60 digits) of D at an explicit rational perturbation for several kappa."""
import numpy as np, sys
from decimal import Decimal as Dec, getcontext
from math import comb
from corner_adaptive_support import val_grad, offsets, iid_opt, hb
def D_float(m,a,b,ap,bp,k):
    s=(1-a)**m*b**m*(bp*hb(ap)-b*hb(a))
    s+=sum(comb(m,j)*(1-b)**j*(b*(1-a))**(m-j)*b*(hb(a+(1-a)**j*(ap-a))-hb(a)) for j in range(1,m+1))
    s+=k*(1-a)**m*(ap*hb(b+b**m*(bp-b))-a*hb(b))
    return s
def policy(m,a,b,ap,bp):
    n=m+1; off=offsets(n); N=off[-1]; p1=np.full(N,a); p2=np.full(N,b)
    p1[off[m]+0]=ap                      # history x0.x0...x0 -> base-3 index 0
    p2[off[m]+sum(3**i for i in range(m))]=bp   # history (1,0)^m -> all digits 1
    return n,p1,p2
def check_A(rng):
    err=0
    for _ in range(40):
        m=int(rng.integers(1,5)); a,b,ap,bp=rng.uniform(0.05,0.95,4); k=rng.uniform(0.5,5)
        n,p1,p2=policy(m,a,b,ap,bp); R1,R2,_,_=val_grad(n,p1,p2,1,k)
        n,q1,q2=policy(m,a,b,a,b); S1,S2,_,_=val_grad(n,q1,q2,1,k)
        err=max(err,abs(n*((R1+k*R2)-(S1+k*S2))-D_float(m,a,b,ap,bp,k)))
    print(f"(A) max |closed form - exact evaluator| over 40 random cases: {err:.2e}")
def crit(a,b,k,m):
    LN=np.log(2); h1=lambda x: np.log2((1-x)/x); h2=lambda x: -1/(x*(1-x)*LN)
    lhs=(h1(a)+k*h1(b))**2; rhs=k*a*b*h2(a)*h2(b)*(1-a*(1-b))**m
    return lhs,rhs
def check_B(kappas):
    cases=[]
    print("(B) kappa  a  b  d=1-a h(b)  m*(kappa) [min m with lhs>rhs]   D along unstable dir (float)")
    for k in kappas:
        V,a,b=iid_opt(k); m=1
        while True:
            l,r=crit(a,b,k,m)
            if l>r: break
            m+=1
        # unstable direction of the 2x2 Hessian of D/(1-a)^m
        LN=np.log(2); h1=lambda x: np.log2((1-x)/x); h2=lambda x: -1/(x*(1-x)*LN)
        Haa=b*h2(a)*(1-a*(1-b))**m; Hab=b**m*(h1(a)+k*h1(b)); Hbb=k*a*b**(2*m)*h2(b)
        H=np.array([[Haa,Hab],[Hab,Hbb]]); w,V2=np.linalg.eigh(H); v=V2[:,-1]
        best=max((D_float(m,a,b,a+t*v[0],b+t*v[1],k),t) for t in np.concatenate([np.geomspace(1e-6,0.3,60),-np.geomspace(1e-6,0.3,60)]) if 0<a+t*v[0]<1 and 0<b+t*v[1]<1)
        t=best[1]; cases.append(tuple([repr(float(k)),m]+[repr(float(x)) for x in (a,b,a+t*v[0],b+t*v[1])]))
        print(f"   {k:5.2f} {a:.6f} {b:.6f} {1-a*hb(b):.3e}  m*={m:2d}  eig+={w[-1]:+.3e}  max_t D={best[0]:.3e} at t={best[1]:+.3g}")
    return cases
def check_C(cases):
    """Re-solve the iid stationarity equations b h'(a)+kappa h(b)=0, h(a)+kappa a h'(b)=0 by Newton
    at 80 digits (so the first-order term of D is ~1e-70, below every reported D), keep the float
    perturbation offsets (a'-a, b'-b), and evaluate D exactly at 80 digits."""
    getcontext().prec=80; L2=Dec(2).ln()
    H=lambda x: -(x*x.ln()+(1-x)*(1-x).ln())/L2
    H1=lambda x: ((1-x)/x).ln()/L2
    H2=lambda x: -1/(x*(1-x)*L2)
    C=lambda m,j: Dec(comb(m,j))
    print("(C) 80-digit evaluation of D at Newton-refined iid optimum (a,b) plus the offsets found in (B)")
    for (k,m,a,b,ap,bp) in cases:
        k,a0,b0,ap,bp=[Dec(x) for x in (k,a,b,ap,bp)]; da,db=ap-a0,bp-b0; a,b=a0,b0
        for _ in range(60):
            F1=b*H1(a)+k*H(b); F2=H(a)+k*a*H1(b)
            J11=b*H2(a); J12=H1(a)+k*H1(b); J21=H1(a)+k*H1(b); J22=k*a*H2(b)
            det=J11*J22-J12*J21
            a,b=a-(J22*F1-J12*F2)/det, b-(-J21*F1+J11*F2)/det
        res=max(abs(b*H1(a)+k*H(b)),abs(H(a)+k*a*H1(b)))
        def Dval(sc):
            ap,bp=a+sc*da,b+sc*db
            D=(1-a)**m*b**m*(bp*H(ap)-b*H(a))
            D+=sum(C(m,j)*(1-b)**j*(b*(1-a))**(m-j)*b*(H(a+(1-a)**j*(ap-a))-H(a)) for j in range(1,m+1))
            return D+k*(1-a)**m*(ap*H(b+b**m*(bp-b))-a*H(b))
        sc,D=max(((Dec(sc),Dval(Dec(sc))) for sc in ("1","0.5","0.25","0.1","0.05","0.025","0.01")),key=lambda z:z[1])
        print(f"   kappa={k} m={m} a'-a={float(sc*da):+.4e} b'-b={float(sc*db):+.4e} |stationarity residual|={float(res):.1e}: D = {D:.6E}")
if __name__=="__main__":
    rng=np.random.default_rng(0); check_A(rng)
    cases=check_B([0.75,1,1.25,1.5,2,2.5,3,4,5,6,8,10]); check_C(cases)
