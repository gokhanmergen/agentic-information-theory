"""Screen: relative gap between each Cascade segment (Elyasi-Mohajer Thm 1) and the
polygon cut out by cut-set, universal MBR-adjacent facet, conditional-copy family (1) of
2026-12-03-codex-wave, monotonicity in k, conditioning lifts, and the recorded certified
facets.  Floating-point screen only (scipy HiGHS)."""
from fractions import Fraction as Fr
from math import comb
import sys
from scipy.optimize import linprog

def casc(k,d,mu):
    t=d-k
    a=sum(t**(mu-m)*comb(k,m) for m in range(mu+1))
    b=sum(t**(mu-m)*comb(k-1,m-1) for m in range(1,mu+1))
    F=k*a-comb(k,mu+1)
    return Fr(a,F),Fr(b,F)

def mbr_facet(k,d):
    t=d-k
    return (k*(k+1+3*t), k*(comb(k+1,2)+2*(k+1)*t+3*t*t), 3*(k+2*t))

def cutset(k,d):
    out=[]
    for j in range(k+1):  # first j nodes storage, rest bandwidth
        out.append((j, sum(d-i for i in range(j,k)), 1))
    return out

def ccopy(k,d,R=30):
    t=d-k; out=[]
    for r in range(1,R+1):
        for q in range(1,k+1):
            A=k*comb(r,2)+r*(k-q); Bc=Fr(q*(2*t+q+1),2); c=(t+1)*comb(r,2); L=comb(r+1,2)
            out.append((A+c,Bc,L)); out.append((A,Bc+c*q,L))
    return out

def ineqs(k,d,use_cc=True,use_mbr=True,lift=True):
    S=[]
    # (a,b) coefficients, rhs, meaning wa*a+wb*b>=rhs ; also lifted: wa*a+wb*b >= rhs*(1-j a)
    for kk in range(k,d+1):
        S+=cutset(kk,d)
        if use_mbr and kk>=3: S.append(mbr_facet(kk,d))
        if use_cc: S+=ccopy(kk,d)
    if lift:
        for j in range(1,k-2):
            for kk in range(k-j,d-j+1):
                if kk>=3:
                    wa,wb,c=mbr_facet(kk,d-j); S.append((wa+c*j,wb,c))
                if use_cc:
                    for wa,wb,c in ccopy(kk,d-j): S.append((wa+c*j,wb,c))
    return S

def lpmin(S,w):
    A=[[-float(x[0]),-float(x[1])] for x in S]; b=[-float(x[2]) for x in S]
    r=linprog([float(w[0]),float(w[1])],A_ub=A,b_ub=b,bounds=[(0,None),(0,None)],method='highs')
    return r.fun, r.x

KNOWN={(4,5):[(44,49,17)],(4,6):[(89,142,34)],(4,7):[(150,313,57)],(5,6):[(181,129,49),(145,180,46)]}
def ineqs2(k,d):
    S=ineqs(k,d)
    for (kk,dd),L in KNOWN.items():
        j=k-kk
        # direct monotone in k: (kk,dd) with kk>=k, dd==d
        if dd==d and kk>=k: S+=L
        # lift by conditioning j nodes: (k,d)->(k-j,d-j)
        if j>=1 and dd==d-j:
            S+=[(wa+c*j,wb,c) for wa,wb,c in L]
            # and also with monotone k: (k', d) where k'-j=kk..
        # combine: condition j nodes then raise k
        for jj in range(1,k):
            if dd==d-jj and kk>=k-jj and (kk,dd)!=(k-jj,d-jj):
                S+=[(wa+c*jj,wb,c) for wa,wb,c in L]
    return S
for k in range(4,9):
    for d in range(k+1,k+5):
        pts=[casc(k,d,mu) for mu in range(1,k+1)]
        S=ineqs2(k,d)
        gaps=[]
        for mu in range(k-1):
            (a1,b1),(a2,b2)=pts[mu],pts[mu+1]
            w=(b2-b1, a1-a2); val=w[0]*a1+w[1]*b1
            m,_=lpmin(S,w); gaps.append(round((float(val)-m)/float(val),6))
        print((k,d),gaps)
