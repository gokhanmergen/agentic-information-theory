from fractions import Fraction as F
from math import comb, log2, log
import itertools, sys
def h(p): return -p*log2(p)-(1-p)*log2(1-p)
def MI(p,L,cuts):
    # cuts: sorted thresholds for weight bins (bin index = number of cuts <= w), symmetric assumed by caller
    pw0=[comb(L,w)*p**w*(1-p)**(L-w) for w in range(L+1)]
    pw1=pw0[::-1]
    k=len(cuts)+1
    def b(w): return sum(1 for c in cuts if w>=c)
    D0=[0.0]*k; D1=[0.0]*k
    for w in range(L+1):
        D0[b(w)]+=pw0[w]; D1[b(w)]+=pw1[w]
    rho=sum(pw0[w] for w in range(L+1) if 2*w>L)  # P(J=1|x=0)
    R0=[1-rho,rho]; R1=[rho,1-rho]
    I=0
    for t in range(k):
        for j in range(2):
            a=D0[t]*R0[j]; c=D1[t]*R1[j]; m=(a+c)/2
            if a>0: I+=0.5*a*log2(a/m)
            if c>0: I+=0.5*c*log2(c/m)
    return I
def best(p,L,nb):
    half=(L+1)//2
    best=(-1,None)
    if nb==2: return MI(p,L,[half]),[half]
    if nb==3:
        for c in range(0,half):
            cuts=[half-c,half+c] if c>0 else None
            # middle bin: w in [half-c-?]
            lo=half-c; hi=L+1-lo  # symmetric: bin0 w<lo, bin1 lo<=w<hi, bin2 w>=hi
            if lo>=hi: continue
            v=MI(p,L,[lo,hi])
            if v>best[0]: best=(v,[lo,hi])
        return best
    if nb==4:
        for c in range(1,half):
            v=MI(p,L,[c,half,L+1-c])
            if v>best[0]: best=(v,[c,half,L+1-c])
        return best
    if nb==5:
        for c in range(1,half):
          for d in range(c+1,half+1):
            hi2=L+1-d
            if d>=hi2: continue
            v=MI(p,L,[c,d,hi2,L+1-c])
            if v>best[0]: best=(v,[c,d,hi2,L+1-c])
        return best
for (p,Ls) in [(12/25,[101,151,201,251,301]),(0.49,[301,401]),(23/50,[101,151]),(7/16,[41,61,81])]:
    th=1-2*p
    for L in Ls:
        for nb in [2,3,4]:
            I,c=best(p,L,nb)
            need=L*(1-h(p))+th
            print(p,L,nb,c,round(I,6),round(need,6),round(I/need,4))
