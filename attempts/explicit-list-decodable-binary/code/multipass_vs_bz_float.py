"""Floating-point (non-rigorous) companion checks for 2026-12-08-claude-opus-5-5-multipass-vs-bz.md:
closed form of P(R), BZ integral form vs GR09 Table 1 (s-level), rate table, high-noise constants."""
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
def h(t): 
    if t<=0 or t>=1: return 0.0
    return -t*np.log2(t)-(1-t)*np.log2(1-t)
def hinv(y):
    if y<=0: return 0.0
    if y>=1: return 0.5
    return brentq(lambda t:h(t)-y,1e-300,0.5)
u=lambda x: hinv(1-x)
c=lambda t: 1-h(t)
def P(R):
    return quad(lambda t: 1-R/c(t),0,u(R),limit=200)[0]
def P2(R):
    return R*quad(lambda x: u(x)/x**2,R,1,limit=200)[0]
def RBZ(d):
    a=1-h(d)
    return a - d*quad(lambda x: 1/hinv(1-x),0,a,limit=400)[0]
def Zy(R):
    # list Zyablov radius: max_{r>=R} u(r)(1-R/r)
    rs=np.linspace(R,1,4001)
    return max(u(r)*(1-R/r) for r in rs)
for R in [0.05,0.1,0.2,0.3,0.5,0.7,0.9]:
    bz=brentq(lambda d: RBZ(d)-R,1e-9,u(R)-1e-12)
    print(R, round(P(R),6), round(P2(R),6), 'BZ',round(bz,6),'Zy',round(Zy(R),6),'cap',round(u(R),6))
print("---table")
for rho in [0.01,0.02,0.03,0.05,0.10,0.15,0.20,0.25,0.30,0.35,0.40,0.45,0.49]:
    RP=brentq(lambda R:P(R)-rho,1e-9,1-1e-9)
    print(rho,'P-arch',round(RP,5),'BZ',round(RBZ(rho),5),'cap',round(1-h(rho),5),'ratioP/cap',round(RP/(1-h(rho)),4))
Rs=brentq(lambda R: P(R)-brentq(lambda d: RBZ(d)-R,1e-9,u(R)-1e-12),0.1,0.5)
print('crossover R*',Rs,'radius',P(Rs))

print("---finite-s BZ (GR09 eq. (2)), s=10 should match Table 1")
def RBZs(d,s):
    best=0
    for r in np.linspace(1e-4,1-h(d)-1e-9,600):
        val=r-(r/s)*sum(d/hinv(1-r+r*i/s) for i in range(s))
        best=max(best,val)
    return best
for d in [0.01,0.1,0.2]:
    print(d,[round(RBZs(d,s),4) for s in (1,2,10,50)], round(RBZ(d),4))

import math
L2=math.log(2)
print('P lower bound check')
for R in [1e-6,1e-4,1e-3,0.01,0.05,0.1,0.2,0.5,0.9]:
    print(R, P(R), 0.5-math.sqrt(2*L2*R), P(R)>=0.5-math.sqrt(2*L2*R))
print('BZ upper check')
for e in [0.1,0.05,0.02,0.01,0.005]:
    r=RBZ(0.5-e); print(e, r, 3.45*e**3, r/e**3, 4/(3*L2))
print('ratio RP/eps^2')
for e in [0.05,0.02,0.01,0.005]:
    RP=brentq(lambda R:P(R)-(0.5-e),1e-14,0.5); print(e,RP/e**2,1/(2*L2))
