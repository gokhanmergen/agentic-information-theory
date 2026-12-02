# Generator for lean/InfoTheory/Solutions/PrimitiveRelayChannelBscSupport/Numerics.lean
# (and the witness_mi hypotheses in Solutions/PrimitiveRelayChannelBsc.lean).
# Run from this directory with mpmath + numpy available:  python gen.py && python emit.py && python emit_main.py
# gen.py: exact binomial bin numerators (p = 12/25, L = 121, cuts 56/61/66), smooth-number
#   brackets for all 24 entropy terms, atom bounds, and an exact-rational worst-case check of
#   the final linear certificate (prints the slack, 0.00295 bits).
import pickle, itertools
from fractions import Fraction as F
from math import comb, log2, floor, ceil
import mpmath as mp
mp.mp.dps=50
L=121
def binof(w): return 0 if w<56 else 1 if w<61 else 2 if w<66 else 3
def cnt(a,b,cond): return sum(comb(L,w)*a**w*b**(L-w) for w in range(L+1) if cond(w))
ab={False:(12,13),True:(13,12)}
cD={(x,t):cnt(*ab[x],lambda w,t=t:binof(w)==t) for x in (False,True) for t in range(4)}
cR={(x,j):cnt(*ab[x],lambda w,j=j:(61<=w)==j) for x in (False,True) for j in (False,True)}
den=25**L
V={(x,t,j):F(cD[(x,t)],den)*F(cR[(x,j)],den) for x in (False,True) for t in range(4) for j in (False,True)}
primes=[3,5,7,11,13]
import numpy as np
R=7
exs=np.array(list(itertools.product(range(-R,R+1),repeat=5)))
rests=exs@np.log2(np.array(primes,dtype=float))
cost=np.abs(exs).sum(1)
order=np.argsort(cost,kind='stable')
def val(ex):
    v=F(2)**ex[0]
    for e,p in zip(ex[1:],primes): v*=F(p)**e
    return v
def smooth(v, side, r=4e-5):
    lv=log2(v)
    for i in order:
        rest=rests[i]
        a=floor(lv-rest) if side=='lo' else ceil(lv-rest)
        rel=2**(a+rest-lv)
        if (side=='lo' and 1-r*0.9<=rel<=1) or (side=='hi' and 1<=rel<=1+r*0.9):
            ex=(int(a),)+tuple(int(e) for e in exs[i])
            s=val(ex)
            if (side=='lo' and v*(1-F(r))<=s<=v) or (side=='hi' and v<=s<=v*(1+F(r))): return ex,s
    raise Exception("nf")
# m terms
terms_m={}
for t in range(4):
    for j in (False,True):
        m=(V[(False,t,j)]+V[(True,t,j)])/2
        terms_m[(t,j)]=(smooth(m,'lo'),smooth(m,'hi'),m)
# joint terms: V/2 bounds directly smooth
terms_v={}
for x in (False,True):
    for t in range(4):
        for j in (False,True):
            v=V[(x,t,j)]/2
            terms_v[(x,t,j)]=(smooth(v,'lo'),smooth(v,'hi'),v)
# atoms
atoms={}
for q in primes:
    lq=mp.log(q,2)
    lo=F(int(mp.floor((lq-mp.mpf('3e-9'))*10**10)),10**10)
    hi=F(int(mp.ceil((lq+mp.mpf('3e-9'))*10**10)),10**10)
    atoms[q]=(lo,hi)
# worst-case check of linear certificate
# I >= 1 + sum_m (-lo_m * log2 hi_m) - sum_v (-hi_v*log2 lo_v)
def lin(ex): return [F(ex[0])]+[F(e) for e in ex[1:]]
tot=[F(1)]+[F(0)]*5
for k,((elo,slo),(ehi,shi),m) in terms_m.items():
    tot=[a - slo*b for a,b in zip(tot,lin(ehi))]
for k,((elo,slo),(ehi,shi),v) in terms_v.items():
    tot=[a + shi*b for a,b in zip(tot,lin(elo))]
p=F(12,25); q=F(13,25)
# thr = L*(1 + p*(2+l3-2l5) + q*(l13-2l5)) + (1-2p) + 1/200
thr=[L*(1+2*p)+(1-2*p)+F(1,200), L*p, L*(-2*p-2*q), F(0), F(0), L*q]
diff=[a-b for a,b in zip(tot,thr)]
worst=diff[0]
for c,qq in zip(diff[1:],primes):
    lo,hi=atoms[qq]
    worst+= c*lo if c>0 else c*hi
print("worst-case slack",float(worst))
pickle.dump((cD,cR,terms_m,terms_v,atoms),open('gen.pkl','wb'))
