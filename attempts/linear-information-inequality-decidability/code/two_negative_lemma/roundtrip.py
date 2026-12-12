import sys, pickle, cdd
from fractions import Fraction as F
from math import gcd
# usage: roundtrip.py n p facets.pkl : rebuild the H-cone from the (integerised) facets, enumerate its
# extreme rays, and check every ray is a positive multiple of a generator of N (so H-cone = N).
n=int(sys.argv[1]); p=int(sys.argv[2]); rows,lin=pickle.load(open(sys.argv[3],"rb"))
subs=list(range(1,1<<n)); D=len(subs); full=(1<<n)-1
Bm=(1<<p)-1; Cm=full&~Bm
gens=[tuple(1 if (S&U) else 0 for S in subs) for U in subs]
gens+=[tuple(1 if S==T else 0 for S in subs) for T in subs if T not in (Bm,Cm)]
gset=set(gens)
H=[]
for row in rows:
    c=[F(x).limit_denominator(1000) for x in row[1:]]
    den=1
    for x in c: den=den*x.denominator//gcd(den,x.denominator)
    H.append([0]+[int(x*den) for x in c])
P=cdd.polyhedron_from_matrix(cdd.matrix_from_array(H,rep_type=cdd.RepType.INEQUALITY))
G=cdd.copy_generators(P)
ok=0; badr=0
for r in G.array:
    assert r[0]==0
    v=[F(x).limit_denominator(1000) for x in r[1:]]
    m=max(abs(x) for x in v); v=[x/m for x in v]
    # generators of N are 0/1 vectors with max 1
    if tuple(int(x) if x.denominator==1 else -9 for x in v) in gset: ok+=1
    else: badr+=1; print("extra ray",v)
print("rays",len(G.array),"matched",ok,"unmatched",badr,"lin",len(G.lin_set))
