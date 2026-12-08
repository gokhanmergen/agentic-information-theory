"""Exact (Fraction) check that the stored profiles beat TDMA: V(a,b) > 1/2 - d/n.
V(a,b) = min(A,B) - max_{|s|<=d} (1/n) sum_j a_j b_{j+s}; profiles are a_j/D on Z_n.
For step profiles on the circle with band alpha=d/n the max over real shifts equals the
max over integer shifts (correlations are affine between grid shifts)."""
import json, os
from fractions import Fraction as F
here=os.path.dirname(os.path.abspath(__file__))
def V(a,b,n,d,D):
    A=F(sum(a),n*D); B=F(sum(b),n*D)
    mx=max(F(sum(a[j]*b[(j+s)%n] for j in range(n)),n*D*D) for s in range(-d,d+1))
    return min(A,B)-mx
P=json.load(open(os.path.join(here,"profiles.json")))
cases=[(17,3,1,[1 if i in {1,7,10,11,12,13,14,15} else 0 for i in range(17)],
              [1 if i in {0,1,2,3,5,6,7,8} else 0 for i in range(17)])]
for k,v in P.items():
    n,d=map(int,k.split(",")); cases.append((n,d,v["D"],v["a"],v["b"]))
ok=True
for n,d,D,a,b in cases:
    assert len(a)==n and len(b)==n and all(0<=x<=D for x in a+b)
    v=V(a,b,n,d,D); t=F(1,2)-F(d,n)
    print(f"n={n} d={d} alpha={d/n:.4f}  V={v} ({float(v):.6f})  TDMA={t} ({float(t):.6f})  gain={float(v-t):.6f}  beats={v>t}")
    ok&=v>t
print("ALL CERTIFIED:",ok)
