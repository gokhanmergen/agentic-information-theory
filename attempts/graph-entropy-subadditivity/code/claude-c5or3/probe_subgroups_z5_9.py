# Probe: admissible lines/planes/3-dim subgroups of Z_5^9 for (C5^{v3})^{(x)3}. Usage: python probe_subgroups_z5_9.py
import itertools, numpy as np
# allowed vectors in Z_5^9 (3 halves): some half in D
P3=np.array(list(itertools.product(range(5),repeat=3)))
isD=np.array([any(v) and all(a in (0,2,3) for a in v) for v in P3])
def code3(a): return a[...,0]*25+a[...,1]*5+a[...,2]
def allowed(V):  # V: (...,9)
    return isD[code3(V[...,0:3])]|isD[code3(V[...,3:6])]|isD[code3(V[...,6:9])]
allv=np.array(list(itertools.product(range(5),repeat=9)),dtype=np.int8)
ok=allowed(allv)
lineok=ok.copy()
for k in (2,3,4):
    lineok&=allowed((allv.astype(int)*k)%5)
lines=allv[lineok]
print("allowed nonzero vectors with whole line allowed:",len(lines))
# canonical rep per line: keep those whose first nonzero coord is 1
fn=np.array([v[np.nonzero(v)[0][0]] for v in lines])
L=lines[fn==1].astype(int); print("lines:",len(L))
# fix L1 classes: take a few random L1 and count L2 making allowed plane
rng=np.random.default_rng(0)
tot=0
for trial in range(5):
    a=L[rng.integers(len(L))]
    good=np.ones(len(L),bool)
    for s in range(5):
        for t in range(1,5):
            good&=allowed((s*a+t*L)%5)
    P2=L[good]
    # third vector: for one plane, test
    found3=0
    for b in P2[:50]:
        g3=np.ones(len(L),bool)
        for s in range(5):
            for u in range(5):
                for t in range(1,5):
                    g3&=allowed((s*a+u*b+t*L)%5)
        found3+=g3.sum()
    print("L1",a,"planes:",good.sum(),"3-dim extensions (first 50 planes):",found3)
