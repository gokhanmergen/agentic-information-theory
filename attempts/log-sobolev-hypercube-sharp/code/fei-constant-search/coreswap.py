# Random-sampled scan: swap a (+1,-1) pair of core cells of the unhosted AG(2,3) core, re-run greedy hosting.
import numpy as np, random, sys, time
from certify import core_from_design, ag23_classes
from greedyhost2 import greedy_host_fast
cl=ag23_classes(); A=cl[(0,1)]+cl[(1,0)]; B=cl[(1,1)]+cl[(1,2)]
core=core_from_design(9,A,B).astype(float)
base,_,_=greedy_host_fast(core,9)
rnd=random.Random(int(sys.argv[1])); W=[bin(x).count('1') for x in range(512)]
P=[x for x in range(512) if core[x]>0 and 2<=W[x]<=6]; M=[x for x in range(512) if core[x]<0 and 3<=W[x]<=7]
best=(-9,None); t=time.time(); cnt=0
while time.time()-t<float(sys.argv[2]):
    a=rnd.choice(P); b=rnd.choice(M); c2=core.copy(); c2[a]=-1; c2[b]=1
    v,_,h=greedy_host_fast(c2,9,slack=0.5); cnt+=1
    if v-base>best[0]: best=(v-base,(a,b),len(h)); print(cnt,'best delta',best,flush=True)
print('base',base,'samples',cnt,'best',best)
