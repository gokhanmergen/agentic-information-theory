import pickle,sys,numpy as np,itertools
from blocksa import Inc
from record import record_model
mo=record_model(); G=len(mo.ks); mo.ks=list(mo.ks)+[2]*9
s=Inc(mo); H,I=s.totals(s.HM,s.IM,s.HV,s.IV); base=H/(I-1)
plus=[x for x in range(s.N) if s.gid[x]<0 and s.cval[x]>0]; minus=[x for x in range(s.N) if s.gid[x]<0 and s.cval[x]<0]
best=(-1,None)
for a in plus:
    for b in minus:
        for g in range(G):
            for ta in (1,2):
                for tb in (1,2):
                    H2,I2,mean,_=s.propose([(a,1.0,g,ta),(b,1.0,g,tb)])
                    if abs(mean)<1e-12 and I2>1:
                        v=H2/(I2-1)-base
                        if v>best[0]: best=(v,(a,b,g,ta,tb))
print('host pair into existing group: best delta',best)
# idea A: replace pair-hosting by (AND,OR) of two fresh vars, for each group
groups={}
for x in range(s.N):
    if s.gid[x]>=0 and s.gid[x]<G: groups.setdefault(s.gid[x],[]).append(x)
# truth tables on 2 vars: bit t set => value -1 ; AND-true(-1 only at t=3) = 0b1000=8 ; OR-true = 0b1110=14
for j,cells in groups.items():
    a,b=sorted(cells,key=lambda x:bin(x).count('1'))
    for (ta,tb) in [(8,14),(14,8),(8,8|6),(1,7)]:
        H2,I2,mean,_=s.propose([(a,1.0,G+j,ta),(b,1.0,G+j,tb)])
        print(j,ta,tb,'mean',round(mean,6),'delta',H2/(I2-1)-base if abs(mean)<1e-12 else None)
