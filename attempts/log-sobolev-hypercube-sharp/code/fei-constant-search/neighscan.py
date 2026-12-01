# Exhaustive scan of an extended (non-monotone-allowed) move neighbourhood of a core+blocks model.
import pickle,sys,numpy as np,itertools,time
from blocksa import Inc
from record import record_model
mo=record_model(); mo.ks=list(mo.ks)+[1,1]   # two fresh 1-var groups
s=Inc(mo); H,I=s.totals(s.HM,s.IM,s.HV,s.IV); base=H/(I-1)
G0=len(mo.ks)-2
plus=[x for x in range(s.N) if s.gid[x]<0 and s.cval[x]>0]; minus=[x for x in range(s.N) if s.gid[x]<0 and s.cval[x]<0]
hosted=[x for x in range(s.N) if s.gid[x]>=0]
best={}
def rec(cat,ch):
    H2,I2,mean,_=s.propose(ch)
    if abs(mean)>1e-12 or I2<=1: return
    v=H2/(I2-1)-base
    if cat not in best or v>best[cat][0]: best[cat]=(v,ch)
t=time.time()
for a in plus:
    for b in minus:
        rec('swap_const',[(a,-1.0,-1,0),(b,1.0,-1,0)])
        rec('host_pair_new',[(a,1.0,G0,2),(b,1.0,G0,2)])       # both cells := fresh dictator z
        rec('host_pair_new_anti',[(a,1.0,G0,2),(b,1.0,G0,1)])  # z on a, not-z on b
for h in hosted:
    for c in plus+minus:
        rec('exchange_hosted_const',[(h,s.cval[c],-1,0),(c,1.0,s.gid[h],s.ftab[h])])
    rec('anti',[(h,1.0,s.gid[h],3-s.ftab[h])])
    for g in range(G0+1):
        if g!=s.gid[h]: rec('regroup',[(h,1.0,g,s.ftab[h])])
for h1,h2 in itertools.combinations(hosted,2):
    for v in (1.0,-1.0):
        rec('unhost_pair',[(h1,v,-1,0),(h2,-v,-1,0)])
print('base',base,'time',time.time()-t)
for k,(v,ch) in sorted(best.items(),key=lambda z:-z[1][0]): print('%-24s best delta %.6e'%(k,v), ch)
