# Faster greedy edge hosting: only edges whose hosting does not increase total influence
# (combinatorial prefilter), then exact ratio gain via incremental spectra.
import numpy as np
from blocks import Model
from blocksa import Inc
def greedy_host_fast(cval, m, maxgroups=200, slack=0, verbose=False):
    mo=Model(m,[1]*maxgroups); mo.cval=cval.astype(float).copy()
    s=Inc(mo); used=0; N=1<<m
    H,I=s.totals(s.HM,s.IM,s.HV,s.IV); cur=H/(I-1); hosted=[]
    while used<maxgroups:
        cand=[]
        for a in range(N):
            if s.gid[a]>=0: continue
            for i in range(m):
                b=a^(1<<i)
                if b<a or s.gid[b]>=0 or s.cval[a]==s.cval[b]: continue
                tot=0.0
                for (u,v) in ((a,b),(b,a)):
                    for j in range(m):
                        c=u^(1<<j)
                        if c==v: continue
                        if s.gid[c]>=0: continue
                        tot+=0.5-(1.0 if s.cval[c]!=s.cval[u] else 0.0)
                if tot<=slack: cand.append((a,b))
        best=(0,None)
        for a,b in cand:
            H2,I2,mean,st=s.propose([(a,1.0,used,2),(b,1.0,used,2)])
            v=H2/(I2-1)-cur
            if v>best[0]+1e-15: best=(v,st,(a,b))
        if best[1] is None: break
        s.commit(best[1]); cur+=best[0]; used+=1; hosted.append(best[2])
        if verbose: print('host',best[2],'gain',best[0],'ratio',cur,flush=True)
    return cur,s,hosted
