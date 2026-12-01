"""Simulated annealing in the core+blocks class, maximizing H/(I-1) over balanced functions.
State per cell x: const +-1 (gid=-1) or hosted by group j with truth table ftab on k_j vars.
Incremental: keep WHT of the mean vector M and of each (j,T) coefficient vector."""
import numpy as np, sys, pickle, time
from blocks import hadamard, Model
def phi(v):
    p=v*v; nz=p>0; out=np.zeros_like(p); out[nz]=-p[nz]*np.log2(p[nz]); return out
class Inc:
    def __init__(s,mo):
        s.m=mo.m; s.N=mo.N; s.ks=list(mo.ks); s.Had=hadamard(s.m)/s.N
        s.sizes=np.array([bin(i).count('1') for i in range(s.N)],float)
        s.cval=mo.cval.copy(); s.gid=mo.gid.copy(); s.ftab=mo.ftab.copy()
        s.uf={}  # (k,tab)->fourier coeffs
        s.M=np.zeros(s.N); s.V={}
        for j,k in enumerate(s.ks):
            for T in range(1,1<<k): s.V[(j,T)]=np.zeros(s.N)
        for x in range(s.N): s._set(x,s.cval[x],s.gid[x],s.ftab[x],init=True)
        s.Mh=s.Had@s.M; s.Vh={key:s.Had@v for key,v in s.V.items()}
        s.HM=phi(s.Mh).sum(); s.IM=(s.sizes*s.Mh**2).sum()
        s.HV={key:phi(v).sum() for key,v in s.Vh.items()}
        s.IV={key:((s.sizes+bin(key[1]).count('1'))*v*v).sum() for key,v in s.Vh.items()}
    def coeffs(s,k,tab):
        key=(k,tab)
        if key not in s.uf:
            v=np.array([1-2*((tab>>t)&1) for t in range(1<<k)],float)
            s.uf[key]=np.array([sum(v[t]*(-1)**bin(t&T).count('1') for t in range(1<<k)) for T in range(1<<k)])/(1<<k)
        return s.uf[key]
    def cellvals(s,x,cv,g,tab):
        """returns dict key->value contributions of cell x: 'M' and (j,T)"""
        if g<0: return {'M':cv}
        c=s.coeffs(s.ks[g],tab); d={'M':c[0]}
        for T in range(1,1<<s.ks[g]): d[(g,T)]=c[T]
        return d
    def _set(s,x,cv,g,tab,init=False):
        for key,val in s.cellvals(x,cv,g,tab).items():
            if key=='M': s.M[x]=val
            else: s.V[key][x]=val
    def totals(s,HM,IM,HV,IV):
        return HM+sum(HV.values()), IM+sum(IV.values())
    def propose(s,changes):
        """changes: list of (x,cv,g,tab). Returns (H,I,mean,newstate) without committing."""
        delta={}
        for (x,cv,g,tab) in changes:
            old=s.cellvals(x,s.cval[x],s.gid[x],s.ftab[x]); new=s.cellvals(x,cv,g,tab)
            for key in set(old)|set(new):
                dv=new.get(key,0.0)-old.get(key,0.0)
                if dv!=0: delta.setdefault(key,[]).append((x,dv))
        HM,IM=s.HM,s.IM; HV=dict(s.HV); IV=dict(s.IV); newh={}
        for key,lst in delta.items():
            base=s.Mh if key=='M' else s.Vh[key]
            nv=base.copy()
            for x,dv in lst: nv+=dv*s.Had[:,x]
            newh[key]=nv
            if key=='M': HM=phi(nv).sum(); IM=(s.sizes*nv*nv).sum(); mean=nv[0]
            else: HV[key]=phi(nv).sum(); IV[key]=((s.sizes+bin(key[1]).count('1'))*nv*nv).sum()
        mean=newh['M'][0] if 'M' in newh else s.Mh[0]
        H,I=s.totals(HM,IM,HV,IV)
        return H,I,mean,(changes,newh,HM,IM,HV,IV)
    def commit(s,st):
        changes,newh,HM,IM,HV,IV=st
        for (x,cv,g,tab) in changes:
            s._set(x,cv,g,tab); s.cval[x]=cv; s.gid[x]=g; s.ftab[x]=tab
        for key,v in newh.items():
            if key=='M': s.Mh=v
            else: s.Vh[key]=v
        s.HM,s.IM,s.HV,s.IV=HM,IM,HV,IV
    def model(s):
        mo=Model(s.m,s.ks); mo.cval=s.cval.copy(); mo.gid=s.gid.copy(); mo.ftab=s.ftab.copy(); return mo
def rand_label(s,rng,pconst=0.5):
    if rng.random()<pconst: return (1.0 if rng.random()<0.5 else -1.0,-1,0)
    g=int(rng.integers(len(s.ks))); k=s.ks[g]; tab=int(rng.integers(1,(1<<(1<<k))-1))
    return (1.0,g,tab)
def run(s,iters,T0,T1,seed,log=None,neighbor_bias=0.7):
    rng=np.random.default_rng(seed)
    H,I=s.totals(s.HM,s.IM,s.HV,s.IV); cur=H/(I-1) if I>1 else -1e9
    best=cur; bestmodel=s.model(); acc=0
    for it in range(iters):
        T=T0*(T1/T0)**(it/iters)
        typ=rng.random()
        x=int(rng.integers(s.N))
        if rng.random()<neighbor_bias: y=x^(1<<int(rng.integers(s.m)))
        else: y=int(rng.integers(s.N))
        if x==y: continue
        if typ<0.3:   # swap labels of x and y
            ch=[(x,s.cval[y],s.gid[y],s.ftab[y]),(y,s.cval[x],s.gid[x],s.ftab[x])]
        elif typ<0.85: # random relabel of two cells
            a=rand_label(s,rng); b=rand_label(s,rng); ch=[(x,)+a,(y,)+b]
        else:          # relabel one cell
            ch=[(x,)+rand_label(s,rng)]
        H2,I2,mean,st=s.propose(ch)
        if abs(mean)>1e-9 or I2<=1: continue
        o=H2/(I2-1)
        if o>=cur or rng.random()<np.exp((o-cur)/T):
            s.commit(st); cur=o; acc+=1
            if cur>best+1e-12:
                best=cur; bestmodel=s.model()
        if log and it%20000==0: print(it,round(T,6),cur,best,acc,flush=True,file=log)
    return best,bestmodel
if __name__=='__main__':
    src=sys.argv[1]; iters=int(sys.argv[2]); T0=float(sys.argv[3]); T1=float(sys.argv[4]); seed=int(sys.argv[5]); out=sys.argv[6]
    extra=sys.argv[7] if len(sys.argv)>7 else ''
    mo=pickle.load(open(src,'rb'))
    if extra:  # add extra groups e.g. "1,1,2,2"
        mo.ks=list(mo.ks)+[int(t) for t in extra.split(',')]
    s=Inc(mo); t=time.time()
    best,bm=run(s,iters,T0,T1,seed,log=sys.stdout)
    H,I,mu=bm.evaluate(); print('BEST',best,H,I,mu,H/(I-1),time.time()-t)
    pickle.dump(bm,open(out,'wb'))
