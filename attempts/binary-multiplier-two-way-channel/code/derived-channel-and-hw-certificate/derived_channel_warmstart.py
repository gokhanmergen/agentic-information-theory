#!/usr/bin/env python3
"""Warm-started L-BFGS-B for the symmetric n_new-block derived-channel policy, initialised from an
n_src-block solution: histories shorter than n_src copy it; longer ones either restart the
n_src policy on the suffix (mode restart) or use the i.i.d. Shannon value 0.7035 (mode iid).
Run 0 starts at the warm point, runs >0 add N(0, noise) to the logits.
Usage: derived_channel_warmstart.py src.npy n_src n_new {restart|iid} seed nruns noise out.npy"""
import numpy as np, sys, time
from scipy.optimize import minimize
from derived_channel_opt import val_grad, offsets
# usage: warm.py src.npy n_src n_new mode(restart|iid) seed nruns noise out.npy
src,ns,nn,mode,seed,nruns,noise,out=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],int(sys.argv[5]),int(sys.argv[6]),float(sys.argv[7]),sys.argv[8]
z_old=np.load(src); offo=offsets(ns); offn=offsets(nn)
z=np.zeros(offn[-1]); L0=np.log(0.7035/0.2965)
for t in range(nn):
    for h in range(3**t):
        if t<ns: z[offn[t]+h]=z_old[offo[t]+h]
        elif mode=='restart' and t-ns<ns:
            s=t-ns; z[offn[t]+h]=z_old[offo[s]+(h%(3**s))]
        else: z[offn[t]+h]=L0
sig=lambda z:1/(1+np.exp(-np.clip(z,-700,700)))
def f(z):
    p=sig(z); R1,R2,g1,g2=val_grad(nn,p,p); return -(R1+R2)/2, -(g1+g2)*p*(1-p)/2
print('start',-f(z)[0],flush=True)
rng=np.random.default_rng(seed); best=None; t0=time.time()
for r in range(nruns):
    z0=z+(rng.normal(0,noise,len(z)) if r>0 else 0)
    res=minimize(f,z0,jac=True,method='L-BFGS-B',options={'maxiter':30000,'maxfun':60000})
    print(r,-res.fun,round(time.time()-t0,1),flush=True)
    if best is None or res.fun<best.fun: best=res; np.save(out,best.x)
print('best',-best.fun)
