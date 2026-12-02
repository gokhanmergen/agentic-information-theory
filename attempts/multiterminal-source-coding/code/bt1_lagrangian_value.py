import sys, numpy as np
from bt_posterior_lib import *
p=float(sys.argv[1]); lams=[float(x) for x in sys.argv[2:]]
pts=[(0.5,0.0),(0.0,1+h(p))]
try:
    for row in np.load(f'btpts_{p}.npy'): pts.append((row[1],row[2]))
except FileNotFoundError: pass
for q in np.linspace(0,0.5,20001):
    pts.append((q,1+h(star(p,star(q,q)))-2*h(q))); pts.append(((q+star(p,q))/2,1-h(q)))
pts=np.array(pts)
for lam in lams:
    v=pts[:,1]+lam*pts[:,0]; i=v.argmin()
    print(f"p={p} lam={lam}: L1={v[i]:.7f} at T={pts[i,0]:.5f} S={pts[i,1]:.5f}")
