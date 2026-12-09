# continuation in p for sup F(rho_RA) = I(R;B)-I(R;E), two-Pauli channel
import numpy as np, sys
from qss_opt import best
dR=int(sys.argv[1]); r=int(sys.argv[2]); p0=float(sys.argv[3]); dp=float(sys.argv[4]); p1=float(sys.argv[5])
b,bx=best(p0,dR,r,trials=40)
p=p0
while p<=p1+1e-12:
    rng=np.random.default_rng(int(p*1e6))
    starts=[bx]+[bx+1e-2*rng.normal(size=bx.size) for _ in range(4)]
    b,bx=best(p,dR,r,trials=0,x0s=starts)
    print(f"{p:.4f} {b:.6e}",flush=True)
    if b<1e-12: break
    np.save(f"x_dR{dR}_r{r}_{p:.4f}.npy",bx)
    p+=dp
