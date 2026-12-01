import numpy as np, sys, time
import ucs_sdp_homogeneous as sdp
qs=0.6909077387254078
base=sdp.grid
def g2(N):
    x=base(N); return np.unique(np.sort(np.concatenate([x,[qs]])))
sdp.grid=g2
for N in [int(s) for s in sys.argv[1:]]:
    for coupled,Mm in [(True,'pw')]:
        m,al,be=sdp.solve(N,coupled=coupled,Mmode=Mm)
        print(f"N={N}+q*: m={m:.9f} c={1-m:.9f} alpha={al:.6f} beta={be:.6f}  C*=0.3828852600",flush=True)
