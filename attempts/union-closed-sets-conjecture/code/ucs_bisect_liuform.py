import sys
from ucs_sdp_liuform import solve
N=int(sys.argv[1]); lo,hi=0.3826,0.3832
for _ in range(12):
    mid=(lo+hi)/2; v=solve(mid,N,True)[0]
    if v<1: lo=mid
    else: hi=mid
print(f"N={N}: Liu-form CPD-minorant threshold in [{lo:.7f},{hi:.7f}]  (C*=0.3828853)",flush=True)
