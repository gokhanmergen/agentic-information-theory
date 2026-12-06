import sys, math
from exact_feedback_dp import perr
p = 0.1
F3 = -math.log2(p ** (1/3) * (1-p) ** (2/3) + p ** (2/3) * (1-p) ** (1/3))
M = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2].split(",")]
prev = None
for n in ns:
    pe = perr(p, n, M); r = pe / 2 ** (-n * F3)
    loc = "" if prev is None else f"  local slope -dlog2P/dn = {-(math.log2(pe) - math.log2(prev[1])) / (n - prev[0]):.5f}"
    print(f"M={M} n={n:3d}  P*={pe:.6e}  ratio to 2^(-n F3) = {r:.5f}{loc}", flush=True); prev = (n, pe)
