# DP: read-once formulas of arbitrary 3-input noisy gates, inputs iid with mean mu0 (+-1 convention).
# State: wire mean mu on grid; M[mu] = max |d mean / d mu0| achievable (heuristic, nearest-bin rounding).
import numpy as np, itertools, sys
delta = float(sys.argv[1]); mu0 = float(sys.argv[2]) if len(sys.argv) > 2 else 0.0
N = int(sys.argv[3]) if len(sys.argv) > 3 else 121
rho = 1 - 2 * delta
grid = np.linspace(-1, 1, N)
pts = list(itertools.product([1, -1], repeat=3))
subsets = [(), (0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]
def chi(S, u):
    r = 1
    for j in S: r *= u[j]
    return r
gates = []
for tt in range(256):
    vals = [1 - 2 * ((tt >> k) & 1) for k in range(8)]
    gates.append({S: sum(vals[k] * chi(S, pts[k]) for k in range(8)) / 8 for S in subsets})
X = np.meshgrid(grid, grid, grid, indexing='ij')
M = np.zeros(N)
i0 = np.argmin(abs(grid - mu0))
for it in range(int(sys.argv[4]) if len(sys.argv) > 4 else 30):
    newM = M.copy()
    Mg = M.copy(); Mg[i0] = max(Mg[i0], 1.0)
    for c in gates[:128]:
        f = sum(c[S] * chi(S, X) for S in subsets)
        s = 0
        for j in range(3):
            dj = sum(c[S] * chi(tuple(k for k in S if k != j), X) for S in subsets if j in S)
            sh = [1, 1, 1]; sh[j] = N
            s = s + np.abs(dj) * Mg.reshape(sh)
        s = rho * s
        idx = np.clip(np.rint((rho * f + 1) / 2 * (N - 1)).astype(int), 0, N - 1)
        np.maximum.at(newM, idx.ravel(), s.ravel())
        np.maximum.at(newM, (N - 1 - idx).ravel(), s.ravel())
    M = newM
    print(it, round(M.max(), 5), round(grid[M.argmax()], 3), flush=True)
