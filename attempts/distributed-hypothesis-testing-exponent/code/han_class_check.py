"""Check Claim 1 of 2026-12-03-codex-attack-dht.md: for positive P, Q on X x Y, Han's projection objective
   E0(U) = min { D(A || P_{U|X} Q_{XY}) : A_{UX} = P_{UX}, A_{UY} = P_{UY} }
equals D = D(P_XY || Q_XY) iff H(Z|U) = 0, where Z = class of X under x ~ x' <=> log(P_{Y|x}/Q_{Y|x}) - log(P_{Y|x'}/Q_{Y|x'})
is constant in y.  The I-projection onto the two linear marginal constraints is computed by iterative proportional
fitting (Csiszar 1975), started at Q_{UXY}, run to 1e-13 marginal error.
Instance: |X| = 4, |Y| = 3, rows 1 and 2 share the same exponential tilt (so classes {0}, {1,2}, {3}); random positive
Q and X-marginals, seed 7.  Logs in bits."""
import numpy as np
rng = np.random.default_rng(7)
nx, ny = 4, 3
QYgX = rng.dirichlet(np.ones(ny)*2, nx); QX = rng.dirichlet(np.ones(nx)*2); PX = rng.dirichlet(np.ones(nx)*2)
t = rng.normal(size=ny)                         # common tilt for rows 1, 2
PYgX = rng.dirichlet(np.ones(ny)*2, nx)
for x in (1, 2):
    v = QYgX[x]*np.exp(t); PYgX[x] = v/v.sum()
P = PX[:, None]*PYgX; Q = QX[:, None]*QYgX
D = np.sum(P*np.log2(P/Q))
def E0(PUgX):                                    # PUgX: nx x nu stochastic
    PUXY = PUgX.T[:, :, None]*P[None]; QUXY = PUgX.T[:, :, None]*Q[None]
    tUX, tUY = PUXY.sum(2), PUXY.sum(1)
    A = QUXY.copy()
    for it in range(200000):
        A *= (tUX/np.maximum(A.sum(2), 1e-300))[:, :, None]
        A *= (tUY/np.maximum(A.sum(1), 1e-300))[:, None, :]
        if np.max(np.abs(A.sum(2) - tUX)) < 1e-13: break
    m = A > 0
    return np.sum(A[m]*np.log2(A[m]/QUXY[m]))
def HZgU(PUgX, cls):
    PUX = PUgX.T*PX[None]; nz = max(cls) + 1
    PUZ = np.zeros((PUX.shape[0], nz))
    for x in range(nx): PUZ[:, cls[x]] += PUX[:, x]
    PU = PUZ.sum(1); m = PUZ > 0
    return -np.sum(PUZ[m]*np.log2((PUZ/PU[:, None])[m]))
cls = [0, 1, 1, 2]
det = lambda labels: np.eye(max(labels)+1)[labels]
tests = {
    "U = X":                         det([0, 1, 2, 3]),
    "U = Z (merge 1,2)":             det([0, 1, 1, 2]),
    "U merges 0,1 (not equivalent)": det([0, 0, 1, 2]),
    "U constant":                    det([0, 0, 0, 0]),
    "U = Z plus noise eps=0.05":     0.95*det([0, 1, 1, 2]) + 0.05/3*(1 - det([0, 1, 1, 2])),
    "U = Z, 1 and 2 split randomly": np.array([[1, 0, 0, 0], [0, .7, .3, 0], [0, .2, .8, 0], [0, 0, 0, 1.]]),
}
print(f"D(P||Q) = {D:.10f} bits")
for name, K in tests.items():
    e = E0(K); hz = HZgU(K, cls)
    print(f"{name:32s}: E0 = {e:.10f}  D - E0 = {D - e:+.3e}  H(Z|U) = {hz:.4f}  -> {'E0 = D' if abs(D-e) < 1e-9 else 'E0 < D'}")
