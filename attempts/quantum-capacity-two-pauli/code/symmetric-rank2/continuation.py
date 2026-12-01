"""p-continuation search for rank-two Sym^n inputs with positive coherent information.

usage: python3 continuation.py n p_start p_step [init1.npy init2.npy ...]
Each init (Dicke coefficients, shape (2, n'+1)) is embedded into n+1 slots at several offsets
(zero padding) if n' < n.  Two product-mixture inits are always added.  The best state at p_start
is then re-optimized at p_start + step, p_start + 2 step, ... (warm start) while I_c > 0; the
step is halved on failure (min 1e-5).  Every positive state is saved to states/n{n}_best.npy.
"""
import sys, time
import numpy as np
from optimize import optimize_state, pack, random_init, state_threshold

n = int(sys.argv[1]); p = float(sys.argv[2]); step = float(sys.argv[3])
inits = []
rng = np.random.default_rng(n)
for f in sys.argv[4:]:
    v = np.load(f)
    d = n + 1 - v.shape[1]
    for off in sorted(set([0, d // 2, d])):
        w = np.zeros((2, n + 1), complex); w[:, off:off + v.shape[1]] = v
        inits.append((f'{f}@{off}', pack(w / np.linalg.norm(w))))
for r in range(2):
    inits.append((f'product{r}', random_init(n, rng, 'product')))

best = (-np.inf, None, None)
for name, x0 in inits:
    t = time.time()
    psi, val = optimize_state(n, p, x0, maxiter=1500)
    print(f'n={n} p={p:.6f} init {name}: Ic={val:.3e} ({time.time()-t:.0f}s)', flush=True)
    if val > best[0]: best = (val, psi, name)
val, psi, name = best
if val <= 0:
    print('no positive state at p_start'); sys.exit()
np.save(f'states/n{n}_best.npy', psi); best_p = p
while step >= 1e-5:
    q = best_p + step
    t = time.time()
    psi2, val2 = optimize_state(n, q, pack(psi), maxiter=1500)
    print(f'n={n} p={q:.6f}: Ic={val2:.3e} ({time.time()-t:.0f}s)', flush=True)
    if val2 > 0:
        psi, best_p = psi2, q
        np.save(f'states/n{n}_best.npy', psi)
    else:
        step /= 2
th = state_threshold(n, psi, best_p, best_p + 0.005)
print(f'FINAL n={n}: positive at p={best_p:.6f}; saved-state threshold {th}', flush=True)
