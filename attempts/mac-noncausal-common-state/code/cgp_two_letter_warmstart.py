"""Warm-start the 2-letter (k=2, K=4) CGP search at the product of two golden-ratio
single-letter schemes, perturb the logits by N(0, sig^2), and re-optimize with SLSQP.
Usage: python3 cgp_two_letter_warmstart.py seed sig   (run from this directory)."""
import numpy as np, sys
seed = int(sys.argv[1]); sig = float(sys.argv[2])
sys.argv = ['x', '2', '4', '0', '0']
exec(open('cgp_region_search.py').read().split('nth=nS*K')[0])
q = (5 - 5 ** .5) / 10; p = q / (1 - q)
pu1 = np.array([[1 - q, q], [q, 1 - q]])
P1 = np.zeros((2, 2, 2)); P2 = np.zeros((2, 2, 2))
P1[0, 0] = [1 - p, p]; P1[1, 0] = [1, 0]; P1[:, 1] = [0, 1]
P2[:, 0] = [1, 0]; P2[1, 1] = [p, 1 - p]; P2[0, 1] = [0, 1]
pu = np.zeros((4, 4)); p1 = np.zeros((4, 4, 4)); p2 = np.zeros((4, 4, 4))
for s in range(4):
    for u in range(4):
        pu[s, u] = pu1[s & 1, u & 1] * pu1[s >> 1, u >> 1]
        for v in range(4):
            p1[s, u, v] = P1[s & 1, u & 1, v & 1] * P1[s >> 1, u >> 1, v >> 1]
            p2[s, u, v] = P2[s & 1, u & 1, v & 1] * P2[s >> 1, u >> 1, v >> 1]
lg = lambda A: np.maximum(np.log(A + 1e-9), -8)
th0 = np.concatenate([lg(pu).ravel(), lg(p1).ravel(), lg(p2).ravel()])
T = terms(th0); print('golden product, per use:', min(T[0] + T[1], T[2], T[3]) / 2)
rng = np.random.default_rng(seed)
x0 = np.concatenate([th0 + rng.normal(0, sig, th0.size), [0.6]])
cons = [{'type': 'ineq', 'fun': (lambda z, j=j: terms(z[:-1])[j] - z[-1])} for j in (2, 3)]
cons.append({'type': 'ineq', 'fun': lambda z: terms(z[:-1])[0] + terms(z[:-1])[1] - z[-1]})
cons += [{'type': 'ineq', 'fun': (lambda z, j=j: terms(z[:-1])[j])} for j in (0, 1)]
res = minimize(lambda z: -z[-1], x0, constraints=cons, method='SLSQP', options={'maxiter': 300, 'ftol': 1e-12})
T = terms(res.x[:-1]); print(seed, sig, 'optimized, per use:', min(T[0] + T[1], T[2], T[3]) / 2)
