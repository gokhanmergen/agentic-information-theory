"""Warm-started general CGP search around the uniform-fixed-symbol family (attempt 2026-12-11,
claude-opus-5-5).  Fair M-ary switch, U_i = X_i, U0 in [2M] (slices (f,a)), full freedom of
P(u0|s), P(x1|s,u0), P(x2|s,u0).  Starts at the family optimum (q,b) plus logit noise of
standard deviation `noise`, then runs SLSQP on max t s.t. t <= A1+A2, A3, A4.
Usage: python3 cgp_mary_warmstart.py M q b noise seed restarts
"""
import sys
import numpy as np
from scipy.optimize import minimize
from cgp_mary_switch_search import make

M = int(sys.argv[1]); q = float(sys.argv[2]); b = float(sys.argv[3])
noise = float(sys.argv[4]); rng = np.random.default_rng(int(sys.argv[5])); R = int(sys.argv[6])
K = 2 * M
unpack, joint_from, terms_J, terms = make(M, K, 0.5)
pu = np.zeros((2, K)); p1 = np.zeros((2, K, M)); p2 = np.zeros((2, K, M))
for f in range(M):
    for a in (1, 2):
        k = 2 * f + (a - 1)
        for s in (0, 1):
            pu[s, k] = ((1 - q) if s == a - 1 else q) / M
            act = (s == a - 1)
            pi = np.full(M, (1 - b) / (M - 1)); pi[f] = b
            e = np.zeros(M); e[f] = 1
            if a == 1:
                p1[s, k] = pi if act else e; p2[s, k] = e
            else:
                p2[s, k] = pi if act else e; p1[s, k] = e
th0 = np.concatenate([np.log(pu + 1e-12).ravel(), np.log(p1 + 1e-12).ravel(), np.log(p2 + 1e-12).ravel()])
T0 = terms(th0)
print('start', min(T0[0] + T0[1], T0[2], T0[3]), T0)
best = -1
for r in range(R):
    x0 = np.concatenate([th0 + rng.normal(0, noise, th0.size), [0.0]])
    cons = [{'type': 'ineq', 'fun': (lambda z, j=j: terms(z[:-1])[j] - z[-1])} for j in (2, 3)]
    cons += [{'type': 'ineq', 'fun': (lambda z, j=j: terms(z[:-1])[j])} for j in (0, 1)]
    cons.append({'type': 'ineq', 'fun': lambda z: terms(z[:-1])[0] + terms(z[:-1])[1] - z[-1]})
    res = minimize(lambda z: -z[-1], x0, constraints=cons, method='SLSQP',
                   options={'maxiter': 600, 'ftol': 1e-12})
    T = terms(res.x[:-1])
    val = min(T[0] + T[1], T[2], T[3]) if min(T[0], T[1]) >= -1e-9 else -1
    print(r, val, flush=True)
    best = max(best, val)
print('best', best)
