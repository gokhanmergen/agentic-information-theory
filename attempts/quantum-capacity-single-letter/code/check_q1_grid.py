import sys, numpy as np
from search_q2 import *
from fastopt import make, maximise
def ic_bloch(K, pts):
    f = make(np.array(K)); out = []
    for r in pts:
        rho = 0.5 * (np.eye(2) + r[0] * X + r[1] * Y + r[2] * Z)
        out.append(f(rho)[0])
    return np.array(out)
for seed, r, p in [(188, 2, 0.075), (40, 2, 0.075), (206, 2, 0.075), (258, 2, 0.05)]:
    rng = np.random.default_rng(seed); rr = rng.choice([1, 2, 3]); C = rand_channel(rr, rng)
    K = compose_dep(C, p)
    g = np.linspace(-1, 1, 41)
    pts = np.array([(a, b, c) for a in g for b in g for c in g if a*a + b*b + c*c <= 1])
    vals = ic_bloch(K, pts)
    i = np.argmax(vals)
    r0 = pts[i]; rho0 = 0.5 * (np.eye(2) + r0[0] * X + r0[1] * Y + r0[2] * Z)
    v1, _ = maximise(np.array(K), 2, [rho0 * 0.999 + 0.0005 * np.eye(2)] + [np.random.default_rng(k).normal(size=8) for k in range(30)])
    rng2 = np.random.default_rng(1)
    v2, rho2 = q2(K, rho0, rng2, n=40)
    print(f"seed {seed} p={p}: grid max {vals.max():.6f} at {np.round(r0,2)}, refined Q1 {v1:.6f}, Q2 {v2:.6f}, gap {v2-2*max(v1,0):.6f}")
