"""
Aggressive search to test whether Delta(Z, X) / d[Z; Z] can EVER exceed 0.2053820817,
where Delta(Z, X) = (d[Z1+Z2; X] - d[Z; X]) + (d[Z1 | Z1+Z2; X] - d[Z; X])
                  = H(Z1+Z2+X) + H(Z1+X, Z2+X) - 2*H(Z1+X) - H(Z1+Z2).
Also test 2-copy independent Z, X on F_2^n (n = 1..6) AND structured high-n families!
"""
import numpy as np
from scipy.optimize import minimize
from test_descent_constants import eval_Delta_ratio, fwht, conv, H

rng = np.random.default_rng(12345)

# 1. Aggressive search on n = 1, 2, 3, 4, 5 using many structured + random starts
print("=== AGGRESSIVE SEARCH FOR max Delta(Z, X) / d[Z; Z] ===")
for n in [1, 2, 3, 4, 5]:
    N = 1 << n
    best = (-1e9, 0.0, 0.0, None, None)

    starts = []
    # Random Dirichlet (sparse to dense)
    for a1 in [0.05, 0.2, 1.0, 5.0]:
        for a2 in [0.05, 0.2, 1.0, 5.0]:
            for _ in range(30 if n <= 4 else 10):
                starts.append((rng.dirichlet(np.full(N, a1)), rng.dirichlet(np.full(N, a2))))
    # Uniform on random subsets A, B
    if N > 2:
        for _ in range(200 if n <= 4 else 60):
            m1 = int(rng.integers(2, N))
            m2 = int(rng.integers(2, N))
            pZ = np.zeros(N); pZ[rng.choice(N, m1, replace=False)] = 1.0 / m1
            pX = np.zeros(N); pX[rng.choice(N, m2, replace=False)] = 1.0 / m2
            starts.append((pZ, pX))
    # Mixtures of subspaces + atoms
    for _ in range(100 if n <= 4 else 30):
        k1 = int(rng.integers(1, max(2, n)))
        eps1 = rng.uniform(0.001, 0.5)
        eps2 = rng.uniform(0.001, 0.5)
        pZ = np.full(N, eps1 / N); pZ[:1 << k1] += (1 - eps1) / (1 << k1)
        pX = np.full(N, eps2 / N); pX[:1 << k1] += (1 - eps2) / (1 << k1)
        starts.append((pZ, pX))

    for pZ, pX in starts:
        r, r1, r2 = eval_Delta_ratio(pZ, pX)
        if r > best[0]:
            best = (r, r1, r2, pZ.copy(), pX.copy())

    print(f"  n={n} ({len(starts)} starts): initial best Delta/k = {best[0]:.10f} (dT={best[1]:.5f}, dZc={best[2]:.5f})")

    # Refine top starts with L-BFGS-B / Powell for n <= 4
    if n <= 4:
        def neg_obj(vec):
            z1 = vec[:N]; z1 -= np.max(z1); e1 = np.exp(z1); pZ = e1 / e1.sum()
            z2 = vec[N:]; z2 -= np.max(z2); e2 = np.exp(z2); pX = e2 / e2.sum()
            r, _, _ = eval_Delta_ratio(pZ, pX)
            return -r
        for _ in range(15):
            v0 = rng.normal(0, 3.0, size=2 * N)
            res = minimize(neg_obj, v0, method="BFGS", options={"maxiter": 120})
            if -res.fun > best[0]:
                z1 = res.x[:N]; z1 -= np.max(z1); e1 = np.exp(z1); pZ = e1 / e1.sum()
                z2 = res.x[N:]; z2 -= np.max(z2); e2 = np.exp(z2); pX = e2 / e2.sum()
                r, r1, r2 = eval_Delta_ratio(pZ, pX)
                best = (r, r1, r2, pZ, pX)
        print(f"  n={n} after BFGS: best Delta/k = {best[0]:.10f} (dT={best[1]:.5f}, dZc={best[2]:.5f})")

# 2. Check GL(n)-invariant Z and X for large n!
print("\n=== GL(n)-INVARIANT Z=(1-a)d0 + a*U_{F_2^n\\0}, X=(1-b)d0 + b*U_{F_2^n\\0} ===")
for n in [1, 2, 3, 5, 10, 20, 50]:
    N = 2.0 ** n
    def gl_Delta(a, b):
        # P(Z=0)=1-a, P(Z=z!=0)=a/(N-1)
        # P(X=0)=1-b, P(X=x!=0)=b/(N-1)
        pZ0, pZ1 = 1 - a, a / (N - 1)
        pX0, pX1 = 1 - b, b / (N - 1)
        def h_gl(p0, p1):
            res = 0.0
            if p0 > 1e-300: res -= p0 * np.log2(p0)
            if p1 > 1e-300: res -= (N - 1) * p1 * np.log2(p1)
            return res
        hZ = h_gl(pZ0, pZ1)
        # Z1 + Z2:
        q0 = pZ0**2 + (N - 1) * pZ1**2
        q1 = (1 - q0) / (N - 1)
        hT = h_gl(q0, q1)
        k = hT - hZ
        if k <= 1e-14: return 0.0
        # Z1 + X:
        r0 = pZ0 * pX0 + (N - 1) * pZ1 * pX1
        r1 = (1 - r0) / (N - 1)
        hZX = h_gl(r0, r1)
        # Z1 + Z2 + X:
        s0 = q0 * pX0 + (N - 1) * q1 * pX1
        s1 = (1 - s0) / (N - 1)
        hTX = h_gl(s0, s1)
        # Joint (U, V) = (Z1 + X, Z2 + X):
        # By GL(n) symmetry, there are 5 orbits of pairs (u, v):
        # 1. u = 0, v = 0 (count 1):
        #    P(0, 0) = sum_x pX(x) pZ(x)^2 = pX0*pZ0^2 + (N-1)*pX1*pZ1^2
        p_00 = pX0 * (pZ0**2) + (N - 1) * pX1 * (pZ1**2)
        # 2. u = 0, v != 0 (count N-1):
        #    P(0, v) = pX(0)*pZ(0)*pZ(v) + pX(v)*pZ(v)*pZ(0) + (N-2)*pX1*pZ1^2
        p_01 = pX0 * pZ0 * pZ1 + pX1 * pZ1 * pZ0 + (N - 2) * pX1 * (pZ1**2)
        # 3. u != 0, v = 0 (count N-1): same as p_01
        # 4. u = v != 0 (count N-1):
        #    P(u, u) = pX(0)*pZ(u)^2 + pX(u)*pZ(0)^2 + (N-2)*pX1*pZ1^2
        p_uu = pX0 * (pZ1**2) + pX1 * (pZ0**2) + (N - 2) * pX1 * (pZ1**2)
        # 5. u != v, both != 0 (count (N-1)(N-2)):
        #    P(u, v) = pX(0)*pZ1^2 + pX(u)*pZ0*pZ1 + pX(v)*pZ1*pZ0 + (N-3)*pX1*pZ1^2
        p_uv = pX0 * (pZ1**2) + 2 * pX1 * pZ0 * pZ1 + max(0.0, N - 3) * pX1 * (pZ1**2)
        h_joint = 0.0
        for cnt, pr in [(1, p_00), (2 * (N - 1), p_01), (N - 1, p_uu), ((N - 1) * (N - 2), p_uv)]:
            if cnt > 0 and pr > 1e-300:
                h_joint -= cnt * pr * np.log2(pr)
        Delta = hTX + h_joint - 2 * hZX - hT
        return Delta / k

    best_r = -1e9
    best_ab = None
    for a in np.geomspace(1e-4, 0.99, 60):
        for b in np.geomspace(1e-4, 0.99, 60):
            r = gl_Delta(a, b)
            if r > best_r:
                best_r = r
                best_ab = (a, b)
    res = minimize(lambda x: -gl_Delta(x[0], x[1]) if 1e-8 < x[0] < 1-1e-8 and 1e-8 < x[1] < 1-1e-8 else 10.0,
                   best_ab, method="Nelder-Mead", options={"xatol": 1e-10, "fatol": 1e-12})
    if -res.fun > best_r:
        best_r = -res.fun
        best_ab = tuple(res.x)
    print(f"  n={n:2d}: max GL(n) Delta/k = {best_r:.10f} at a={best_ab[0]:.6f}, b={best_ab[1]:.6f}")
