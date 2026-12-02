#!/usr/bin/env python3
"""
Generalized Multi-Auxiliary-Receiver Csiszar-Sum Flow LP with Individual-Message Edge Sinks (f, g, s, t).

For any finite channel dictionary V = {Y, Z, A_1, ..., A_m} and any directed edge (u, v) with
hybrid W_{uv,i} = (u^{i-1}, v_{i+1}^n), we include:
  - Joint sink weights mu_u >= 0: I(M1; u^n) + I(M2; u^n) <= sum_i I(X_i; u_i) - Sigma_u
  - Edge flows for message r in {1, 2} with parameters (f, g, s, t) >= 0 (g in R):
      f [I(M_r; u^n) - I(M_r; v^n)] + s I(M_r; u^n) + t I(M_r; v^n)
      <= sum_i [ (g+s) I(W;u) + (t-g) I(W;v) + (f+s) I(M_r;u|W) + (t-f) I(M_r;v|W) ]
         - (g+s) Sigma_u + (g-t) Sigma_v
  with exact single-letter upper bound at t=1/2:
      (g+s) I_u + (t-g) I_v + C[ (f-g)(I_u - I_v) + C[ (f-t) I_v - (f+s) I_u ] ].

Because this cost is positively homogeneous and convex in (f, g, s, t), we discretize ray
directions (f, g, s, t) and solve the exact global LP!
"""
import numpy as np
from scipy.optimize import linprog
import time


def h(p):
    p = np.clip(p, 0.0, 1.0)
    out = np.zeros_like(p, dtype=float)
    m = (p > 0) & (p < 1)
    q = p[m]
    out[m] = -(q * np.log2(q) + (1 - q) * np.log2(1 - q))
    return out


def hs(x):
    return float(h(np.array([x]))[0])


def run_generalized_flow_lp(N=2001):
    t0 = time.time()
    t = np.sin(np.linspace(0, np.pi / 2, N)) ** 2
    t[0], t[-1], t[(N - 1) // 2] = 0.0, 1.0, 0.5
    mid = (N - 1) // 2

    def hull(f):
        hx = np.empty(N)
        hy = np.empty(N)
        k = 0
        for i in range(N):
            xi, yi = t[i], f[i]
            while k >= 2 and (hx[k - 1] - hx[k - 2]) * (yi - hy[k - 2]) >= (hy[k - 1] - hy[k - 2]) * (xi - hx[k - 2]):
                k -= 1
            hx[k] = xi
            hy[k] = yi
            k += 1
        return np.interp(t, hx[:k], hy[:k])

    def IJ(a0, a1):
        return h((1 - t) * a0 + t * a1) - (1 - t) * hs(a0) - t * hs(a1)

    # Rich channel dictionary: Y, Z, optimal BSC, GLN G*/K*, our new G_new/K_new, and grid of asymmetric channels
    chans = [
        ("Y", IJ(0.0, 0.5)),
        ("Z", IJ(0.5, 1.0)),
        ("J*_BSC", IJ(0.18995348, 0.81004652)),
        ("G*_GLN", IJ(0.17311456, 0.79310944)),
        ("K*_GLN", IJ(0.20689056, 0.82688544)),
        ("G_new", IJ(0.17330451, 0.79332205)),
        ("K_new", IJ(0.20667795, 0.82669549)),
    ]
    pts = [
        (0.02, 0.55), (0.05, 0.62), (0.08, 0.68), (0.11, 0.72),
        (0.14, 0.76), (0.16, 0.78), (0.17, 0.79), (0.175, 0.795),
        (0.18, 0.80), (0.15, 0.80), (0.12, 0.78), (0.173, 0.793),
    ]
    for a0, a1 in pts:
        chans.append((f"C({a0},{a1})", IJ(a0, a1)))
        chans.append((f"C({1-a1:.3f},{1-a0:.3f})", IJ(1 - a1, 1 - a0)))

    M = len(chans)
    I_list = [c[1] for c in chans]
    I_mid = np.array([I[mid] for I in I_list])

    # Ray templates (f, g, s, t):
    # 1. Pure telescoping (s=0, t=0, f=1): g in {0, 0.25, 0.5, 0.75, 1.0, 1.25}
    # 2. Pure individual sinks (f=0, g=0): (s=1, t=0), (s=0, t=1)
    # 3. Mixed telescoping + source sink (f=1, t=0): s in {1e-4, 3e-4, 1e-3, 3e-3, 1e-2, 0.05, 0.2, 0.5, 1.0}, g in {0.5, 1.0}
    # 4. Mixed telescoping + target sink (f=1, s=0): t in {1e-4, 3e-4, 1e-3, 1e-2, 0.05, 0.2}, g in {0.5, 0.5+t/2, 1.0}
    # 5. Mixed with both s>0 and g=f or g=f+s:
    rays = []
    for g in [0.0, 0.25, 0.5, 0.75, 1.0, 1.25]:
        rays.append((1.0, g, 0.0, 0.0))
    rays.append((0.0, 0.0, 1.0, 0.0))
    rays.append((0.0, 0.0, 0.0, 1.0))
    for s in [1e-4, 2e-4, 3.33e-4, 5e-4, 1e-3, 3e-3, 1e-2, 3e-2, 0.1, 0.3, 1.0]:
        for g in [0.0, 0.5, 1.0, 1.0 + s]:
            rays.append((1.0, g, s, 0.0))
    for tv in [1e-4, 3e-4, 1e-3, 1e-2, 0.05, 0.2]:
        for g in [0.5, 0.5 + 0.5 * tv, 1.0]:
            rays.append((1.0, g, 0.0, tv))
    # Also exact (f=1, g=0.5*(1+lam), s=0, t=0) for small lam!
    for lam in [1e-4, 1.667e-4, 2e-4, 5e-4, 1e-3, 5e-3, 0.02]:
        rays.append((1.0, 0.5 * (1 + lam), 0.0, 0.0))

    # Deduplicate rays
    rays = sorted(set((round(a, 7), round(b, 7), round(c, 7), round(d, 7)) for a, b, c, d in rays))
    nR = len(rays)

    edges = [(u, v) for u in range(M) for v in range(M) if u != v]
    E = len(edges)
    print(f"Building LP: M={M} channels, E={E} edges, nR={nR} rays -> {M + 2*E*nR} vars...")

    # By skew symmetry of the BSSC and symmetric channel dictionary, M1 and M2 can share the same cost!
    # We keep both M1 and M2 explicitly for total clarity.
    n_mu = M
    n_x = E * nR
    n_var = n_mu + 2 * n_x

    c = np.zeros(n_var)
    for u in range(M):
        c[u] = I_mid[u]

    # Precompute inner envelopes for unique (u, v, f-t, f+s) to speed up!
    inner_cache = {}
    for ei, (u, v) in enumerate(edges):
        Iu, Iv = I_list[u], I_list[v]
        D = Iu - Iv
        for ri, (fv, gv, sv, tv) in enumerate(rays):
            key = (u, v, round(fv - tv, 7), round(fv + sv, 7))
            if key not in inner_cache:
                inner_cache[key] = hull((fv - tv) * Iv - (fv + sv) * Iu)
            c_in = inner_cache[key]
            if abs(fv - gv) < 1e-12:
                c_out_mid = c_in[mid]
            else:
                c_out_mid = hull((fv - gv) * D + c_in)[mid]
            cost = (gv + sv) * I_mid[u] + (tv - gv) * I_mid[v] + c_out_mid
            c[n_mu + ei * nR + ri] = cost
            c[n_mu + n_x + ei * nR + ri] = cost

    print(f"Cost vector built in {time.time()-t0:.2f}s. Assembling sparse constraints...")
    from scipy.sparse import lil_matrix

    # Flow conservation for M1 (rows 0..M-1) and M2 (rows M..2M-1):
    # For M1: I(M1; Y^n) = sum_u mu_u I(M1; u^n) + sum_{u,v} [ f(I(M1;u^n)-I(M1;v^n)) + s I(M1;u^n) + t I(M1;v^n) ]
    # Coeff of I(M1; u^n) on RHS must equal 1[u == Y]:
    #   mu_u + sum_v (f1(u,v) + s1(u,v)) + sum_v (t1(v,u) - f1(v,u)) = 1[u == Y]
    # Note: we allow >= 1[u == Y] or == 1[u == Y]? Actually == 1[u == Y] (or >= if dropping I(M1;u^n)>=0,
    # wait: we CANNOT drop +I(M1;u^n) on LHS, we CAN add +I(M1;u^n) >= 0 to RHS! So RHS coeff >= 1[u == Y]!).
    # Let's use >= 1[u == Y] for M1 and >= 1[u == Z] for M2!
    # Wait: let's check sign! I(M1; Y^n) <= sum_u coeff_u I(M1; u^n) holds whenever coeff_Y >= 1 and coeff_u >= 0 for u != Y!
    # So A_flow @ x >= b_flow  <=>  -A_flow @ x <= -b_flow!
    #
    # Sigma balance at every vertex u (rows 2M..3M-1):
    # Total coeff of Sigma_u on RHS is:
    #   -mu_u + sum_v [ -(g1(u,v)+s1(u,v)) + (g1(v,u)-t1(v,u)) - (g2(u,v)+s2(u,v)) + (g2(v,u)-t2(v,u)) ] <= 0!
    A_ub = lil_matrix((3 * M, n_var))
    b_ub = np.zeros(3 * M)
    for u in range(M):
        # Flow M1: -coeff <= -1[u==Y]
        A_ub[u, u] = -1.0
        b_ub[u] = -1.0 if u == 0 else 0.0
        # Flow M2: -coeff <= -1[u==Z]
        A_ub[M + u, u] = -1.0
        b_ub[M + u] = -1.0 if u == 1 else 0.0
        # Sigma balance:
        A_ub[2 * M + u, u] = -1.0

    for ei, (u, v) in enumerate(edges):
        for ri, (fv, gv, sv, tv) in enumerate(rays):
            i1 = n_mu + ei * nR + ri
            i2 = n_mu + n_x + ei * nR + ri
            # M1 flow coeff at u: +(f+s), at v: +(t-f) -> negate for <=
            if fv + sv != 0:
                A_ub[u, i1] -= (fv + sv)
                A_ub[M + u, i2] -= (fv + sv)
            if tv - fv != 0:
                A_ub[v, i1] -= (tv - fv)
                A_ub[M + v, i2] -= (tv - fv)
            # Sigma balance at u: -(g+s), at v: +(g-t)
            if gv + sv != 0:
                A_ub[2 * M + u, i1] -= (gv + sv)
                A_ub[2 * M + u, i2] -= (gv + sv)
            if gv - tv != 0:
                A_ub[2 * M + v, i1] += (gv - tv)
                A_ub[2 * M + v, i2] += (gv - tv)

    print(f"Solving sparse LP ({n_var} vars, {3*M} constraints)...")
    res = linprog(c, A_ub=A_ub.tocsc(), b_ub=b_ub, bounds=(0, None), method="highs")
    print(f"Solved in {time.time()-t0:.2f}s: {res.message}")
    print(f"GLOBAL LP OPTIMUM = {res.fun:.12f}")
    x = res.x
    for u in range(M):
        if x[u] > 1e-6:
            print(f"  sink  {chans[u][0]:14s}: mu = {x[u]:.6f}")
    for ei, (u, v) in enumerate(edges):
        for ri, (fv, gv, sv, tv) in enumerate(rays):
            v1 = x[n_mu + ei * nR + ri]
            v2 = x[n_mu + n_x + ei * nR + ri]
            if v1 > 1e-6:
                print(f"  M1 {chans[u][0]:12s} -> {chans[v][0]:12s} (f={fv},g={gv},s={sv},t={tv}): w = {v1:.6f}")
            if v2 > 1e-6:
                print(f"  M2 {chans[u][0]:12s} -> {chans[v][0]:12s} (f={fv},g={gv},s={sv},t={tv}): w = {v2:.6f}")


if __name__ == "__main__":
    run_generalized_flow_lp()
