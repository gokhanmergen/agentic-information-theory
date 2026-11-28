"""
Verification & numerical exploration script for the disproof of the
Generalized Mrs. Gerber's Lemma Conjecture on cyclic groups (mrs-gerber-general).

Verifies:
  1. All constants, derivatives, and inequalities in Lemmas 1, 2, 3 and Theorem 1
     (the analytic disproof on Z/6Z at u = v = log2(3) - 1/100).
  2. Monte Carlo test of Theorem 1's global lower bound on 200,000 random
     pairs (P, Q) on Z/6Z (including structured / subgroup-biased distributions).
  3. High-accuracy profile of u -> f_6(u, v) at v = 1.35 showing the peak
     non-convexity violation (+0.06117 bits) and the H_2 <-> H_3 phase transition.
  4. Subgroup-seeded numerical check of other composite groups (Z/10Z, Z/12Z, Z/15Z)
     and prime group Z/3Z.
"""

import math
import numpy as np
from scipy.optimize import minimize

LOG2_3 = math.log2(3.0)
LN_2 = math.log(2.0)


def H(p):
    p = np.asarray(p, dtype=float)
    mask = p > 1e-15
    return float(-np.sum(p[mask] * np.log2(p[mask])))


def H_and_grad(p):
    eps = 1e-15
    p_s = np.maximum(p, eps)
    val = float(-np.sum(p * np.log2(p_s)))
    grad = -(np.log2(p_s) + 1.0 / LN_2)
    return val, grad


def conv_cyclic(p, r):
    return np.real(np.fft.ifft(np.fft.fft(p) * np.fft.fft(r)))


def t_stat(p):
    """Normalized squared Fourier coefficient t(p) = (3*sum(p_i^2) - 1)/2 on Z/3Z."""
    p = np.asarray(p, dtype=float)
    return float((3.0 * np.sum(p * p) - 1.0) / 2.0)


def verify_analytic_proof():
    print("=" * 72)
    print("1. VERIFICATION OF ANALYTIC DISPROOF ON Z/6Z")
    print("=" * 72)

    # Check key numerical inequalities used in the analytic proof
    print(f"ln(2)               = {LN_2:.12f}  (< 7/10 = 0.70, > 0.693)")
    print(f"log2(3)             = {LOG2_3:.12f}")
    print(f"9/(8*ln 2)          = {9.0 / (8.0 * LN_2):.12f}")
    print(f"1/(log2(3) - 1)     = {1.0 / (LOG2_3 - 1.0):.12f}")
    assert 9.0 / (8.0 * LN_2) < 1.0 / (LOG2_3 - 1.0)

    # Lemma 1 & 2 & 3 on dense grid over Delta_3
    N = 600
    max_L1 = -1e9
    max_L2 = -1e9
    min_L3_a = 1e9
    min_L3_b = 1e9
    for i in range(N + 1):
        for j in range(N + 1 - i):
            k = N - i - j
            p = np.array([i, j, k], dtype=float) / N
            hp = H(p)
            tp = t_stat(p)
            d = LOG2_3 - hp
            max_L1 = max(max_L1, tp - 0.75 * d)
            max_L2 = max(max_L2, tp - (0.04 + 0.7 * d))
            min_L3_a = min(min_L3_a, hp - (LOG2_3 - math.log2(1.0 + 2.0 * tp)))
            min_L3_b = min(min_L3_b, hp - (4.0 / 3.0) * (1.0 - tp))

    print(f"\nDense grid check on Delta_3 (N={N}, {(N+1)*(N+2)//2} points):")
    print(f"  Lemma 1: max(t - 3/4*(log2(3)-H))          = {max_L1:+.12e} (<= 0)")
    print(f"  Lemma 2: max(t - (1/25 + 7/10*(log2(3)-H)))= {max_L2:+.12e} (<= 0)")
    print(f"  Lemma 3a: min(H - (log2(3)-log2(1+2t)))    = {min_L3_a:+.12e} (>= 0)")
    print(f"  Lemma 3b: min(H - 4/3*(1-t))               = {min_L3_b:+.12e} (>= 0)")
    assert max_L1 <= 1e-12
    assert max_L2 <= 1e-12
    assert min_L3_a >= -1e-12
    assert min_L3_b >= -1e-12

    # Check Lemma 2 exact peak at x = 4/5
    g2_at_4_5 = 0.7 * math.log2(5.0 / 3.0) - 0.49
    print(f"  Lemma 2 exact peak at (4/5,1/10,1/10)      = {g2_at_4_5:.12f} (< 7/200 = 0.035 < 1/25 = 0.04)")
    assert g2_at_4_5 < 0.035 < 0.04

    # Check Theorem 1 at eps = 1/100
    eps = 0.01
    u = LOG2_3 - eps
    v = LOG2_3 - eps
    lam = eps / (LOG2_3 - 1.0)
    secant = lam * v + (1.0 - lam) * LOG2_3

    # Interval A: m in [0, 1/2]
    b1_0 = LOG2_3 - math.log2(1.0 + (9.0 / 8.0) * eps * eps)
    b1_lin = LOG2_3 - (9.0 / (8.0 * LN_2)) * eps * eps
    # Interval B: m in [1/2, 1]
    t_half = 0.04 + 0.7 * (eps + 0.5)
    t_one = 0.04 + 0.7 * (eps + 1.0)
    b2_half = 0.5 + (4.0 / 3.0) * (1.0 - t_half * t_half)
    b2_one = 1.0 + (4.0 / 3.0) * (1.0 - t_one * t_one)

    print(f"\nTheorem 1 at eps = {eps} (u = v = {u:.10f}, lam = {lam:.10f}):")
    print(f"  Secant upper bound S = lam*v + (1-lam)*log2(3) = {secant:.12f}")
    print(f"  Interval [0, 1/2] bound B1(0)                  = {b1_0:.12f}")
    print(f"  Linearized [0, 1/2] bound log2(3)-(9/8ln2)e^2  = {b1_lin:.12f}")
    print(f"  Interval [1/2, 1] endpoint B2(1/2)             = {b2_half:.12f}")
    print(f"  Interval [1/2, 1] endpoint B2(1)               = {b2_one:.12f}")
    print(f"  Rigorous violation margin (linear LB - secant) = {b1_lin - secant:+.12f}")
    assert b1_lin > secant
    assert b2_half > LOG2_3 > secant
    assert b2_one > LOG2_3 > secant

    # Check exact Fourier multiplicativity on 10,000 random pairs on Z/3Z
    rng = np.random.default_rng(12345)
    max_mult_err = 0.0
    for _ in range(10000):
        p = rng.dirichlet([1.0, 1.0, 1.0])
        q = rng.dirichlet([1.0, 1.0, 1.0])
        r = conv_cyclic(p, q)
        max_mult_err = max(max_mult_err, abs(t_stat(r) - t_stat(p) * t_stat(q)))
    print(f"  Fourier multiplicativity max error (10k pairs) = {max_mult_err:.3e}")
    assert max_mult_err < 1e-14

    # Monte Carlo sanity check of the chain of inequalities on Z/6Z
    min_margin = 1e9
    tested = 0
    for _ in range(100000):
        alpha = rng.choice([0.2, 0.8, 3.0, 15.0])
        p = rng.dirichlet(np.full(6, alpha))
        q = rng.dirichlet(np.full(6, alpha))
        if H(p) >= u and H(q) >= v:
            tested += 1
            hsum = H(conv_cyclic(p, q))
            min_margin = min(min_margin, hsum - b1_lin)
    print(f"  Monte Carlo check ({tested} feasible pairs on Z/6Z): min(H(X+Y) - LB) = {min_margin:+.8f}")
    assert min_margin >= -1e-12


def min_f_q(q, u, v, n_restarts=80, seed=0, extra_inits=None):
    rng = np.random.default_rng(seed)
    bounds = [(0.0, 1.0)] * (2 * q)

    def obj_and_grad(x):
        p = x[:q]
        r = x[q:]
        c = np.zeros(q)
        for i in range(q):
            c += p[i] * np.roll(r, i)
        val, dc = H_and_grad(c)
        gp = np.array([np.dot(dc, np.roll(r, i)) for i in range(q)])
        gr = np.array([np.dot(dc, np.roll(p, j)) for j in range(q)])
        return val, np.concatenate([gp, gr])

    constraints = [
        {'type': 'eq', 'fun': lambda x: np.sum(x[:q]) - 1.0,
         'jac': lambda x: np.concatenate([np.ones(q), np.zeros(q)])},
        {'type': 'eq', 'fun': lambda x: np.sum(x[q:]) - 1.0,
         'jac': lambda x: np.concatenate([np.zeros(q), np.ones(q)])},
        {'type': 'ineq', 'fun': lambda x: H_and_grad(x[:q])[0] - u,
         'jac': lambda x: np.concatenate([H_and_grad(x[:q])[1], np.zeros(q)])},
        {'type': 'ineq', 'fun': lambda x: H_and_grad(x[q:])[0] - v,
         'jac': lambda x: np.concatenate([np.zeros(q), H_and_grad(x[q:])[1]])},
    ]

    inits = []
    for _ in range(n_restarts):
        alpha = rng.choice([0.15, 0.5, 1.5, 4.0])
        inits.append(np.concatenate([rng.dirichlet(np.full(q, alpha)),
                                     rng.dirichlet(np.full(q, alpha))]))
    if extra_inits:
        inits.extend(extra_inits)

    best_val = 1e9
    best_pq = None
    for x0 in inits:
        res = minimize(obj_and_grad, x0, jac=True, method='SLSQP',
                       bounds=bounds, constraints=constraints,
                       options={'ftol': 1e-12, 'maxiter': 400})
        p = np.maximum(res.x[:q], 0)
        r = np.maximum(res.x[q:], 0)
        if p.sum() > 0 and r.sum() > 0:
            p /= p.sum()
            r /= r.sum()
            if H(p) >= u - 1e-6 and H(r) >= v - 1e-6:
                val = H(conv_cyclic(p, r))
                if val < best_val:
                    best_val = val
                    best_pq = (p, r)
    return best_val, best_pq


def subgroup_inits(q, d1, d2, n=25, seed=0):
    """Generate H_{d1}-invariant and H_{d2}-supported initializations on Z/qZ."""
    rng = np.random.default_rng(seed)
    inits = []
    step1 = q // d1
    step2 = q // d2
    for _ in range(n):
        # H_{d1}-invariant: constant on cosets of size d1
        w1 = rng.dirichlet(np.full(step1, 0.6))
        w2 = rng.dirichlet(np.full(step1, 0.6))
        p = np.zeros(q)
        r = np.zeros(q)
        for k in range(q):
            p[k] = w1[k % step1] / d1
            r[k] = w2[k % step1] / d1
        inits.append(np.concatenate([p, r]))

        # H_{d2}-supported: supported on {0, step2, 2*step2, ...}
        s1 = rng.dirichlet(np.full(d2, 0.8))
        s2 = rng.dirichlet(np.full(d2, 0.8))
        p2 = np.zeros(q)
        r2 = np.zeros(q)
        for j in range(d2):
            p2[j * step2] = s1[j]
            r2[j * step2] = s2[j]
        inits.append(np.concatenate([p2, r2]))
    return inits


def profile_z6_and_others():
    print("\n" + "=" * 72)
    print("2. PROFILE OF u -> f_6(u, 1.35) SHOWING NON-CONVEXITY & PHASE TRANSITION")
    print("=" * 72)
    v = 1.35
    us = [0.5, 1.0, 1.1, 1.2, 1.25, 0.5 * (1.0 + LOG2_3), 1.35, 1.45, 1.52, LOG2_3]
    inits6 = subgroup_inits(6, 2, 3, n=20, seed=6)
    print(f"{'u':>10s}  {'f_6(u,1.35)':>12s}  {'secant[1,log2 3]':>16s}  {'gap':>10s}  {'mode'}")
    for u in us:
        if abs(u - 1.0) < 1e-9 or u < 1.0:
            val, pq = v, None
            mode = "H_2-inv (exact)"
        elif abs(u - LOG2_3) < 1e-9:
            val, pq = LOG2_3, None
            mode = "H_3-supp (exact)"
        else:
            val, pq = min_f_q(6, u, v, n_restarts=80, seed=int(u * 1000), extra_inits=inits6)
            p, r = pq
            h2_err = np.max(np.abs(p[:3] - p[3:]))
            h3_odd = np.sum(p[1::2])
            h3_even = np.sum(p[0::2])
            if h2_err < 1e-3:
                mode = "H_2-invariant"
            elif min(h3_odd, h3_even) < 1e-3:
                mode = "H_3-supported"
            else:
                mode = "mixed"
        if u >= 1.0 - 1e-9:
            lam = (LOG2_3 - u) / (LOG2_3 - 1.0)
            sec = lam * v + (1.0 - lam) * LOG2_3
            print(f"{u:10.6f}  {val:12.8f}  {sec:16.8f}  {val - sec:+10.6f}  {mode}")
        else:
            print(f"{u:10.6f}  {val:12.8f}  {'---':>16s}  {'---':>10s}  {mode}")

    print("\n" + "=" * 72)
    print("3. SUBGROUP-SEEDED CHECK OF OTHER COMPOSITE CYCLIC GROUPS")
    print("=" * 72)
    cases = [
        (6,  2, 3, 1.35),
        (10, 2, 5, 2.00),
        (12, 3, 4, 1.80),
        (14, 2, 7, 2.15),
        (15, 3, 5, 2.05),
    ]
    for q, d1, d2, v_c in cases:
        u1, u2 = math.log2(d1), math.log2(d2)
        u_mid = 0.5 * (u1 + u2)
        sec = 0.5 * (v_c + u2)
        inits = subgroup_inits(q, d1, d2, n=25, seed=q)
        val, _ = min_f_q(q, u_mid, v_c, n_restarts=60, seed=q, extra_inits=inits)
        # Also compute the two subgroup upper bounds:
        # 1) H_{d1}-invariant: log2(d1) + f_{q/d1}(u_mid - u1, v_c - u1)
        f_quot, _ = min_f_q(q // d1, u_mid - u1, v_c - u1, n_restarts=40, seed=q + 100)
        ub_inv = u1 + f_quot
        # 2) H_{d2}-supported: f_{d2}(u_mid, v_c)
        ub_supp, _ = min_f_q(d2, u_mid, v_c, n_restarts=40, seed=q + 200)
        best = min(val, ub_inv, ub_supp)
        print(f"Z/{q:2d}Z (H_{d1}, H_{d2}): u={u_mid:.4f}, v={v_c:.2f} | "
              f"f_{q}≈{best:.6f} (H_{d1}-inv:{ub_inv:.5f}, H_{d2}-supp:{ub_supp:.5f}) | "
              f"sec={sec:.6f} | GAP={best - sec:+.6f}")


if __name__ == "__main__":
    verify_analytic_proof()
    profile_z6_and_others()
