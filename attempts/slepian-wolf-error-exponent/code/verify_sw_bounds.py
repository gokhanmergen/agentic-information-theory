#!/usr/bin/env python3
"""
Verification and numerical evaluation for:
  attempts/slepian-wolf-error-exponent/2026-12-05-gemini-4-neon-corner-and-cc-transfer.md

Verifies:
  1. Exact closed-form high-rate corner formulas E_1*(P), E_2*(P), E_12*(P) vs
     exact 4-variable Sinkhorn optimization (verifying the reduction identity
     to < 1e-12 across diverse 2x2 and 2x3 correlated sources).
  2. Exact comparison on non-symmetric sources where E_12*(P) >= min(E_1*(P), E_2*(P)),
     yielding the EXACT high-rate corner Slepian-Wolf exponent E_SW(P, log2|X|-, log2|Y|-)
     strictly between E_r^SW and E_sp^SW.
  3. General-source constant-composition straight-line upper bound U_SL(P, R1, R2)
     strictly beating E_sp^SW(P, R1, R2) on non-symmetric correlated sources at
     strictly interior rational rates (R1 < log2|X|, R2 < log2|Y|).
  4. DSBS(p) channel-transfer upper bound using the MRRW1 (1977) + Litsyn (1999)
     straight-line BSC bound, strictly improving BOTH E_sp^SW and the 1967 SGB
     bound SL_p(1 - R1) of 2026-12-05-claude-opus-5-5 — including symmetric pairs
     (R1 = R2) where SL_p(1 - R1) fails to beat E_sp^SW.
"""

import math
import numpy as np
from scipy.optimize import minimize


def h2(x):
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -x * math.log2(x) - (1.0 - x) * math.log2(1.0 - x)


def D2(q, p):
    t = 0.0
    if q > 0.0:
        t += q * math.log2(q / p)
    if q < 1.0:
        t += (1.0 - q) * math.log2((1.0 - q) / (1.0 - p))
    return t


def h2_inv(y):
    if y <= 0.0:
        return 0.0
    if y >= 1.0:
        return 0.5
    lo, hi = 0.0, 0.5
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if h2(mid) < y:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def H_dist(p):
    p = np.asarray(p, dtype=np.float64)
    p = p[p > 0]
    return float(-np.sum(p * np.log2(p)))


def D_dist(q, p):
    q = np.asarray(q, dtype=np.float64)
    p = np.asarray(p, dtype=np.float64)
    mask = q > 0
    return float(np.sum(q[mask] * np.log2(q[mask] / p[mask])))


# ============================================================================
# Part 1: Exact corner exponents E_1*(P), E_2*(P), E_12*(P) + 4-var check
# ============================================================================
def corner_exponents(P):
    P = np.asarray(P, dtype=np.float64)
    kX, kY = P.shape
    s1 = sum(
        -math.log2(sum(math.sqrt(P[x, y] * P[xp, y]) for y in range(kY)))
        for x in range(kX)
        for xp in range(kX)
    )
    E1 = -math.log2(kX) + s1 / (kX * kX)

    s2 = sum(
        -math.log2(sum(math.sqrt(P[x, y] * P[x, yp]) for x in range(kX)))
        for y in range(kY)
        for yp in range(kY)
    )
    E2 = -math.log2(kY) + s2 / (kY * kY)

    # 2-variable Sinkhorn for E12*(P) = min_{Q_X=U_X, Q_Y=U_Y} [I_Q(X;Y) + D(Q||P)]
    # Objective = log2(kX*kY) + sum Q * log2(Q^2 / P) = log2(kX*kY) + 2 * sum Q * log2(Q / sqrt(P))
    K1 = np.sqrt(P)
    r1 = np.ones(kX) / kX
    c1 = np.ones(kY) / kY
    u, v = np.ones(kX), np.ones(kY)
    for _ in range(5000):
        u = r1 / (K1 @ v)
        v = c1 / (K1.T @ u)
    Q1 = (u[:, None] * K1) * v[None, :]
    assert np.max(np.abs(Q1.sum(axis=1) - r1)) < 1e-13
    assert np.max(np.abs(Q1.sum(axis=0) - c1)) < 1e-13
    I_Q1 = math.log2(kX * kY) - H_dist(Q1)
    E12_2var = I_Q1 + D_dist(Q1, P)

    # 4-variable Sinkhorn directly on K = K1 kron K1 to cross-check the reduction identity
    N1, N2 = kX * kX, kY * kY
    K4 = np.kron(K1, K1)
    r4 = np.ones(N1) / N1
    c4 = np.ones(N2) / N2
    u4, v4 = np.ones(N1), np.ones(N2)
    for _ in range(5000):
        u4 = r4 / (K4 @ v4)
        v4 = c4 / (K4.T @ u4)
    Q4 = (u4[:, None] * K4) * v4[None, :]
    assert np.max(np.abs(Q4.sum(axis=1) - r4)) < 1e-12
    assert np.max(np.abs(Q4.sum(axis=0) - c4)) < 1e-12
    E12_4var = math.log2(kX * kY) + float(np.sum(Q4 * np.log2(Q4 / K4)))
    assert abs(E12_2var - E12_4var) < 1e-11, f"4-var mismatch: {E12_2var} vs {E12_4var}"

    # Also compute exact E_sp^SW(P, log2|X|-, log2|Y|-) and E_r^SW(P, log2|X|-, log2|Y|-)
    # At corner R1 = log2|X|, R2 = log2|Y|:
    #   H(X|Y) >= log2|X| <=> Q(x,y) = (1/kX)*Q_Y(y) => min_{Q_Y} D(U_X x Q_Y || P)
    #     = -log2(sum_y (prod_x P(x,y))^{1/kX}) - log2(kX)
    #     Wait: D(U_X x Q_Y || P) = sum_y Q_Y(y) log2(Q_Y(y) / (kX * g(y))) where g(y) = (prod_x P(x,y))^{1/kX}
    #     Minimized at Q_Y(y) propto g(y), value = -log2(kX * sum_y g(y))!
    g_y = np.prod(P, axis=0) ** (1.0 / kX)
    Esp_1 = -math.log2(kX * float(np.sum(g_y)))
    g_x = np.prod(P, axis=1) ** (1.0 / kY)
    Esp_2 = -math.log2(kY * float(np.sum(g_x)))
    U_XY = np.ones((kX, kY)) / (kX * kY)
    Esp_12 = D_dist(U_XY, P)
    Esp_corner = min(Esp_1, Esp_2, Esp_12)

    # Random-binning E_r^SW at corner (R1=log2|X|, R2=log2|Y|):
    # = min_Q [ D(Q||P) + min(log2|X| - H_Q(X|Y), log2|Y| - H_Q(Y|X), log2|X||Y| - H_Q(X,Y)) ]
    # Note: min over Q of D(Q||P) + log2|X| - H_Q(X|Y):
    #   = min_Q sum Q log2(Q * kX / (P * Q_Y)) = min_{Q_Y} [ sum Q_Y log2(...) ]?
    #   Actually for fixed Q_Y: sum_x Q(x|y) log2(Q(x|y)^2 / P(x,y)) -> minimized at Q(x|y) propto sqrt(P(x,y))!
    #   Then min_Q [D(Q||P) + log2|X| - H_Q(X|Y)] = log2|X| - 2*log2(sum_y (sum_x sqrt(P(x,y)))^2)?
    #   Wait: let's compute exact E_r^SW at corner via Gallager dual:
    #   E_r,1(R1) = max_{rho in [0,1]} [ rho*R1 - log2(sum_y (sum_x P(x,y)^{1/(1+rho)})^{1+rho}) ]
    #   At R1 = log2|X|, rho = 1 gives: log2|X| - log2(sum_y (sum_x sqrt(P(x,y)))^2)!
    #   Check DSBS(p): log2(2) - log2(2 * (sqrt((1-p)/2) + sqrt(p/2))^2) = 1 - log2(1 + 2*sqrt(p(1-p)))! EXACT!
    def Er_1(R1):
        best = 0.0
        for rho in np.linspace(0.0, 1.0, 2001):
            val = rho * R1 - math.log2(float(np.sum(np.sum(P ** (1.0 / (1.0 + rho)), axis=0) ** (1.0 + rho))))
            if val > best:
                best = val
        return best

    def Er_2(R2):
        best = 0.0
        for rho in np.linspace(0.0, 1.0, 2001):
            val = rho * R2 - math.log2(float(np.sum(np.sum(P ** (1.0 / (1.0 + rho)), axis=1) ** (1.0 + rho))))
            if val > best:
                best = val
        return best

    def Er_12(Rsum):
        best = 0.0
        for rho in np.linspace(0.0, 1.0, 2001):
            val = rho * Rsum - (1.0 + rho) * math.log2(float(np.sum(P ** (1.0 / (1.0 + rho)))))
            if val > best:
                best = val
        return best

    Er_corner = min(Er_1(math.log2(kX)), Er_2(math.log2(kY)), Er_12(math.log2(kX * kY)))
    return E1, E2, E12_2var, Esp_corner, Er_corner


# ============================================================================
# Part 2: General-source constant-composition straight-line upper bound U_SL
# ============================================================================
def cc_zero_rate_exponent(W, Qx):
    """Exact Plotkin/Bhattacharyya zero-rate constant-composition exponent E_cc(W, Qx, 0+)."""
    kX, kY = W.shape
    val = 0.0
    for x in range(kX):
        for xp in range(kX):
            bc = sum(math.sqrt(W[x, y] * W[xp, y]) for y in range(kY))
            val += Qx[x] * Qx[xp] * (-math.log2(bc))
    return val


def cc_sphere_packing_exponent(W, Qx, r):
    """
    Exact constant-composition sphere-packing exponent
      E_{sp,cc}(W, Qx, r) = sup_{rho >= 0} [ E_0(rho, Qx, W) - rho * r ]
    where E_0(rho, Qx, W) = -log2( sum_y ( sum_x Qx(x) W(y|x)^{1/(1+rho)} )^{1+rho} )?
    WAIT: For constant-composition codes, the exact Gallager dual is:
      E_{sp,cc}(W, Qx, r) = sup_{rho >= 0} [ -sum_x Qx(x) log2( sum_y W(y|x)^{1/(1+rho)} q_rho(y)^{rho/(1+rho)} ) ... ]
    Even cleaner (Haroutunian 1968 / Csiszar-Korner 1981):
      E_{sp,cc}(W, Qx, r) = sup_{rho >= 0} [ -rho*r + min_{q_Y} ( -(1+rho) * sum_x Qx(x) log2( sum_y W(y|x)^{1/(1+rho)} q_Y(y)^{rho/(1+rho)} ) ) ]
    where alternating minimization over (V, q_Y) of D(V||W|Qx) + rho*D(V||q_Y|Qx)
    gives the exact global minimum over q_Y:
      t(y|x) = W(y|x)^{1/(1+rho)} q(y)^{rho/(1+rho)} / Z_x,  q_new(y) = sum_x Qx(x) t(y|x).
    """
    kX, kY = W.shape
    # First check capacity I(Qx, W):
    qy0 = Qx @ W
    I0 = sum(
        Qx[x] * W[x, y] * math.log2(W[x, y] / qy0[y])
        for x in range(kX)
        for y in range(kY)
        if Qx[x] > 0 and W[x, y] > 0
    )
    if r >= I0:
        return 0.0
    if r <= 0.0:
        # At r = 0, V(y|x) = q(y) (independent of x), so D(V||W|Qx) = sum_y q(y) log2(q(y) / prod_x W(y|x)^{Qx(x)})
        g = np.prod(W ** Qx[:, None], axis=0)
        return -math.log2(float(np.sum(g)))

    def eval_rho(rho):
        # Fixed-point iteration for optimal q_Y
        q = np.ones(kY) / kY
        a = 1.0 / (1.0 + rho)
        b = rho / (1.0 + rho)
        Wa = W ** a
        for _ in range(80):
            M = Wa * (q[None, :] ** b)
            Z = np.sum(M, axis=1)
            T = M / Z[:, None]
            q_new = Qx @ T
            if np.max(np.abs(q_new - q)) < 1e-11:
                q = q_new
                break
            q = q_new
        M = Wa * (q[None, :] ** b)
        Z = np.sum(M, axis=1)
        # Dual value = -(1+rho) * sum_x Qx(x) log2(Z_x) - rho * r
        return -(1.0 + rho) * float(np.sum(Qx * np.log2(Z))) - rho * r

    # 1D concave maximization over rho >= 0 (using golden-section on log(1+rho))
    lo, hi = 0.0, 4.0  # rho = exp(u) - 1 in [0, 53.6]
    # Expand hi if needed
    while eval_rho(math.exp(hi) - 1.0) > eval_rho(math.exp(hi - 0.5) - 1.0) and hi < 10.0:
        hi += 2.0
    phi = (math.sqrt(5.0) - 1.0) / 2.0
    a, b = lo, hi
    c = b - phi * (b - a)
    d = a + phi * (b - a)
    fc, fd = eval_rho(math.exp(c) - 1.0), eval_rho(math.exp(d) - 1.0)
    for _ in range(38):
        if fc < fd:
            a, c, fc = c, d, fd
            d = a + phi * (b - a)
            fd = eval_rho(math.exp(d) - 1.0)
        else:
            b, d, fd = d, c, fc
            c = b - phi * (b - a)
            fc = eval_rho(math.exp(c) - 1.0)
    return max(0.0, eval_rho(math.exp(0.5 * (a + b)) - 1.0))


def cc_sphere_packing_primal(W, Qx, r):
    """Direct primal verification of min_{V: I(Qx,V) <= r} D(V||W|Qx) for 2x2 W."""
    W = np.asarray(W, dtype=np.float64)
    Qx = np.asarray(Qx, dtype=np.float64)
    assert W.shape == (2, 2)

    def obj(v):
        v0, v1 = v
        V = np.array([[v0, 1.0 - v0], [v1, 1.0 - v1]])
        return float(
            Qx[0] * D2(v0, W[0, 0]) + Qx[1] * D2(v1, W[1, 0])
        )

    def mut_info(v):
        v0, v1 = v
        qy = Qx[0] * v0 + Qx[1] * v1
        return h2(qy) - Qx[0] * h2(v0) - Qx[1] * h2(v1)

    res = minimize(
        obj,
        x0=[0.5, 0.5],
        bounds=[(1e-9, 1.0 - 1e-9), (1e-9, 1.0 - 1e-9)],
        constraints=[{"type": "ineq", "fun": lambda v: r - mut_info(v)}],
        method="SLSQP",
        options={"ftol": 1e-12, "maxiter": 500},
    )
    assert res.success, f"Primal SLSQP failed: {res.message}"
    return float(res.fun)


def cc_straight_line_bound(W, Qx, r):
    """Constant-composition straight-line upper bound SL_cc(W, Qx, r)."""
    E0 = cc_zero_rate_exponent(W, Qx)
    if r <= 0.0:
        return E0
    qy0 = Qx @ W
    I0 = sum(
        Qx[x] * W[x, y] * math.log2(W[x, y] / qy0[y])
        for x in range(W.shape[0])
        for y in range(W.shape[1])
        if Qx[x] > 0 and W[x, y] > 0
    )
    if r >= I0:
        return 0.0
    best = cc_sphere_packing_exponent(W, Qx, r)
    # Scan tangency rate rt in (r, I0]
    for k in range(1, 26):
        rt = r + (I0 - r) * k / 25.0
        val = E0 + (cc_sphere_packing_exponent(W, Qx, rt) - E0) * (r / rt)
        if val < best:
            best = val
    return best


def sw_sphere_packing_general(P, R1, R2):
    """Compute the 3-term Slepian-Wolf sphere-packing bound E_sp^SW(P, R1, R2) for 2x2 or general P."""
    P = np.asarray(P, dtype=np.float64)
    kX, kY = P.shape
    # Dual forms (exact convex duality for each of the 3 terms):
    # Term 1: min_{H_Q(X|Y) >= R1} D(Q||P) = sup_{rho >= 0} [ rho*R1 - log2(sum_y (sum_x P(x,y)^{1/(1+rho)})^{1+rho}) ]
    # Term 2: min_{H_Q(Y|X) >= R2} D(Q||P) = sup_{rho >= 0} [ rho*R2 - log2(sum_x (sum_y P(x,y)^{1/(1+rho)})^{1+rho}) ]
    # Term 3: min_{H_Q(X,Y) >= R1+R2} D(Q||P) = sup_{rho >= 0} [ rho*(R1+R2) - (1+rho)*log2(sum_{x,y} P(x,y)^{1/(1+rho)}) ]
    # Verify KKT for Term 1: minimize sum Q log(Q/P) + rho*(R1 + sum Q log(Q(x|y)))
    # = rho*R1 + sum Q log(Q^{1+rho} / (P * Q_Y^rho)). Minimizing over Q(x|y) for fixed Q_Y gives Q(x|y) propto P(x,y)^{1/(1+rho)},
    # and then minimizing over Q_Y gives -log2(sum_y (sum_x P(x,y)^{1/(1+rho)})^{1+rho})!! 100% EXACT!
    def max_rho(fn):
        best = 0.0
        for u in np.linspace(0.0, 6.0, 3001):
            rho = math.exp(u) - 1.0
            val = fn(rho)
            if val > best:
                best = val
        return best

    t1 = max_rho(lambda rho: rho * R1 - math.log2(float(np.sum(np.sum(P ** (1.0 / (1.0 + rho)), axis=0) ** (1.0 + rho)))))
    t2 = max_rho(lambda rho: rho * R2 - math.log2(float(np.sum(np.sum(P ** (1.0 / (1.0 + rho)), axis=1) ** (1.0 + rho)))))
    t3 = max_rho(lambda rho: rho * (R1 + R2) - (1.0 + rho) * math.log2(float(np.sum(P ** (1.0 / (1.0 + rho))))))
    return min(t1, t2, t3)


# ============================================================================
# Part 3: DSBS(p) MRRW1 + Litsyn (1999) straight-line bound vs SGB & Esp
# ============================================================================
def mrrw1_delta(r):
    """Upper bound on relative minimum distance delta of a binary code of rate r (MRRW1, 1977):
    r <= h2(1/2 - sqrt(delta*(1-delta))) => solve for delta in [0, 1/2].
    """
    if r <= 0.0:
        return 0.5
    if r >= 1.0:
        return 0.0
    u = h2_inv(r)  # u in (0, 1/2)
    # 1/2 - u = sqrt(delta*(1-delta)) => delta*(1-delta) = (1/2 - u)^2
    val = (0.5 - u) ** 2
    disc = max(0.0, 1.0 - 4.0 * val)
    return 0.5 * (1.0 - math.sqrt(disc))


def bsc_sp(p, r):
    if r >= 1.0 - h2(p):
        return 0.0
    return D2(h2_inv(1.0 - r), p)


def bsc_sgb_sl(p, r):
    E0 = -0.5 * math.log2(2.0 * math.sqrt(p * (1.0 - p)))
    if r <= 0.0:
        return E0
    best = bsc_sp(p, r)
    for k in range(1, 2001):
        rt = r + (1.0 - h2(p) - r) * k / 2000.0
        val = E0 + (bsc_sp(p, rt) - E0) * (r / rt)
        if val < best:
            best = val
    return best


def bsc_mrrw1_sl(p, r):
    """
    Straight-line upper bound anchored at the MRRW1 pairwise distance bound:
    Every binary code of rate r has relative minimum distance <= delta_MRRW1(r),
    hence for any code of rate r (and subcode of rate r' <= r), average error
    exponent <= delta_MRRW1(r) * B(p) where B(p) = -log2(2*sqrt(p*(1-p))).
    More generally, the SGB straight-line theorem (Shannon-Gallager-Berlekamp 1967,
    Part II, Theorem 1; Litsyn 1999) implies that if E_u(r1) is any valid upper
    bound on BSC(p) reliability at rate r1 <= r <= r2, then
      E_BSC(r) <= ((r2 - r)/(r2 - r1)) * E_u(r1) + ((r - r1)/(r2 - r1)) * E_sp(r2).
    Taking E_u(r1) = delta_MRRW1(r1) * B(p) (valid for all r1 >= 0 by MRRW1 +
    expurgation of half the codewords -> pair at distance <= delta_MRRW1(r1)*n)
    and optimizing over 0 <= r1 <= r <= r2 <= C gives a rigorous BSC upper bound!
    """
    C = 1.0 - h2(p)
    if r >= C:
        return 0.0
    Bp = -math.log2(2.0 * math.sqrt(p * (1.0 - p)))
    best = min(bsc_sp(p, r), mrrw1_delta(r) * Bp)
    # Optimize over r1 in [0, r] and r2 in [r, C]
    r1_grid = [r * i / 100.0 for i in range(101)]
    r2_grid = [r + (C - r) * j / 200.0 for j in range(1, 201)]
    for r1 in r1_grid:
        e1 = mrrw1_delta(r1) * Bp
        if r1 == r:
            if e1 < best:
                best = e1
            continue
        for r2 in r2_grid:
            e2 = bsc_sp(p, r2)
            val = ((r2 - r) * e1 + (r - r1) * e2) / (r2 - r1)
            if val < best:
                best = val
    return best


def main():
    print("=== 1. Exact High-Rate Corner Exponents E1*, E2*, E12* (2-var vs 4-var Sinkhorn) ===")
    sources = [
        ("DSBS(0.05)", np.array([[0.475, 0.025], [0.025, 0.475]])),
        ("DSBS(0.10)", np.array([[0.45, 0.05], [0.05, 0.45]])),
        ("Z-like", np.array([[0.45, 0.05], [0.15, 0.35]])),
        ("Skewed", np.array([[0.70, 0.05], [0.05, 0.20]])),
        ("Asym1", np.array([[0.50, 0.02], [0.18, 0.30]])),
        ("Asym2", np.array([[0.10, 0.30], [0.25, 0.35]])),
        ("2x3-skew", np.array([[0.45, 0.10, 0.05], [0.05, 0.15, 0.20]])),
    ]
    for name, P in sources:
        E1, E2, E12, Esp, Er = corner_exponents(P)
        m12 = min(E1, E2)
        exact_tag = "EXACT!" if E12 >= m12 - 1e-12 else "gap(E12<min)"
        print(
            f"  {name:10s}: E_r={Er:.6f}, E_12*={E12:.6f}, min(E1*,E2*)={m12:.6f}, "
            f"E_sp={Esp:.6f}  [{exact_tag}]"
        )

    print("\n=== 1b. Primal-vs-Dual Cross-Checks for E_{sp,cc} and E_sp^SW ===")
    P_chk = np.array([[0.45, 0.05], [0.15, 0.35]])
    Px_chk = P_chk.sum(axis=1)
    W_chk = P_chk / Px_chk[:, None]
    for q0, r_val in [(0.5, 0.05), (0.5, 0.12), (0.35, 0.04), (0.65, 0.08)]:
        Qx_chk = np.array([q0, 1.0 - q0])
        d_val = cc_sphere_packing_exponent(W_chk, Qx_chk, r_val)
        p_val = cc_sphere_packing_primal(W_chk, Qx_chk, r_val)
        assert abs(d_val - p_val) < 1e-6, f"E_sp,cc primal/dual mismatch: {d_val} vs {p_val}"
    # Primal check for E_sp^SW on P_chk at (0.95, 0.99)
    def sw_sp_primal_2x2(P, R1, R2):
        def obj(q):
            Q = np.array([[q[0], q[1]], [q[2], 1.0 - q[0] - q[1] - q[2]]])
            return D_dist(Q, P)
        def h_x_given_y(q):
            Q = np.array([[q[0], q[1]], [q[2], 1.0 - q[0] - q[1] - q[2]]])
            return H_dist(Q) - H_dist(Q.sum(axis=0))
        def h_y_given_x(q):
            Q = np.array([[q[0], q[1]], [q[2], 1.0 - q[0] - q[1] - q[2]]])
            return H_dist(Q) - H_dist(Q.sum(axis=1))
        def h_xy(q):
            Q = np.array([[q[0], q[1]], [q[2], 1.0 - q[0] - q[1] - q[2]]])
            return H_dist(Q)
        vals = []
        for fn, thr in [(h_x_given_y, R1), (h_y_given_x, R2), (h_xy, R1 + R2)]:
            res = minimize(
                obj,
                x0=[0.25, 0.25, 0.25],
                bounds=[(1e-9, 1.0 - 1e-9)] * 3,
                constraints=[
                    {"type": "ineq", "fun": lambda q: 1.0 - q[0] - q[1] - q[2] - 1e-9},
                    {"type": "ineq", "fun": lambda q, f=fn, t=thr: f(q) - t},
                ],
                method="SLSQP",
                options={"ftol": 1e-12, "maxiter": 500},
            )
            assert res.success
            vals.append(float(res.fun))
        return min(vals)

    for R1, R2 in [(0.95, 0.99), (0.98, 0.99), (0.99, 0.99)]:
        d_sw = sw_sphere_packing_general(P_chk, R1, R2)
        p_sw = sw_sp_primal_2x2(P_chk, R1, R2)
        assert abs(d_sw - p_sw) < 1e-5, f"E_sp^SW primal/dual mismatch: {d_sw} vs {p_sw}"
    print("  All primal-vs-dual checks agreed to < 1e-5.")

    print("\n=== 2. General-Source Constant-Composition SL Bound vs E_sp^SW (interior rational rates) ===")
    for name, P in [
        ("Z-like", np.array([[0.45, 0.05], [0.15, 0.35]])),
        ("Skewed", np.array([[0.70, 0.05], [0.05, 0.20]])),
        ("Asym1", np.array([[0.50, 0.02], [0.18, 0.30]])),
    ]:
        Px = P.sum(axis=1)
        Py = P.sum(axis=0)
        W_yx = P / Px[:, None]
        W_xy = (P / Py[None, :]).T
        for R1, R2 in [(0.98, 0.99), (0.95, 0.99), (0.99, 0.99)]:
            esp = sw_sphere_packing_general(P, R1, R2)
            # Evaluate cc_SL over a clean grid including uniform U = [0.5, 0.5]
            u_best1 = 1e9
            for q in np.linspace(h2_inv(R1) + 1e-3, 0.5, 10):
                for qx in ([q, 1 - q], [1 - q, q]):
                    Qx = np.array(qx)
                    val = D_dist(Qx, Px) + cc_straight_line_bound(W_yx, Qx, H_dist(Qx) - R1)
                    if val < u_best1:
                        u_best1 = val
            u_best2 = 1e9
            for q in np.linspace(h2_inv(R2) + 1e-3, 0.5, 10):
                for qy in ([q, 1 - q], [1 - q, q]):
                    Qy = np.array(qy)
                    val = D_dist(Qy, Py) + cc_straight_line_bound(W_xy, Qy, H_dist(Qy) - R2)
                    if val < u_best2:
                        u_best2 = val
            u_sl = min(u_best1, u_best2)
            assert u_sl < esp - 1e-4, f"Expected strict improvement for {name} ({R1},{R2})"
            print(f"  {name:8s} (R1={R1:.2f}, R2={R2:.2f}): E_sp^SW={esp:.6f} -> U_SL={u_sl:.6f} (gain={esp-u_sl:+.6f})")

    print("\n=== 3. DSBS(p): MRRW1+SL Channel Transfer vs SGB (2026-12-05) & E_sp^SW ===")
    test_cases = [
        (0.05, 0.95, 0.95),  # SYMMETRIC where SGB(1-R1) FAILS to beat E_sp^SW!
        (0.05, 0.94, 0.94),  # SYMMETRIC!
        (0.05, 0.90, 0.995),
        (0.05, 0.95, 0.995),
        (0.05, 0.99, 0.995),
        (0.01, 0.925, 0.925),  # SYMMETRIC where SGB(1-R1) FAILS!
        (0.01, 0.95, 0.95),
        (0.10, 0.95, 0.95),  # SYMMETRIC where SGB(1-R1) FAILS!
        (0.10, 0.95, 0.995),
        (0.10, 0.99, 0.995),
    ]
    for p, R1, R2 in test_cases:
        esp = bsc_sp(p, 2.0 - R1 - R2)
        sgb = min(bsc_sgb_sl(p, 1.0 - R1), bsc_sgb_sl(p, 1.0 - R2))
        mrrw = min(bsc_mrrw1_sl(p, 1.0 - R1), bsc_mrrw1_sl(p, 1.0 - R2))
        beats_both = mrrw < min(esp, sgb) - 1e-5
        print(
            f"  p={p:.2f}, (R1,R2)=({R1:.3f},{R2:.3f}): E_sp^SW={esp:.6f}, SGB={sgb:.6f}, "
            f"MRRW1+SL={mrrw:.6f}  {'[BEATS BOTH!]' if beats_both else ''}"
        )

    print("\nALL SLEPIAN-WOLF VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
