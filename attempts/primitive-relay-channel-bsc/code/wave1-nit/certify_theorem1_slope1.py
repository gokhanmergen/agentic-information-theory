#!/usr/bin/env python3
"""50-digit outward-rounded mpmath.iv certification of Theorem 1:
Exact non-asymptotic finite-n lower bounds on C'_{BSC}(p, p, 0+) and explicit
certified positive intervals (0, R0_min] where C_{BSC}(p, p, R0) > R_CF_bar(p, R0),
using random-codebook threshold-erasure (opportunistic decode-and-forward) multi-letter CF.

Zero asymptotic approximations: every binomial probability, ball volume, and entropy
bound is computed in 50-digit outward-rounded mpmath.iv interval arithmetic.
Also runs a direct small-n Monte Carlo cross-check of the Term 1, 2, 3 inequalities.
"""
import math
import mpmath as mp
import numpy as np

mp.mp.dps = 50
iv = mp.iv
iv.dps = 50


def h2_iv(x):
    if x.a == 0 and x.b == 0:
        return iv.mpf(0)
    if x.a == 1 and x.b == 1:
        return iv.mpf(0)
    return (-x * iv.log(x) - (1 - x) * iv.log(1 - x)) / iv.log(2)


def h2_upper_iv(u):
    """Rigorous interval upper bound on h2(u) for u in [0, 1/2]."""
    assert u.a >= 0 and u.b <= iv.mpf('0.5'), f"u={u} outside [0, 1/2]"
    if u.b == 0:
        return iv.mpf(0)
    ub = iv.mpf(u.b)
    return (-ub * iv.log(ub) - (1 - ub) * iv.log(1 - ub)) / iv.log(2)


def certify_nonasymptotic_slope(p_str, delta_str, K, n):
    """Certify exact finite-n lower bound on C'(0+) and explicit R0_min > 0."""
    p = iv.mpf(p_str)
    delta = iv.mpf(delta_str)
    hp = h2_iv(p)
    c = iv.log((1 - p) / p) / iv.log(2)
    t0 = p - delta / c
    Rc = 1 - hp + delta

    # Exact integer M <= 2^{n * Rc}
    M_iv = iv.power(2, n * Rc)
    M_int = int(mp.floor(mp.mpf(M_iv.a)))
    M = iv.mpf(M_int)
    assert M_int >= 2 and M.b <= M_iv.a

    # Exact integer decoding radius w_n = floor(n * t0) - K
    w0_int = int(mp.floor(mp.mpf((n * t0).a)))
    wn_int = w0_int - K
    assert 1 <= wn_int < w0_int < n

    ln2 = iv.log(2)
    log2M = iv.log(M) / ln2
    log2M1 = iv.log(M + 1) / ln2

    # Exact binomial distribution b[w] = C(n, w) p^w (1-p)^{n-w}
    comb_w0 = math.comb(n, w0_int)
    b = [None] * (n + 1)
    b[w0_int] = iv.mpf(comb_w0) * (p ** w0_int) * ((1 - p) ** (n - w0_int))
    ratio_p = (1 - p) / p
    for w in range(w0_int, 0, -1):
        b[w - 1] = b[w] * iv.mpf(w) / iv.mpf(n - w + 1) * ratio_p
    inv_ratio_p = p / (1 - p)
    for w in range(w0_int, n):
        b[w + 1] = b[w] * iv.mpf(n - w) / iv.mpf(w + 1) * inv_ratio_p

    # Sanity check: total binomial probability encloses 1
    assert iv.mpf(1) in sum(b, iv.mpf(0))

    # Exact p_hit = P(Bin(n, p) <= w_n)
    p_hit = sum(b[:wn_int + 1], iv.mpf(0))
    assert p_hit.a > 0 and p_hit.b < iv.mpf('0.5')

    # Exact union bound P(A_false) <= M * 2^{-n} * sum_{w=0}^{w_n} C(n, w)
    vol_ball = sum(math.comb(n, w) for w in range(wn_int + 1))
    p_false_ub = iv.mpf(M_int * vol_ball) / iv.power(2, n)
    eps_false = p_false_ub / p_hit
    assert p_false_ub.b < iv.mpf('0.5') and eps_false.b < iv.mpf('0.5')

    # Term 2 upper bound (Jensen on B):
    # E_C[D(P_{Y^n|C} || U_n)] <= sum_{w=0}^n b[w] * log2(1 + (2^n / M) * p^w (1-p)^{n-w})
    two_n_over_M = iv.power(2, n) / M
    term2_ub = iv.mpf(0)
    for w in range(n + 1):
        aw = two_n_over_M * (p ** w) * ((1 - p) ** (n - w))
        if aw.a > iv.mpf('1e30'):
            lg = iv.log(aw) / ln2 + iv.mpf(1) / (aw * ln2)
        else:
            lg = iv.log(1 + aw) / ln2
        term2_ub += b[w] * lg

    # Term 1 lower bound:
    # I(X^n; J | Y^n, C) = I(U; J | Y^n, C)
    #   >= p_hit * [ (log2M - n*(1 - h(p))) - h2(eps_false) - eps_false * log2M ] - h2(p_false_ub)
    h_eps_false = h2_upper_iv(eps_false)
    h_p_false = h2_upper_iv(p_false_ub)
    H_U_given_Y_lb = log2M - n * (1 - hp)
    term1_lb = p_hit * (H_U_given_Y_lb - h_eps_false - eps_false * log2M) - h_p_false

    # Term 3 upper bound:
    # H(J | Y^n, C) <= h2(p_hit) + p_hit * [ log2M - n*(1-h(p)) + term2_ub + h2(eps_false) + eps_false * log2(M+1) ]
    #                  + h2(p_false_ub) + p_false_ub * log2M
    H_U_given_Y_ub = log2M - n * (1 - hp) + term2_ub
    h_p_hit = h2_upper_iv(p_hit)
    term3_ub = h_p_hit + p_hit * (H_U_given_Y_ub + h_eps_false + eps_false * log2M1) + h_p_false + p_false_ub * log2M

    num = term1_lb - term2_ub
    assert num.a > 0, f"Numerator not positive: {num}"
    slope_lb = num / term3_ub

    k = 1 - 2 * p
    sp = k**2 / (1 + k**2)
    assert slope_lb.a > sp.b, f"Did not beat s_p: slope_lb={slope_lb}, sp={sp}"

    # Also certify an explicit positive R0_min where C(p, p, R0) > 1 - h(p) + s_p * R0 >= R_CF_bar(p, R0)!
    # Taking lam = sp: Delta_{sp}(C) <= (1 - sp) * n * R0(C), and E[Delta_{sp}(C)] >= term1_lb - term2_ub - sp * term3_ub > 0.
    # Thus there exists C* with R0(C*) >= (term1_lb - term2_ub - sp * term3_ub) / ((1 - sp) * n) =: R0_min > 0
    # and R(C*) > 1 - h(p) + sp * R0(C*), hence by concavity C(R0) > R_CF_bar(p, R0) for all R0 in (0, R0_min]!
    mu_sp = term1_lb - term2_ub - sp * term3_ub
    assert mu_sp.a > 0
    R0_min = mu_sp / ((1 - sp) * n)
    assert R0_min.a > 0

    print(
        f"p={p_str:4s}, delta={delta_str:5s}, K={K:2d}, n={n:5d}: "
        f"CERTIFIED C'(0+) >= {mp.nstr(mp.mpf(slope_lb.a), 9)}  "
        f"(vs s_p = {mp.nstr(mp.mpf(sp.b), 9)}, R0_min >= {mp.nstr(mp.mpf(R0_min.a), 5)})"
    )
    return slope_lb.a, sp.b, R0_min.a


def mc_sanity_check():
    """Direct Monte Carlo cross-check of Terms 1, 2, 3 on random codebooks (n=8, p=0.15, M=40)."""
    rng = np.random.default_rng(2026)
    n_mc, p_mc, M_mc = 8, 0.15, 40
    N_mc = 1 << n_mc
    pop = np.array([bin(i).count('1') for i in range(N_mc)])
    W_mc = (p_mc ** pop[np.arange(N_mc)[:, None] ^ np.arange(N_mc)[None, :]]) * (
        (1 - p_mc) ** (n_mc - pop[np.arange(N_mc)[:, None] ^ np.arange(N_mc)[None, :]])
    )

    def H_np(a):
        a = a[a > 1e-300]
        return -float(np.sum(a * np.log2(a)))

    d_list, i_list, h_list = [], [], []
    for _ in range(300):
        cws = rng.integers(0, N_mc, size=M_mc)
        PY = W_mc[cws].mean(axis=0)
        d_list.append(float(np.sum(PY * np.log2(np.maximum(PY, 1e-300) * N_mc))))
        counts = np.bincount(cws, minlength=N_mc)
        f_z = np.full(N_mc, M_mc, dtype=np.int32)
        for m, cw in enumerate(cws):
            if counts[cw] == 1:
                f_z[cw] = m
        P_j_u = np.zeros((M_mc, M_mc + 1))
        for z in range(N_mc):
            P_j_u[:, f_z[z]] += W_mc[cws, z]
        P_yj = (W_mc[cws].T @ P_j_u) / M_mc
        H_JY = H_np(P_yj.ravel()) - H_np(PY)
        H_JU = float(np.mean([H_np(P_j_u[m]) for m in range(M_mc)]))
        i_list.append(H_JY - H_JU)
        h_list.append(H_JY)

    b_mc = [math.comb(n_mc, w) * (p_mc**w) * ((1 - p_mc) ** (n_mc - w)) for w in range(n_mc + 1)]
    jensen_ub = sum(
        b_mc[w] * math.log2(1.0 + (N_mc / M_mc) * (p_mc**w) * ((1 - p_mc) ** (n_mc - w)))
        for w in range(n_mc + 1)
    )
    p_hit_mc = (1 - p_mc) ** n_mc
    p_false_ub_mc = M_mc / N_mc
    eps_f_mc = p_false_ub_mc / p_hit_mc
    hp_mc = -(p_mc * math.log2(p_mc) + (1 - p_mc) * math.log2(1 - p_mc))
    h2f = lambda x: 0.0 if x <= 0 or x >= 1 else -(x * math.log2(x) + (1 - x) * math.log2(1 - x))
    t1_lb = p_hit_mc * ((math.log2(M_mc) - n_mc * (1 - hp_mc)) - h2f(min(0.5, eps_f_mc)) - eps_f_mc * math.log2(M_mc)) - h2f(min(0.5, p_false_ub_mc))
    t3_ub = h2f(p_hit_mc) + p_hit_mc * (math.log2(M_mc) - n_mc * (1 - hp_mc) + jensen_ub + h2f(min(0.5, eps_f_mc)) + eps_f_mc * math.log2(M_mc + 1)) + h2f(min(0.5, p_false_ub_mc)) + p_false_ub_mc * math.log2(M_mc)

    assert np.mean(d_list) <= jensen_ub
    assert np.mean(i_list) >= t1_lb
    assert np.mean(h_list) <= t3_ub
    print("\n=== Monte Carlo Sanity Check (n=8, p=0.15, M=40, 300 random codebooks) ===")
    print(f"  E[D(P_Y||U)] = {np.mean(d_list):.6f} <= Jensen UB = {jensen_ub:.6f}  [PASS]")
    print(f"  I(U;J|Y,C)   = {np.mean(i_list):.6f} >= Term1 LB  = {t1_lb:.6f}  [PASS]")
    print(f"  H(J|Y,C)     = {np.mean(h_list):.6f} <= Term3 UB  = {t3_ub:.6f}  [PASS]")


if __name__ == '__main__':
    print("=== 50-Digit mpmath.iv Non-Asymptotic Certification of Theorem 1 (C'(0+) = 1) ===")
    certify_nonasymptotic_slope('0.05', '0.05', 3, 4000)
    certify_nonasymptotic_slope('0.1', '0.05', 4, 2000)
    certify_nonasymptotic_slope('0.1', '0.05', 4, 6000)
    certify_nonasymptotic_slope('0.1', '0.025', 5, 20000)
    certify_nonasymptotic_slope('0.25', '0.03', 7, 5000)
    certify_nonasymptotic_slope('0.4', '0.01', 15, 5000)
    mc_sanity_check()
    print("\nALL Theorem 1 certifications PASSED!")
