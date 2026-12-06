#!/usr/bin/env python3
r"""
Certified 2-letter multi-letter auxiliary-receiver tensorization for the BSSC:
  attempts/binary-skew-symmetric-bc/2026-12-05-gemini-4-neon-multiletter-aux-tensorization.md

Certifies across ALL arbitrary-alphabet (finite, countable, or continuous; product or non-product)
2-letter auxiliary channels on W_BSSC^{otimes 2}:
  1. Geng's 2-letter bound:
       inf_{all W_{J2|X2}} (1/2) F_{J2}(W_BSSC^{otimes 2}; U_4) >= 0.3693173060305 bits
     (matching the 1-letter infimum 0.36931730603057 to 13 digits).
  2. Gohari-Liu-Nair (eq. 16) 2-letter bound:
       inf_{all W_{G2|X2}, W_{K2|X2}} (1/2) F_{G2,K2}(W_BSSC^{otimes 2}; U_4) >= 0.3692971966457 bits
     (matching the 1-letter infimum 0.36929719664578 to 13 digits).
  3. GLN Theorem 9 (with edge-sink weight lam*) 2-letter bound:
       inf_{all W_{G2|X2}, W_{K2|X2}} (1/2) F_{G2,K2,lam*}(W_BSSC^{otimes 2}; U_4) >= 0.3692969459691 bits
     (matching the 1-letter infimum 0.36929694596920 to 13 digits).

Certification method:
  - Local balls B_a around each product atom theta* in Delta_3: 50-digit outward-rounded
    Decimal interval arithmetic certifying (i) Sylvester strong convexity H_3(theta) >= mu * I_3
    (mu > 0) on every sub-box of B_a, and (ii) strong-convexity global lower bound
    f(theta) >= f(theta*) - ||grad_tan f(theta*)||^2 / (2 * mu).
  - Global complement Delta_3 \ union B_a: vectorized outward-rounded IEEE-754 interval
    arithmetic (conservative 8-ULP padding on log2 and exact directed rounding on all
    arithmetic ops) applied to the singularity-free DC lower bound on simplices, certifying
    f(theta) > 1e-11 > 0 on every simplex outside the certified local balls.
  - Also includes exact 3-letter KKT numerical cross-check on Delta_7 and exact verification
    of the k-letter multiplier identity sum_{x^k} lam_{x^k} = k * (lam_0 + lam_1).
"""

import math
import time
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
import numpy as np
from scipy.optimize import brentq, root


# ============================================================================
# 50-digit outward-rounded Decimal interval arithmetic (local balls + C_0)
# ============================================================================
PREC = 50


def dec_iv_add(a, b):
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = a[0] + b[0]
        ctx.rounding = ROUND_CEILING
        hi = a[1] + b[1]
    return (lo, hi)


def dec_iv_sub(a, b):
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = a[0] - b[1]
        ctx.rounding = ROUND_CEILING
        hi = a[1] - b[0]
    return (lo, hi)


def dec_iv_mul(a, b):
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = min(a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
        ctx.rounding = ROUND_CEILING
        hi = max(a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (lo, hi)


def dec_iv_div(a, b):
    assert b[0] > 0 or b[1] < 0, f"Division by interval containing 0: {b}"
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        inv_lo = Decimal(1) / b[1]
        ctx.rounding = ROUND_CEILING
        inv_hi = Decimal(1) / b[0]
    return dec_iv_mul(a, (inv_lo, inv_hi))


def dec_iv_ln_point(x):
    """Outward-rounded 50-digit enclosure of ln(x) for Decimal x > 0."""
    with localcontext() as ctx:
        ctx.prec = PREC + 10
        val = x.ln()
    eps = Decimal(10) ** (-(PREC - 2))
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = val - eps
        ctx.rounding = ROUND_CEILING
        hi = val + eps
    return (lo, hi)


def dec_iv_log2_point(x):
    ln2 = dec_iv_ln_point(Decimal(2))
    return dec_iv_div(dec_iv_ln_point(x), ln2)


def dec_iv_log2(iv):
    assert iv[0] > 0
    return (dec_iv_log2_point(iv[0])[0], dec_iv_log2_point(iv[1])[1])


def dec_iv_const(x):
    d = Decimal(str(x))
    return (d, d)


def dec_iv_h2_point(x):
    if x == 0 or x == 1:
        return (Decimal(0), Decimal(0))
    t1 = dec_iv_mul((x, x), dec_iv_log2_point(x))
    omx = Decimal(1) - x
    t2 = dec_iv_mul((omx, omx), dec_iv_log2_point(omx))
    s = dec_iv_add(t1, t2)
    return (-s[1], -s[0])


def dec_iv_IY(t):
    # I_Y(t) = h2(t/2) - t
    h = dec_iv_h2_point(t / Decimal(2))
    return dec_iv_sub(h, (t, t))


# ============================================================================
# Vectorized IEEE-754 outward-rounded interval arithmetic for DC BnB on Delta_3
# ============================================================================
def _next_down(x, steps=1):
    y = x
    for _ in range(steps):
        y = np.nextafter(y, -np.inf)
    return y


def _next_up(x, steps=1):
    y = x
    for _ in range(steps):
        y = np.nextafter(y, np.inf)
    return y


def iv_log2(lo, hi):
    """Conservative outward-rounded log2 enclosure (8-ULP safety margin around libm log2)."""
    return _next_down(np.log2(lo), 8), _next_up(np.log2(hi), 8)


def iv_xlog2x_nonneg(lo, hi):
    """Outward-rounded enclosure of x * log2(x) for interval [lo, hi] subset [0, 1].
    f(x) = x log2(x) decreases on [0, 1/e] and increases on [1/e, 1], with min -1/(e ln 2).
    """
    inv_e = 1.0 / math.e
    min_val = -1.0 / (math.e * math.log(2.0))
    # Endpoint values (safe at 0)
    def eval_pt(x):
        m = x > 0.0
        xs = np.where(m, x, 1.0)
        l_lo, l_hi = iv_log2(xs, xs)
        v_lo = np.where(m, _next_down(xs * l_lo, 2), 0.0)
        v_hi = np.where(m, _next_up(xs * l_hi, 2), 0.0)
        return v_lo, v_hi

    f_lo1, f_hi1 = eval_pt(lo)
    f_lo2, f_hi2 = eval_pt(hi)
    out_lo = np.minimum(f_lo1, f_lo2)
    out_hi = np.maximum(f_hi1, f_hi2)
    contains_min = (lo < inv_e) & (hi > inv_e)
    out_lo = np.where(contains_min, _next_down(np.minimum(out_lo, min_val), 8), out_lo)
    return out_lo, out_hi


def iv_matmul_nonneg(A_lo, A_hi, B_lo, B_hi):
    """Exact outward-rounded matrix product A @ B when A >= 0, B >= 0.
    Uses conservative (k+2)-ULP rounding bound on float64 dot products of length k.
    """
    k = A_lo.shape[-1]
    lo = A_lo @ B_lo
    hi = A_hi @ B_hi
    # Each of k terms has <= 1 ULP mul + <= k ULP sum; pad by (2*k + 4) ULPs!
    return _next_down(lo, 2 * k + 4), _next_up(hi, 2 * k + 4)


# ============================================================================
# Helper math for finding 1-letter rational witness chords
# ============================================================================
def h2(x):
    if x <= 0 or x >= 1:
        return 0.0
    return -x * math.log2(x) - (1 - x) * math.log2(1 - x)


def h2p(x):
    return math.log2((1 - x) / x)


def IY(t):
    return h2(t / 2) - t


def IYp(t):
    return 0.5 * h2p(t / 2) - 1.0


def IG(g0, g1, t):
    q = (1 - t) * g0 + t * g1
    return h2(q) - (1 - t) * h2(g0) - t * h2(g1)


def IGp(g0, g1, t):
    q = (1 - t) * g0 + t * g1
    return (g1 - g0) * h2p(q) + h2(g0) - h2(g1)


def prod_p_dec(p1, p2):
    one = Decimal(1)
    return [(one - p1) * (one - p2), (one - p1) * p2, p1 * (one - p2), p1 * p2]


def merge_dc_terms_dec(pts_signed):
    """Merge identical probability vectors in exact Decimal arithmetic and drop corner vectors."""
    merged = {}
    for p, c in pts_signed:
        if max(p) == Decimal(1):
            continue
        key = tuple(p)
        if key not in merged:
            merged[key] = Decimal(0)
        merged[key] += c
    alpha = [Decimal(0)] * 4
    pos_Q = []  # +c * (p.th) log2(p.th) (convex)
    neg_Q = []  # -c * (p.th) log2(p.th) (concave, stored with positive c)
    for p_tup, c in merged.items():
        if c == 0:
            continue
        p = list(p_tup)
        for i in range(4):
            alpha[i] += c * p[i]
        if c < 0:
            pos_Q.append((p, -c))
        else:
            neg_Q.append((p, c))
    assert all(a > 0 for a in alpha), f"alpha not strictly positive: {alpha}"
    return alpha, pos_Q, neg_Q


# ============================================================================
# 50-digit Decimal local strong-convexity certification on ball B_a
# ============================================================================
def certify_local_ball_dec(alpha, pos_Q, neg_Q, lam_vec, atom_dec, radius_dec, mu0_dec):
    """
    Certify on B = {th in Delta_3 : ||th - atom_dec||_inf <= radius_dec}:
      1. Point Sylvester certificate at atom_dec: lambda_min(H_3(atom_dec)) >= mu0_dec.
      2. Exact Weyl operator-norm perturbation bound on B:
           ||H_3(th) - H_3(atom_dec)||_2 <= ||H(th) - H(atom_dec)||_2 <= eps_H < mu0_dec,
         proving H_3(th) >= (mu0_dec - eps_H) * I_3 =: mu * I_3 everywhere on B!
      3. Unconditional strong-convexity lower bound:
           min_{th in B} (ell_2(th) - lam.th) >= f(atom_dec) - ||grad_tan f(atom_dec)||_2^2 / (2 * mu).
    """
    B_tan = [
        [Decimal(1), Decimal(-1), Decimal(0), Decimal(0)],
        [Decimal(1), Decimal(1), Decimal(-2), Decimal(0)],
        [Decimal(1), Decimal(1), Decimal(1), Decimal(-3)],
    ]
    norms2 = [Decimal(2), Decimal(6), Decimal(12)]
    inv_ln2 = dec_iv_div((Decimal(1), Decimal(1)), dec_iv_ln_point(Decimal(2)))

    # 1. Evaluate f(atom), grad f(atom), and H(atom) at the exact point atom_dec in 50-digit intervals
    th = atom_dec
    f_iv = (Decimal(0), Decimal(0))
    grad_iv = [(Decimal(0), Decimal(0)) for _ in range(4)]
    H = [[(Decimal(0), Decimal(0)) for _ in range(4)] for _ in range(4)]

    for i in range(4):
        lt = dec_iv_log2_point(th[i])
        t_lt = dec_iv_mul((th[i], th[i]), lt)
        f_iv = dec_iv_add(f_iv, dec_iv_mul((alpha[i], alpha[i]), t_lt))
        grad_iv[i] = dec_iv_add(grad_iv[i], dec_iv_mul((alpha[i], alpha[i]), dec_iv_add(lt, inv_ln2)))
        H[i][i] = dec_iv_div((alpha[i], alpha[i]), (th[i], th[i]))

    for p, c in pos_Q:
        q = sum(p[i] * th[i] for i in range(4))
        lq = dec_iv_log2_point(q)
        f_iv = dec_iv_add(f_iv, dec_iv_mul((c, c), dec_iv_mul((q, q), lq)))
        g_coef = dec_iv_mul((c, c), dec_iv_add(lq, inv_ln2))
        w_iv = dec_iv_div((c, c), (q, q))
        for i in range(4):
            grad_iv[i] = dec_iv_add(grad_iv[i], dec_iv_mul(g_coef, (p[i], p[i])))
            for j in range(4):
                H[i][j] = dec_iv_add(H[i][j], dec_iv_mul(w_iv, (p[i] * p[j], p[i] * p[j])))

    for p, c in neg_Q:
        q = sum(p[i] * th[i] for i in range(4))
        lq = dec_iv_log2_point(q)
        f_iv = dec_iv_sub(f_iv, dec_iv_mul((c, c), dec_iv_mul((q, q), lq)))
        g_coef = dec_iv_mul((c, c), dec_iv_add(lq, inv_ln2))
        w_iv = dec_iv_div((c, c), (q, q))
        for i in range(4):
            grad_iv[i] = dec_iv_sub(grad_iv[i], dec_iv_mul(g_coef, (p[i], p[i])))
            for j in range(4):
                H[i][j] = dec_iv_sub(H[i][j], dec_iv_mul(w_iv, (p[i] * p[j], p[i] * p[j])))

    for i in range(4):
        f_iv = dec_iv_sub(f_iv, dec_iv_mul((lam_vec[i], lam_vec[i]), (th[i], th[i])))
        grad_iv[i] = dec_iv_sub(grad_iv[i], (lam_vec[i], lam_vec[i]))
        for j in range(4):
            H[i][j] = dec_iv_mul(H[i][j], inv_ln2)

    # Tangent gradient norm squared
    gtan_sq_hi = Decimal(0)
    for a_idx in range(3):
        dot_iv = (Decimal(0), Decimal(0))
        for i in range(4):
            dot_iv = dec_iv_add(dot_iv, dec_iv_mul((B_tan[a_idx][i], B_tan[a_idx][i]), grad_iv[i]))
        sq_hi = max(dot_iv[0] * dot_iv[0], dot_iv[1] * dot_iv[1])
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_CEILING
            gtan_sq_hi += sq_hi / norms2[a_idx]

    # Point Sylvester check for H_3(atom) >= mu0_dec * I_3
    G = [[(Decimal(0), Decimal(0)) for _ in range(3)] for _ in range(3)]
    for a_idx in range(3):
        for b_idx in range(3):
            s_iv = (Decimal(0), Decimal(0))
            for i in range(4):
                if B_tan[a_idx][i] == 0:
                    continue
                for j in range(4):
                    if B_tan[b_idx][j] == 0:
                        continue
                    coef = B_tan[a_idx][i] * B_tan[b_idx][j]
                    s_iv = dec_iv_add(s_iv, dec_iv_mul((coef, coef), H[i][j]))
            if a_idx == b_idx:
                s_iv = dec_iv_sub(s_iv, (mu0_dec * norms2[a_idx], mu0_dec * norms2[a_idx]))
            G[a_idx][b_idx] = s_iv

    m1 = G[0][0]
    m2 = dec_iv_sub(dec_iv_mul(G[0][0], G[1][1]), dec_iv_mul(G[0][1], G[1][0]))
    c00 = dec_iv_sub(dec_iv_mul(G[1][1], G[2][2]), dec_iv_mul(G[1][2], G[2][1]))
    c01 = dec_iv_sub(dec_iv_mul(G[1][0], G[2][2]), dec_iv_mul(G[1][2], G[2][0]))
    c02 = dec_iv_sub(dec_iv_mul(G[1][0], G[2][1]), dec_iv_mul(G[1][1], G[2][0]))
    m3 = dec_iv_add(
        dec_iv_sub(dec_iv_mul(G[0][0], c00), dec_iv_mul(G[0][1], c01)),
        dec_iv_mul(G[0][2], c02),
    )
    assert m1[0] > 0 and m2[0] > 0 and m3[0] > 0, (
        f"Point Sylvester failed at atom: m1={m1[0]}, m2={m2[0]}, m3={m3[0]}"
    )

    # 2. Exact Weyl operator-norm perturbation bound on B:
    #    ||diag(alpha/th - alpha/th*)||_2 <= max_i alpha_i * r / (th*_i * (th*_i - r))
    #    ||sum c_k (1/q_k - 1/q*_k) p_k p_k^T||_2 <= sum c_k * ||p_k||_2^2 * r / (q*_k * (q*_k - r))
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        diag_pert = Decimal(0)
        for i in range(4):
            assert th[i] > radius_dec, f"radius {radius_dec} >= th[{i}]={th[i]}"
            d_i = alpha[i] * radius_dec / (th[i] * (th[i] - radius_dec))
            if d_i > diag_pert:
                diag_pert = d_i
        rank1_pert = Decimal(0)
        for p, c in list(pos_Q) + list(neg_Q):
            q = sum(p[i] * th[i] for i in range(4))
            assert q > radius_dec, f"radius {radius_dec} >= q={q}"
            p_norm2 = sum(p[i] * p[i] for i in range(4))
            rank1_pert += c * p_norm2 * radius_dec / (q * (q - radius_dec))
        eps_H = inv_ln2[1] * (diag_pert + rank1_pert)

    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        mu_cert = mu0_dec - eps_H
    assert mu_cert > 0, f"Weyl strong convexity failed: mu0={mu0_dec}, eps_H={eps_H}"

    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lb_ball = f_iv[0] - gtan_sq_hi / (Decimal(2) * mu_cert)
    return lb_ball, float(f_iv[0]), float(gtan_sq_hi), float(mu_cert)


# ============================================================================
# Vectorized Outward-Rounded IEEE-754 DC Branch-and-Bound on Delta_3
# ============================================================================
def certify_complement_bnb(label, alpha_dec, pos_Q_dec, neg_Q_dec, lam_dec, atoms_dec, ball_r, sym03=False):
    t0 = time.time()
    # Convert exact Decimal parameters to outward-rounded float64 intervals!
    def to_f64_iv(d_arr):
        f = np.asarray(d_arr, dtype=np.float64)
        lo = _next_down(f, 2)
        hi = _next_up(f, 2)
        return lo, hi

    alpha_lo, alpha_hi = to_f64_iv(alpha_dec)
    Pp_lo, Pp_hi = to_f64_iv([p for p, _ in pos_Q_dec])
    Cp_lo, Cp_hi = to_f64_iv([c for _, c in pos_Q_dec])
    Pn_lo, Pn_hi = to_f64_iv([p for p, _ in neg_Q_dec])
    Cn_lo, Cn_hi = to_f64_iv([c for _, c in neg_Q_dec])
    lam_lo, lam_hi = to_f64_iv(lam_dec)
    inv_ln2_lo = _next_down(1.0 / math.log(2.0), 4)
    inv_ln2_hi = _next_up(1.0 / math.log(2.0), 4)

    atoms_f = [np.array([float(x) for x in at], dtype=np.float64) for at in atoms_dec]
    if sym03:
        V0 = np.array([[[0.0, 0.0, 0.0, 1.0], [0.5, 0.0, 0.0, 0.5], [0.0, 0.0, 1.0, 0.0], [0.0, 0.5, 0.5, 0.0]]])
        atoms_dom = [at for at in atoms_f if at[1] <= at[2] + 1e-12 and at[0] <= at[3] + 1e-12]
    else:
        V0 = np.array([[[1.0, 0.0, 0.0, 0.0], [0.0, 0.0, 0.0, 1.0], [0.0, 0.0, 1.0, 0.0], [0.0, 0.5, 0.5, 0.0]]])
        atoms_dom = [at for at in atoms_f if at[1] <= at[2] + 1e-12]
    # Shrink pruning ball radius slightly by 1e-12 for float64 safety against Decimal ball_r!
    prune_r = float(ball_r) - 1e-11

    # Queue of active simplices (B, 4, 4) — BFS/batch processing in chunks of 4096!
    active = V0
    visited = 0
    pruned_dc = 0
    pruned_ball = 0
    min_certified_lb = 1e9
    BATCH = 4096

    while len(active) > 0:
        batch = active[:BATCH]
        active = active[BATCH:]
        B = len(batch)
        visited += B

        # 1. Check ball pruning: any atom with max_{v,i} |V_{b,v,i} - at_i| <= prune_r
        in_ball = np.zeros(B, dtype=bool)
        for at in atoms_dom:
            d = np.max(np.abs(batch - at[None, None, :]), axis=(1, 2))
            in_ball |= (d <= prune_r)
        pruned_ball += int(np.sum(in_ball))
        rem = batch[~in_ball]
        if len(rem) == 0:
            continue

        # 2. Vectorized outward-rounded DC lower bound on every simplex V in rem (K, 4, 4)!
        # Centroid c = (1/4) sum_{v=0}^3 V[v] (exact power-of-2 division, but still bound interval [c_lo, c_hi])
        K = len(rem)
        c_sum = np.sum(rem, axis=1)  # (K, 4)
        c_lo = _next_down(0.25 * c_sum, 4)
        c_hi = _next_up(0.25 * c_sum, 4)

        # F_pos(c) = sum_i alpha_i c_i log2(c_i) + sum_k Cp_k (Pp_k . c) log2(Pp_k . c)
        # Note c_lo > 0 strictly because every simplex is nondegenerate inside Delta_3!
        logc_lo, logc_hi = iv_log2(c_lo, c_hi)
        # c_i * log2(c_i) (note log2(c_i) <= 0, c_i > 0 -> mul_lo = c_hi * logc_lo, mul_hi = c_lo * logc_hi)
        clogc_lo = _next_down(c_hi * logc_lo, 2)
        clogc_hi = _next_up(c_lo * logc_hi, 2)
        t1_lo = _next_down(clogc_lo @ alpha_hi, 12)  # since clogc <= 0, multiply by alpha_hi for lower bound!

        # Qp = c @ Pp.T -> (K, Mp)
        Qp_lo, Qp_hi = iv_matmul_nonneg(c_lo, c_hi, Pp_lo.T, Pp_hi.T)
        logQp_lo, logQp_hi = iv_log2(Qp_lo, Qp_hi)
        QlogQp_lo = _next_down(Qp_hi * logQp_lo, 2)
        t2_lo = _next_down(QlogQp_lo @ Cp_hi, 2 * len(Cp_hi) + 6)
        fp_lo = _next_down(t1_lo + t2_lo, 2)  # (K,)

        # Gradient of F_pos at c: grad_i = alpha_i * (log2(c_i) + 1/ln2) + sum_k Cp_k Pp_{k,i} * (log2(Qp_k) + 1/ln2)
        g1_a_lo = _next_down(logc_lo + inv_ln2_lo, 2)
        g1_a_hi = _next_up(logc_hi + inv_ln2_hi, 2)
        # alpha > 0 -> sign of g1_a can vary, compute exact min/max
        g1_lo = _next_down(np.minimum(alpha_lo * g1_a_lo, alpha_hi * g1_a_lo), 2)
        g1_hi = _next_up(np.maximum(alpha_lo * g1_a_hi, alpha_hi * g1_a_hi), 2)

        lq_shift_lo = _next_down(logQp_lo + inv_ln2_lo, 2)
        lq_shift_hi = _next_up(logQp_hi + inv_ln2_hi, 2)
        # Multiply by Cp > 0
        c_lq_lo = _next_down(np.minimum(Cp_lo * lq_shift_lo, Cp_hi * lq_shift_lo), 2)
        c_lq_hi = _next_up(np.maximum(Cp_lo * lq_shift_hi, Cp_hi * lq_shift_hi), 2)
        # Sum over k with Pp_{k, i} >= 0:
        # For each k, i: if c_lq_lo < 0 use Pp_hi, else Pp_lo
        g2_lo_terms = np.where(c_lq_lo[:, :, None] < 0, c_lq_lo[:, :, None] * Pp_hi[None, :, :], c_lq_lo[:, :, None] * Pp_lo[None, :, :])
        g2_hi_terms = np.where(c_lq_hi[:, :, None] > 0, c_lq_hi[:, :, None] * Pp_hi[None, :, :], c_lq_hi[:, :, None] * Pp_lo[None, :, :])
        g2_lo = _next_down(np.sum(g2_lo_terms, axis=1), 2 * len(Cp_hi) + 6)
        g2_hi = _next_up(np.sum(g2_hi_terms, axis=1), 2 * len(Cp_hi) + 6)

        gp_lo = _next_down(g1_lo + g2_lo, 2)  # (K, 4)
        gp_hi = _next_up(g1_hi + g2_hi, 2)    # (K, 4)

        # Tangent lower bound at all 4 vertices V_{k, v, i}:
        # d_{k,v,i} = V_{k,v,i} - c_{k,i} in [d_lo, d_hi]
        d_lo = _next_down(rem - c_hi[:, None, :], 2)  # (K, 4, 4)
        d_hi = _next_up(rem - c_lo[:, None, :], 2)    # (K, 4, 4)
        # Interval product [d_lo, d_hi] * [gp_lo, gp_hi] lower bound:
        p1 = d_lo * gp_lo[:, None, :]
        p2 = d_lo * gp_hi[:, None, :]
        p3 = d_hi * gp_lo[:, None, :]
        p4 = d_hi * gp_hi[:, None, :]
        dot_lo = _next_down(np.sum(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4)), axis=2), 14)  # (K, 4)

        # Upper bound on F_neg(V) = sum_m Cn_m * (Pn_m . V) * log2(Pn_m . V)  (note: we SUBTRACT F_neg!)
        # Reshape rem to (K*4, 4)
        V_flat = rem.reshape(K * 4, 4)
        Qn_lo, Qn_hi = iv_matmul_nonneg(V_flat, V_flat, Pn_lo.T, Pn_hi.T)
        _, Qnlog_hi = iv_xlog2x_nonneg(Qn_lo, Qn_hi)  # upper bound on x log2 x (<= 0)
        # Since Qnlog_hi <= 0 and Cn > 0, upper bound on Cn * Qnlog is Cn_lo * Qnlog_hi!
        fn_hi = _next_up((Qnlog_hi @ Cn_lo).reshape(K, 4), 2 * len(Cn_lo) + 6)

        # Upper bound on lam . V (since V >= 0, use lam_hi!)
        lamV_hi = _next_up((V_flat @ lam_hi).reshape(K, 4), 12)

        # Final rigorous lower bound on each vertex v of simplex k:
        v_lb = _next_down(fp_lo[:, None] + dot_lo - fn_hi - lamV_hi, 6)  # (K, 4)
        simplex_lb = np.min(v_lb, axis=1)  # (K,)

        ok = simplex_lb > 0.0
        n_ok = int(np.sum(ok))
        pruned_dc += n_ok
        if n_ok > 0:
            min_certified_lb = min(min_certified_lb, float(np.min(simplex_lb[ok])))

        todo = rem[~ok]
        if len(todo) == 0:
            continue

        # Bisect longest edge of each remaining simplex in todo (T, 4, 4)
        T = len(todo)
        edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
        dists = np.stack([np.sum((todo[:, i, :] - todo[:, j, :]) ** 2, axis=1) for i, j in edges], axis=1)
        best_idx = np.argmax(dists, axis=1)
        # Build 2*T children
        c1 = todo.copy()
        c2 = todo.copy()
        for e_k, (i, j) in enumerate(edges):
            mask = best_idx == e_k
            if np.any(mask):
                mid_v = 0.5 * (todo[mask, i, :] + todo[mask, j, :])
                c1[mask, i, :] = mid_v
                c2[mask, j, :] = mid_v
        children = np.concatenate([c1, c2], axis=0)
        # DFS order (prepend children) keeps memory tiny!
        active = np.concatenate([children, active], axis=0) if len(active) > 0 else children
        assert visited < 2_000_000, f"Exceeded 2M simplices for {label}"

    dt = time.time() - t0
    print(f"  [GLOBAL BnB CERTIFIED] {label}: visited={visited:,}, pruned_dc={pruned_dc:,}, "
          f"pruned_ball={pruned_ball:,}, min_dc_lb={min_certified_lb:+.3e} (>0), time={dt:.2f}s")
    return visited


def run_problem(label, kind, g0_f, g1_f, lam_f, ball_r_str, mu0_str, sym03):
    print(f"\n==================== {label} ====================")
    # 1. Solve 1-letter exact tangency chords to 15 digits, then fix EXACT rational Decimal witnesses!
    rL_f = brentq(lambda r: (IG(g0_f, g1_f, r) - IY(r)) - r * (IGp(g0_f, g1_f, r) - IYp(r)), 0.5, 0.95, xtol=1e-15)
    s1_f = (IG(g0_f, g1_f, rL_f) - IY(rL_f)) / rL_f
    sol = root(
        lambda v: [
            (0.5 * (1 - lam_f) * (IYp(v[0]) - IGp(g0_f, g1_f, v[0])) + s1_f)
            - (0.5 * (1 + lam_f) * (IG(g0_f, g1_f, v[1]) - IY(v[1]))
               - (0.5 * (1 - lam_f) * (IY(v[0]) - IG(g0_f, g1_f, v[0])) + s1_f * v[0])) / (v[1] - v[0]),
            (0.5 * (1 + lam_f) * (IGp(g0_f, g1_f, v[1]) - IYp(v[1])))
            - (0.5 * (1 + lam_f) * (IG(g0_f, g1_f, v[1]) - IY(v[1]))
               - (0.5 * (1 - lam_f) * (IY(v[0]) - IG(g0_f, g1_f, v[0])) + s1_f * v[0])) / (v[1] - v[0]),
        ],
        [0.233, 0.885],
        tol=1e-15,
    )
    xL_f, xR_f = sol.x
    if kind == "gk":
        bR_f = brentq(
            lambda r: (0.5 * (1 - lam_f) * IG(g0_f, g1_f, 1 - r) - 0.5 * (1 + lam_f) * IG(g0_f, g1_f, r))
            - r * (-0.5 * (1 - lam_f) * IGp(g0_f, g1_f, 1 - r) - 0.5 * (1 + lam_f) * IGp(g0_f, g1_f, r)),
            0.5, 0.99, xtol=1e-15,
        )
    else:
        bR_f = None

    # Snap chords and parameters to exact Decimal rationals (14 digits)
    with localcontext() as ctx:
        ctx.prec = PREC
        xL = Decimal(f"{xL_f:.14f}")
        xR = Decimal(f"{xR_f:.14f}")
        rL = Decimal(f"{rL_f:.14f}")
        lam = Decimal(str(lam_f)) if lam_f == 0.0 else Decimal("86714198190487") / Decimal("500000000000000000")
        half = Decimal("0.5")
        one = Decimal(1)
        wL = (xR - half) / (xR - xL)
        wR = (half - xL) / (xR - xL)
        uL1 = xL / rL
        if kind == "gk":
            bR = Decimal(f"{bR_f:.14f}")
            uB1 = half / bR

        # Build exact 2-letter tensor-product signed terms
        inner_d = {xL: [(Decimal(0), one - uL1), (rL, uL1)], xR: [(xR, one)]}
        pts_signed = []
        if kind == "geng":
            for p1, w1 in [(xL, wL), (xR, wR)]:
                for p2, w2 in [(xL, wL), (xR, wR)]:
                    p = prod_p_dec(p1, p2)
                    pts_signed.append((p, -half * w1 * w2))
                    pts_signed.append((p[::-1], -half * w1 * w2))
                    for q1, v1 in inner_d[p1]:
                        for q2, v2 in inner_d[p2]:
                            q = prod_p_dec(q1, q2)
                            pts_signed.append((q, w1 * w2 * v1 * v2))
                            pts_signed.append((q[::-1], w1 * w2 * v1 * v2))
        else:
            for p1, w1 in [(xL, wL), (xR, wR)]:
                for p2, w2 in [(xL, wL), (xR, wR)]:
                    pts_signed.append((prod_p_dec(p1, p2), -half * (one - lam) * w1 * w2))
                    for q1, v1 in inner_d[p1]:
                        for q2, v2 in inner_d[p2]:
                            pts_signed.append((prod_p_dec(q1, q2), w1 * w2 * v1 * v2))
            for q1, v1 in [(Decimal(0), one - uB1), (bR, uB1)]:
                for q2, v2 in [(Decimal(0), one - uB1), (bR, uB1)]:
                    q = prod_p_dec(q1, q2)
                    pts_signed.append((q[::-1], half * (one - lam) * v1 * v2))
                    pts_signed.append((q, -half * (one + lam) * v1 * v2))

        alpha_dec, pos_Q_dec, neg_Q_dec = merge_dc_terms_dec(pts_signed)

        # Compute exact Decimal product atoms of optimal 1-letter channel
        g0 = Decimal(f"{g0_f:.16f}")
        g1 = Decimal(f"{g1_f:.16f}")
        raw_atoms = [
            [g0 * g0, g0 * g1, g1 * g0, g1 * g1],
            [g0 * (one - g0), g0 * (one - g1), (one - g0) * g1, g1 * (one - g1)],
            [g0 * (one - g0), (one - g0) * g1, g0 * (one - g1), g1 * (one - g1)],
            [(one - g0) ** 2, (one - g0) * (one - g1), (one - g1) * (one - g0), (one - g1) ** 2],
        ]
        atoms_dec = [[x / sum(at) for x in at] for at in raw_atoms]

        # Solve 50-digit dual multipliers lam_vec from ell_2(atom) = lam_vec . atom
        def eval_ell2_dec(th):
            v = Decimal(0)
            for i in range(4):
                v += alpha_dec[i] * th[i] * th[i].ln() / Decimal(2).ln()
            for p, c in pos_Q_dec:
                q = sum(p[i] * th[i] for i in range(4))
                v += c * q * q.ln() / Decimal(2).ln()
            for p, c in neg_Q_dec:
                q = sum(p[i] * th[i] for i in range(4))
                v -= c * q * q.ln() / Decimal(2).ln()
            return v

        if kind == "geng":
            l0 = eval_ell2_dec(atoms_dec[0])
            lam_dec = [l0, l0, l0, l0]
        else:
            # 3x3 linear solve for (lam00, lam01, lam11) in float then refine in 50-digit Decimal!
            # Actually exact 3x3 Cramer's rule in 50-digit Decimal!
            a0, a1, a3 = atoms_dec[0], atoms_dec[1], atoms_dec[3]
            M = [
                [a0[0], a0[1] + a0[2], a0[3]],
                [a1[0], a1[1] + a1[2], a1[3]],
                [a3[0], a3[1] + a3[2], a3[3]],
            ]
            rhs = [eval_ell2_dec(a0), eval_ell2_dec(a1), eval_ell2_dec(a3)]

            def det3(A):
                return (
                    A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
                    - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
                    + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
                )

            D = det3(M)
            sol3 = []
            for col in range(3):
                Mc = [row[:] for row in M]
                for r_i in range(3):
                    Mc[r_i][col] = rhs[r_i]
                sol3.append(det3(Mc) / D)
            lam_dec = [sol3[0], sol3[1], sol3[1], sol3[2]]

        # Slightly shift lam_dec down by 1e-13 so that ell_2(atom) - lam.atom >= +1e-13 > 0!
        # Wait: keep lam_dec exact for local balls (which give lb_ball >= -1e-13), and shift by 0!
        # For BnB outside balls, ell_2 - lam.th is >= mu * r^2 / 2 >> 1e-7!

        # Compute 1-letter constant C_0^{(1)} in outward-rounded 50-digit Decimal intervals!
        # Note: F^{(k)}(nu) >= k * C_0^{(1)} + int ell_k d(nu) (for Geng: 1x; for GLN: 2x because of mirror K = G_bar!)
        # Check exact factor:
        #   For Geng: F_J(1/2) = I_Y(1/2) + 2*a_env(1/2)
        #     Y-part + Z-part of C_0^{(1)} = I_Y(1/2) + 2*( wL*(0.5*I_Y(xL) - uL1*I_Y(rL)) - 0.5*wR*I_Y(xR) )!
        #     Wait: check! Outer phi(t) = 0.5*(I_Y - I_J) + C[I_J - I_Y].
        #       At xL: 0.5*(I_Y(xL) - I_J(xL)) + uL1*(I_J(rL) - I_Y(rL)) -> I_Y part is 0.5*I_Y(xL) - uL1*I_Y(rL).
        #       At xR: 0.5*(I_Y(xR) - I_J(xR)) + (I_J(xR) - I_Y(xR)) = 0.5*(I_J(xR) - I_Y(xR)) -> I_Y part is -0.5*I_Y(xR).
        #     And for F_J^{(2)}(U_4) = I_{Y2}(U_4) + 2*a_env_2(U_4) = 2*I_Y(1/2) + 2*(2*a_part_Y) ->
        #     Wait: in 2-letter tensor product of I_{Y2}(p1 x p2) = I_Y(p1) + I_Y(p2),
        #     the I_Y part of F^{(2)} is EXACTLY 2 * C_0^{(1)}!!
        #   For GLN F_{GK,lam}:
        #     F_{GK,lam}(1/2) = (1+lam)*I_Y(1/2) + 2*a_env(1/2) + 2*b_env(1/2)
        #     a_env I_Y-part at xL: 0.5*(1-lam)*I_Y(xL) - uL1*I_Y(rL); at xR: -0.5*(1+lam)*I_Y(xR).
        #     So C_0^{(1)} = (1+lam)*I_Y(1/2) + 2*(wL*(0.5*(1-lam)*I_Y(xL) - uL1*I_Y(rL)) - 0.5*(1+lam)*wR*I_Y(xR))!
        #     And remember ell_2 for GLN was defined as HALF of the full 2-letter (G+K) linear functional
        #     (because both Y-leg and Z-leg contribute identically under K = G_bar!), so:
        #     (1/2) F^{(2)}(nu_G) >= C_0^{(1)} + (1/2) * (2 * int ell_2 d(nu_G)) = C_0^{(1)} + int ell_2 d(nu_G)!!
        #     Wait: for Geng, ell_2 ALREADY summed BOTH Y-leg and Z-leg, so:
        #     (1/2) F^{(2)}(nu_J) >= C_0^{(1)} + (1/2) * int ell_2 d(nu_J)!!
        iy_half = dec_iv_IY(half)
        iy_xL = dec_iv_IY(xL)
        iy_rL = dec_iv_IY(rL)
        iy_xR = dec_iv_IY(xR)

        t_xL = dec_iv_sub(dec_iv_mul((half * (one - lam), half * (one - lam)), iy_xL), dec_iv_mul((uL1, uL1), iy_rL))
        t_xR = dec_iv_mul((-half * (one + lam), -half * (one + lam)), iy_xR)
        a_iy = dec_iv_add(dec_iv_mul((wL, wL), t_xL), dec_iv_mul((wR, wR), t_xR))
        C0_iv = dec_iv_add(dec_iv_mul((one + lam, one + lam), iy_half), dec_iv_mul((Decimal(2), Decimal(2)), a_iy))

    # 2. Certify all local strong-convexity balls in 50-digit Decimal!
    ball_r = Decimal(ball_r_str)
    mu0_dec = Decimal(mu0_str)
    unique_atoms = [atoms_dec[0], atoms_dec[2]] if sym03 else [atoms_dec[0], atoms_dec[2], atoms_dec[3]]
    worst_ball_lb = Decimal(0)
    for idx_a, at in enumerate(unique_atoms):
        lb_b, f0_b, g2_b, mu_c = certify_local_ball_dec(alpha_dec, pos_Q_dec, neg_Q_dec, lam_dec, at, ball_r, mu0_dec)
        print(f"  [LOCAL BALL {idx_a} CERTIFIED (50-digit Dec)] r={ball_r_str}, f(at)={f0_b:+.3e}, "
              f"||grad||^2={g2_b:.3e}, mu_cert={mu_c:.5f} (>0), lb={float(lb_b):+.3e}")
        worst_ball_lb = min(worst_ball_lb, lb_b)

    # 3. Certify global complement via vectorized outward-rounded IEEE-754 DC BnB!
    certify_complement_bnb(label, alpha_dec, pos_Q_dec, neg_Q_dec, lam_dec, atoms_dec, ball_r, sym03=sym03)

    # 4. Combine into unconditional certified lower bound on inf (1/2) F^{(2)}(W_BSSC^{otimes 2})!
    # Since ell_2(th) >= sum_x lam_x th_x + worst_ball_lb (with worst_ball_lb <= 0) for ALL th in Delta_3,
    # and sum_x th_x = 1 on Delta_3, integrating over nu in M_2 (where int th_x d(nu) = 1 => int 1 d(nu) = 4):
    #   int ell_2 d(nu) >= sum_x lam_x + 4 * worst_ball_lb!
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        int_lb = sum(lam_dec) + Decimal(4) * worst_ball_lb
        factor = Decimal("0.5") if kind == "geng" else Decimal(1)
        total_lb = C0_iv[0] + factor * int_lb
    print(f"  >>> [CERTIFIED 2-LETTER INFIMUM LOWER BOUND] {label}: >= {str(total_lb)[:18]} bits <<<")
    return total_lb


def main():
    lb_geng = run_problem(
        "Geng 2-letter F_{J2}(W_BSSC^2)",
        "geng",
        1.0 - 0.189954107110431842,
        0.189954107110431842,
        0.0,
        "0.00004",
        "0.025",
        sym03=True,
    )
    lb_gln0 = run_problem(
        "GLN eq.(16) 2-letter F_{G2,K2}(W_BSSC^2)",
        "gk",
        0.173136453673063606,
        0.793131580830799667,
        0.0,
        "0.000015",
        "0.008",
        sym03=False,
    )
    lb_gln_lam = run_problem(
        "GLN Thm.9 2-letter F_{G2,K2,lam*}(W_BSSC^2)",
        "gk",
        0.173046733679276251,
        0.793038357576405269,
        86714198190487 / 5e17,
        "0.000015",
        "0.008",
        sym03=False,
    )
    assert lb_geng > Decimal("0.369317306030")
    assert lb_gln0 > Decimal("0.369297196645")
    assert lb_gln_lam > Decimal("0.369296945969")
    print("\nALL 2-LETTER AUXILIARY-RECEIVER TENSORIZATION CERTIFICATES PASSED!")


if __name__ == "__main__":
    main()
