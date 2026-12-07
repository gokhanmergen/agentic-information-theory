#!/usr/bin/env python3
"""
Verification and rigorous pure-stdlib interval certificate for:
  1. Strong convexity U''(p) > 1 (nats) of the zero-intercept Cheraghchi-Ribeiro
     dual bound on the entire exact-capacity interval (0, p_*] (and [2/25, 422/1000]),
     plus independent pure-stdlib certification of 421/1000 < p_* < 211/500.
  2. Shifted-Poisson exact birth-process derivative, universal lambda^-2 bound,
     and second-order Charlier expansion.
  3. High-duplication second-order expansion F(P, 1-q) = F_Gamma(P) + beta*q + (kappa/2)*q^2,
     integration-by-parts identity for kappa(P), Gamma optimizer computation, and
     fixed-prior curvature F_pp(P_p, p) across (0, 1).

All certified interval arithmetic in Part I uses ONLY Python's standard library
(decimal.Decimal with ROUND_FLOOR / ROUND_CEILING on +, -, *, /; exp and ln are
computed from explicit Taylor series with Lagrange remainder bounds).
"""

import json
import math
import os
import time
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from math import comb

import numpy as np
from scipy.special import digamma, gammaln


# =============================================================================
# PART 0: Pure-stdlib outward-rounded Decimal interval arithmetic (+, -, *, /)
# =============================================================================

class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        if not isinstance(lo, Decimal):
            lo = Decimal(lo)
        if not isinstance(hi, Decimal):
            hi = Decimal(hi)
        assert lo <= hi, f"Invalid interval [{lo}, {hi}]"
        self.lo = lo
        self.hi = hi

    def __repr__(self):
        return f"[{self.lo:.12g}, {self.hi:.12g}]"


def iv_add(a, b, prec):
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        lo = a.lo + b.lo
        ctx.rounding = ROUND_CEILING
        hi = a.hi + b.hi
    return IV(lo, hi)


def iv_sub(a, b, prec):
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        lo = a.lo - b.hi
        ctx.rounding = ROUND_CEILING
        hi = a.hi - b.lo
    return IV(lo, hi)


def iv_neg(a):
    return IV(-a.hi, -a.lo)


def iv_mul(a, b, prec):
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        lo = min(a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        ctx.rounding = ROUND_CEILING
        hi = max(a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    return IV(lo, hi)


def iv_div(a, b, prec):
    assert b.lo > 0 or b.hi < 0, f"Division by zero interval {b}"
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        r_lo = Decimal(1) / b.hi
        ctx.rounding = ROUND_CEILING
        r_hi = Decimal(1) / b.lo
    return iv_mul(a, IV(r_lo, r_hi), prec)


def iv_sqr(a, prec):
    with localcontext() as ctx:
        ctx.prec = prec
        if a.lo >= 0:
            ctx.rounding = ROUND_FLOOR
            lo = a.lo * a.lo
            ctx.rounding = ROUND_CEILING
            hi = a.hi * a.hi
        elif a.hi <= 0:
            ctx.rounding = ROUND_FLOOR
            lo = a.hi * a.hi
            ctx.rounding = ROUND_CEILING
            hi = a.lo * a.lo
        else:
            lo = Decimal(0)
            m = max(-a.lo, a.hi)
            ctx.rounding = ROUND_CEILING
            hi = m * m
    return IV(lo, hi)


def iv_pow_nat(a, n, prec):
    res = IV(1)
    base = a
    k = n
    while k > 0:
        if k & 1:
            res = iv_mul(res, base, prec)
        k >>= 1
        if k > 0:
            base = iv_sqr(base, prec)
    return res


def round_out(a, prec):
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        lo = +a.lo
        ctx.rounding = ROUND_CEILING
        hi = +a.hi
    return IV(lo, hi)


def iv_exp_point(x, prec):
    """Certified enclosure of exp(x) for a Decimal x using only +, -, *, /."""
    with localcontext() as ctx:
        ctx.prec = prec
        m = 0
        v_lo = v_hi = x
        half = Decimal("0.5")
        lim = Decimal("0.25")
        while max(abs(v_lo), abs(v_hi)) > lim:
            ctx.rounding = ROUND_FLOOR
            v_lo = v_lo * half
            ctx.rounding = ROUND_CEILING
            v_hi = v_hi * half
            m += 1
        # On |v| <= 1/4, sum_{n=0}^N v^n/n! has |R_N| <= 2*|v|^(N+1)/(N+1)!
        N = int(prec * 0.65) + 12
        s_lo = s_hi = Decimal(1)
        t_lo = t_hi = Decimal(1)
        for n in range(1, N + 1):
            dn = Decimal(n)
            ctx.rounding = ROUND_FLOOR
            nt_lo = min(t_lo * v_lo, t_lo * v_hi, t_hi * v_lo, t_hi * v_hi) / dn
            ctx.rounding = ROUND_CEILING
            nt_hi = max(t_lo * v_lo, t_lo * v_hi, t_hi * v_lo, t_hi * v_hi) / dn
            t_lo, t_hi = nt_lo, nt_hi
            ctx.rounding = ROUND_FLOOR
            s_lo += t_lo
            ctx.rounding = ROUND_CEILING
            s_hi += t_hi
        vmax = max(abs(v_lo), abs(v_hi))
        tmax = max(abs(t_lo), abs(t_hi))
        ctx.rounding = ROUND_CEILING
        rem = Decimal(2) * tmax * vmax / Decimal(N + 1)
        ctx.rounding = ROUND_FLOOR
        s_lo -= rem
        ctx.rounding = ROUND_CEILING
        s_hi += rem
        assert s_lo >= 0
        for _ in range(m):
            ctx.rounding = ROUND_FLOOR
            s_lo = s_lo * s_lo
            ctx.rounding = ROUND_CEILING
            s_hi = s_hi * s_hi
    return IV(s_lo, s_hi)


def iv_exp(a, prec):
    e_lo = iv_exp_point(a.lo, prec)
    if a.lo == a.hi:
        return e_lo
    e_hi = iv_exp_point(a.hi, prec)
    return IV(e_lo.lo, e_hi.hi)


_LN2_CACHE = {}


def iv_ln2(prec):
    if prec in _LN2_CACHE:
        return _LN2_CACHE[prec]
    # ln 2 = 2 * sum_{n=0}^M 1/((2n+1)*3^(2n+1)), rem <= 9/(4*(2M+3)*3^(2M+3))
    M = int(prec * 1.1) + 10
    s = IV(0)
    inv9 = iv_div(IV(1), IV(9), prec)
    p = iv_div(IV(1), IV(3), prec)
    for n in range(M + 1):
        s = iv_add(s, iv_div(p, IV(2 * n + 1), prec), prec)
        p = iv_mul(p, inv9, prec)
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_CEILING
        rem = Decimal(9) * p.hi / Decimal(4 * (2 * M + 3))
    res = iv_add(iv_mul(IV(2), s, prec), IV(Decimal(0), rem), prec)
    _LN2_CACHE[prec] = res
    return res


def iv_ln_point(x, prec):
    """Certified enclosure of ln(x) for a Decimal x > 0 using only +, -, *, /."""
    assert x > 0
    k = 0
    v = IV(x)
    two = IV(2)
    half = IV(Decimal("0.5"))
    while v.lo > Decimal("1.4"):
        v = iv_mul(v, half, prec)
        k += 1
    while v.hi < Decimal("0.7"):
        v = iv_mul(v, two, prec)
        k -= 1
    w = iv_div(iv_sub(v, IV(1), prec), iv_add(v, IV(1), prec), prec)
    w2 = iv_sqr(w, prec)
    M = int(prec * 0.8) + 12
    s = IV(0)
    pw = w
    for n in range(M + 1):
        s = iv_add(s, iv_div(pw, IV(2 * n + 1), prec), prec)
        pw = iv_mul(pw, w2, prec)
    pwmax = max(abs(pw.lo), abs(pw.hi))
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        denom = Decimal(2 * M + 3) * (Decimal(1) - w2.hi)
        ctx.rounding = ROUND_CEILING
        rem = Decimal(2) * pwmax / denom
    ln_v = iv_add(iv_mul(IV(2), s, prec), IV(-rem, rem), prec)
    return ln_v if k == 0 else iv_add(ln_v, iv_mul(IV(k), iv_ln2(prec), prec), prec)


def iv_ln(a, prec):
    assert a.lo > 0
    l_lo = iv_ln_point(a.lo, prec)
    if a.lo == a.hi:
        return l_lo
    l_hi = iv_ln_point(a.hi, prec)
    return IV(l_lo.lo, l_hi.hi)


# =============================================================================
# PART I: Analytic bound on (0, 2/25] + Certified U''(p) > 1 on [2/25, 422/1000]
# =============================================================================

def verify_part1():
    print("=" * 78)
    print("PART I: Strong Convexity U''(p) > 1 on (0, 422/1000] and Threshold Bracket")
    print("=" * 78)
    t0 = time.time()

    # 1. Verify Claim 1 endpoint at p0 = 2/25 = 0.08 in certified interval arithmetic
    PREC_A = 40
    p0 = IV(Decimal("0.08"))
    q0 = iv_sub(IV(1), p0, PREC_A)
    ln2 = iv_ln2(PREC_A)
    ln_p0 = iv_ln(p0, PREC_A)
    ln_q0 = iv_ln(q0, PREC_A)
    h0 = iv_neg(iv_add(iv_mul(p0, ln_p0, PREC_A), iv_mul(q0, ln_q0, PREC_A), PREC_A))
    one_m_p2 = iv_sub(IV(1), iv_sqr(p0, PREC_A), PREC_A)
    g1_lo = iv_neg(iv_div(iv_mul(IV(2), iv_mul(iv_sqr(p0, PREC_A), ln2, PREC_A), PREC_A), one_m_p2, PREC_A))
    z_lo = iv_ln(iv_add(IV(1), iv_exp(g1_lo, PREC_A), PREC_A), PREC_A)
    rho_hi = iv_exp(iv_sub(h0, z_lo, PREC_A), PREC_A)
    assert rho_hi.hi < Decimal(1)

    term_hq = iv_div(iv_add(q0, iv_mul(IV(2), iv_mul(p0, ln_p0, PREC_A), PREC_A), PREC_A),
                     iv_mul(p0, iv_pow_nat(q0, 3, PREC_A), PREC_A), PREC_A)
    term_z = iv_mul(IV(2), z_lo, PREC_A)
    term_zp = iv_neg(iv_div(iv_mul(IV(8), iv_mul(p0, ln2, PREC_A), PREC_A),
                            iv_mul(iv_sqr(q0, PREC_A), iv_sqr(one_m_p2, PREC_A), PREC_A), PREC_A))
    term_gpp = iv_neg(iv_div(
        iv_add(iv_div(iv_mul(IV(2), ln2, PREC_A), iv_sub(IV(1), rho_hi, PREC_A), PREC_A),
               iv_div(IV(2), iv_sqr(q0, PREC_A), PREC_A), PREC_A),
        q0, PREC_A))
    analytic_lo = iv_add(iv_add(term_hq, term_z, PREC_A), iv_add(term_zp, term_gpp, PREC_A), PREC_A)
    print(f"[Claim 1] Analytic endpoint lower bound at p = 2/25: {analytic_lo} (> 2: {analytic_lo.lo > 2})")
    assert analytic_lo.lo > Decimal(2)

    # 2. Build certified power-series coefficients c_{k, s} for g_p(s)
    SMAX = 135
    KMAX = 410
    PREC_J = 230
    PREC_SER = 65
    PREC = 26

    N = SMAX + KMAX + 2
    logs_big = [None] * (N + 1)
    for n in range(1, N + 1):
        logs_big[n] = iv_ln_point(Decimal(n), PREC_J)
    logs_s = [None] + [round_out(logs_big[s], PREC_SER) for s in range(1, SMAX + 1)]
    ln2_hi = iv_ln2(PREC_SER).hi

    J_cur = [iv_sub(logs_big[s + 1], logs_big[s], PREC_J) for s in range(1, SMAX + KMAX)]
    C_table = [[None] * (KMAX + 1) for _ in range(SMAX + 1)]
    for s in range(1, SMAX + 1):
        val = iv_neg(iv_add(J_cur[0], J_cur[s - 1], PREC_J))
        C_table[s][2] = round_out(iv_mul(IV(comb(s + 1, 2)), val, PREC_J), PREC_SER)
    for k in range(3, KMAX + 1):
        J_next = [iv_sub(J_cur[i], J_cur[i + 1], PREC_J) for i in range(len(J_cur) - 1)]
        j1 = J_next[0]
        for s in range(1, SMAX + 1):
            val = iv_sub(j1, J_next[s - 1], PREC_J) if (k % 2 == 1) else iv_neg(iv_add(j1, J_next[s - 1], PREC_J))
            C_table[s][k] = round_out(iv_mul(IV(comb(s + k - 1, k)), val, PREC_J), PREC_SER)
        J_cur = J_next
    print(f"Precomputed certified C_{{k,s}} table (S={SMAX}, K={KMAX}) in {time.time() - t0:.2f}s")

    def eval_g_point(p_dec, s_max, k_max, need_g3=True):
        p_iv = IV(p_dec)
        pows = [IV(1)] * (k_max + 1)
        for k in range(1, k_max + 1):
            pows[k] = iv_mul(pows[k - 1], p_iv, PREC_SER)
        gs = [None] * (s_max + 1)
        gps = [None] * (s_max + 1)
        gpps = [None] * (s_max + 1)
        g3s = [None] * (s_max + 1) if need_g3 else None
        with localcontext() as ctx:
            ctx.prec = PREC_SER
            ctx.rounding = ROUND_CEILING
            two_ln2 = Decimal(2) * ln2_hi
        for s in range(1, s_max + 1):
            c1 = iv_mul(IV(s), logs_s[s], PREC_SER)
            g_acc = iv_mul(c1, p_iv, PREC_SER)
            row = C_table[s]
            with localcontext() as ctx:
                ctx.prec = PREC_SER
                g_lo, g_hi = g_acc.lo, g_acc.hi
                gp_lo, gp_hi = c1.lo, c1.hi
                gpp_lo, gpp_hi = Decimal(0), Decimal(0)
                g3_lo, g3_hi = Decimal(0), Decimal(0)
                for k in range(2, k_max + 1):
                    c = row[k]
                    pk, pk1, pk2 = pows[k], pows[k - 1], pows[k - 2]
                    dk = Decimal(k)
                    dkk1 = Decimal(k * (k - 1))
                    if c.lo >= 0:
                        ctx.rounding = ROUND_FLOOR
                        g_lo += c.lo * pk.lo
                        gp_lo += dk * c.lo * pk1.lo
                        gpp_lo += dkk1 * c.lo * pk2.lo
                        if need_g3 and k >= 3:
                            g3_lo += Decimal(k * (k - 1) * (k - 2)) * c.lo * pows[k - 3].lo
                        ctx.rounding = ROUND_CEILING
                        g_hi += c.hi * pk.hi
                        gp_hi += dk * c.hi * pk1.hi
                        gpp_hi += dkk1 * c.hi * pk2.hi
                        if need_g3 and k >= 3:
                            g3_hi += Decimal(k * (k - 1) * (k - 2)) * c.hi * pows[k - 3].hi
                    elif c.hi <= 0:
                        ctx.rounding = ROUND_FLOOR
                        g_lo += c.lo * pk.hi
                        gp_lo += dk * c.lo * pk1.hi
                        gpp_lo += dkk1 * c.lo * pk2.hi
                        if need_g3 and k >= 3:
                            g3_lo += Decimal(k * (k - 1) * (k - 2)) * c.lo * pows[k - 3].hi
                        ctx.rounding = ROUND_CEILING
                        g_hi += c.hi * pk.lo
                        gp_hi += dk * c.hi * pk1.lo
                        gpp_hi += dkk1 * c.hi * pk2.lo
                        if need_g3 and k >= 3:
                            g3_hi += Decimal(k * (k - 1) * (k - 2)) * c.hi * pows[k - 3].lo
                    else:
                        ctx.rounding = ROUND_FLOOR
                        g_lo += c.lo * pk.hi
                        gp_lo += dk * c.lo * pk1.hi
                        gpp_lo += dkk1 * c.lo * pk2.hi
                        if need_g3 and k >= 3:
                            g3_lo += Decimal(k * (k - 1) * (k - 2)) * c.lo * pows[k - 3].hi
                        ctx.rounding = ROUND_CEILING
                        g_hi += c.hi * pk.hi
                        gp_hi += dk * c.hi * pk1.hi
                        gpp_hi += dkk1 * c.hi * pk2.hi
                        if need_g3 and k >= 3:
                            g3_hi += Decimal(k * (k - 1) * (k - 2)) * c.hi * pows[k - 3].hi
                K = k_max
                binom_next = Decimal(comb(s + K, K + 1))
                ctx.rounding = ROUND_CEILING
                p_tails = [
                    (0, pows[K].hi * p_dec, Decimal(1)),
                    (1, pows[K].hi, Decimal(K + 1)),
                    (2, pows[K - 1].hi, Decimal((K + 1) * K)),
                ]
                if need_g3:
                    p_tails.append((3, pows[K - 2].hi, Decimal((K + 1) * K * (K - 1))))
                for j, pk_tail, ff in p_tails:
                    r_j = p_dec * Decimal(s + K + 1) / Decimal(K + 2 - j)
                    assert r_j < Decimal(1), f"Series ratio >= 1 at s={s}, j={j}"
                    ctx.rounding = ROUND_FLOOR
                    omr = Decimal(1) - r_j
                    ctx.rounding = ROUND_CEILING
                    rem = two_ln2 * binom_next * ff * pk_tail / omr
                    if j == 0:
                        g_lo -= rem
                        g_hi += rem
                    elif j == 1:
                        gp_lo -= rem
                        gp_hi += rem
                    elif j == 2:
                        gpp_lo -= rem
                        gpp_hi += rem
                    else:
                        g3_lo -= rem
                        g3_hi += rem
            gs[s] = round_out(IV(g_lo, g_hi), PREC)
            gps[s] = round_out(IV(gp_lo, gp_hi), PREC)
            gpps[s] = round_out(IV(gpp_lo, gpp_hi), PREC)
            if need_g3:
                g3s[s] = round_out(IV(g3_lo, g3_hi), PREC)
        return gs, gps, gpps, g3s

    # 3. Independently certify Psi(421/1000) < 1 < Psi(211/500)
    def eval_psi(p_dec):
        s_psi = 90
        gs, _, _, _ = eval_g_point(p_dec, s_max=s_psi, k_max=KMAX, need_g3=False)
        p_iv = IV(p_dec)
        q_iv = iv_sub(IV(1), p_iv, PREC)
        h_iv = iv_neg(iv_add(iv_mul(p_iv, iv_ln(p_iv, PREC), PREC),
                             iv_mul(q_iv, iv_ln(q_iv, PREC), PREC), PREC))
        two_p = iv_mul(IV(2), p_iv, PREC)
        acc = IV(0)
        tp_pow = IV(1)
        for s in range(1, s_psi + 1):
            tp_pow = iv_mul(tp_pow, two_p, PREC)
            ex = iv_exp(iv_sub(gs[s], iv_mul(h_iv, IV(s), PREC), PREC), PREC)
            acc = iv_add(acc, iv_mul(ex, tp_pow, PREC), PREC)
        tp_next = iv_mul(tp_pow, two_p, PREC)
        tail_hi = iv_div(tp_next, iv_sub(IV(1), two_p, PREC), PREC).hi
        return iv_add(acc, IV(Decimal(0), tail_hi), PREC)

    psi_lo = eval_psi(Decimal("0.421"))
    psi_hi = eval_psi(Decimal("0.422"))
    print(f"[Claim 2] Psi(421/1000) = {psi_lo} (< 1: {psi_lo.hi < 1})")
    print(f"[Claim 2] Psi(211/500)  = {psi_hi} (> 1: {psi_hi.lo > 1})")
    assert psi_lo.hi < Decimal(1) and psi_hi.lo > Decimal(1)

    # 4. Certify U''(p) > 1 on [2/25, 422/1000] using 2nd-order Taylor enclosures
    def eval_Upp_interval(p_lo_dec, p_hi_dec):
        p_hi_f = float(p_hi_dec)
        if p_hi_f <= 0.20:
            s_max, k_max = 65, 130
        elif p_hi_f <= 0.30:
            s_max, k_max = 95, 220
        elif p_hi_f <= 0.37:
            s_max, k_max = 115, 310
        else:
            s_max, k_max = SMAX, KMAX
        with localcontext() as ctx:
            ctx.prec = PREC
            p_mid = (p_lo_dec + p_hi_dec) / Decimal(2)
            ctx.rounding = ROUND_CEILING
            delta = max(p_hi_dec - p_mid, p_mid - p_lo_dec)
        p_iv = IV(p_lo_dec, p_hi_dec)
        q_iv = iv_sub(IV(1), p_iv, PREC)
        q_min = q_iv.lo
        gs_m, gps_m, gpps_m, g3s_m = eval_g_point(p_mid, s_max=s_max, k_max=k_max, need_g3=True)

        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_CEILING
            q3 = q_min * q_min * q_min
            q4 = q3 * q_min
            q5 = q4 * q_min
            c2_fac = Decimal(1) + Decimal(1) / q3
            c3_fac = (Decimal(1) + Decimal(1) / q4) / Decimal(2)
            c4_fac = (Decimal(1) + Decimal(1) / q5) / Decimal(3)
            d2_half = delta * delta / Decimal(2)

        gs = [None] * (s_max + 1)
        gps = [None] * (s_max + 1)
        gpps = [None] * (s_max + 1)
        d_iv = IV(-delta, delta)
        for s in range(1, s_max + 1):
            with localcontext() as ctx:
                ctx.prec = PREC
                ctx.rounding = ROUND_CEILING
                M2 = Decimal(s * (s + 1)) * c2_fac
                M3 = Decimal(s * (s + 1) * (s + 2)) * c3_fac
                M4 = Decimal(s * (s + 1) * (s + 2) * (s + 3)) * c4_fac
                r_g = d2_half * M2
                r_gp = d2_half * M3
                r_gpp = d2_half * M4
            gs[s] = iv_add(iv_add(gs_m[s], iv_mul(d_iv, gps_m[s], PREC), PREC), IV(-r_g, r_g), PREC)
            gps[s] = iv_add(iv_add(gps_m[s], iv_mul(d_iv, gpps_m[s], PREC), PREC), IV(-r_gp, r_gp), PREC)
            gpps[s] = iv_add(iv_add(gpps_m[s], iv_mul(d_iv, g3s_m[s], PREC), PREC), IV(-r_gpp, r_gpp), PREC)

        def h_point(x):
            xi = IV(x)
            qi = iv_sub(IV(1), xi, PREC)
            return iv_neg(iv_add(iv_mul(xi, iv_ln(xi, PREC), PREC), iv_mul(qi, iv_ln(qi, PREC), PREC), PREC))

        h_iv = IV(h_point(p_lo_dec).lo, h_point(p_hi_dec).hi)
        hp_iv = IV(
            iv_ln(iv_div(IV(Decimal(1) - p_hi_dec), IV(p_hi_dec), PREC), PREC).lo,
            iv_ln(iv_div(IV(Decimal(1) - p_lo_dec), IV(p_lo_dec), PREC), PREC).hi,
        )
        neg_hpp_iv = IV(
            iv_div(IV(1), iv_mul(IV(p_hi_dec), IV(Decimal(1) - p_hi_dec), PREC), PREC).lo,
            iv_div(IV(1), iv_mul(IV(p_lo_dec), IV(Decimal(1) - p_lo_dec), PREC), PREC).hi,
        )

        # Float guesses for z_lo, z_hi (then rigorously verified!)
        g_lo_f = [float(gs[s].lo) for s in range(1, s_max + 1)]
        g_hi_f = [float(gs[s].hi) for s in range(1, s_max + 1)]
        h_hi_f = float(h_iv.hi)
        a, b = h_hi_f + 1e-4, h_hi_f + 1.2
        for _ in range(50):
            m = 0.5 * (a + b)
            if sum(math.exp(g_lo_f[s - 1] - m * s) for s in range(1, s_max + 1)) > 1.0:
                a = m
            else:
                b = m
        z_lo_guess = a - 2e-6
        a, b = h_hi_f + 1e-4, h_hi_f + 1.2
        for _ in range(50):
            m = 0.5 * (a + b)
            rb = math.exp(h_hi_f - m)
            tail = (rb ** (s_max + 1)) / (1.0 - rb) if rb < 1.0 else 1e9
            if sum(math.exp(g_hi_f[s - 1] - m * s) for s in range(1, s_max + 1)) + tail > 1.0:
                a = m
            else:
                b = m
        z_hi_guess = b + 2e-6

        def eval_Z_lo(z_dec):
            acc = Decimal(0)
            with localcontext() as ctx:
                ctx.prec = PREC
                ctx.rounding = ROUND_FLOOR
                for s in range(1, s_max + 1):
                    acc += iv_exp_point(gs[s].lo - z_dec * Decimal(s), PREC).lo
            return acc

        def eval_Z_hi(z_dec):
            acc = Decimal(0)
            with localcontext() as ctx:
                ctx.prec = PREC
                ctx.rounding = ROUND_CEILING
                for s in range(1, s_max + 1):
                    acc += iv_exp_point(gs[s].hi - z_dec * Decimal(s), PREC).hi
                rho_bar = iv_exp_point(h_iv.hi - z_dec, PREC).hi
                assert rho_bar < Decimal(1)
                r_S1 = iv_pow_nat(IV(rho_bar), s_max + 1, PREC).hi
                ctx.rounding = ROUND_FLOOR
                omr = Decimal(1) - rho_bar
                ctx.rounding = ROUND_CEILING
                acc += r_S1 / omr
            return acc

        z_lo_d = Decimal(f"{z_lo_guess:.10f}")
        while eval_Z_lo(z_lo_d) <= Decimal(1):
            z_lo_d -= Decimal("1e-5")
        z_hi_d = Decimal(f"{z_hi_guess:.10f}")
        while eval_Z_hi(z_hi_d) >= Decimal(1):
            z_hi_d += Decimal("1e-5")
        z_iv = IV(z_lo_d, z_hi_d)

        Qs = [None] * (s_max + 1)
        for s in range(1, s_max + 1):
            Qs[s] = iv_exp(iv_sub(gs[s], iv_mul(z_iv, IV(s), PREC), PREC), PREC)

        rho_bar = iv_exp_point(iv_sub(IV(h_iv.hi), IV(z_lo_d), PREC).hi, PREC).hi
        assert rho_bar < Decimal(1)
        r_S1 = iv_pow_nat(IV(rho_bar), s_max + 1, PREC).hi
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            omr = Decimal(1) - rho_bar
            omr2 = omr * omr
            omr3 = omr2 * omr
            ctx.rounding = ROUND_CEILING
            tail_S = r_S1 * Decimal(s_max + 1) / omr2
            tail_SS1 = r_S1 * Decimal((s_max + 1) * (s_max + 2) + s_max * (s_max + 1)) / omr3
            tail_gp = (Decimal(1) + p_hi_dec * c2_fac) * tail_SS1
            tail_gpp = c2_fac * tail_SS1

        ES = IV(0)
        Egp = IV(0)
        Egpp = IV(0)
        for s in range(1, s_max + 1):
            ES = iv_add(ES, iv_mul(IV(s), Qs[s], PREC), PREC)
            Egp = iv_add(Egp, iv_mul(Qs[s], gps[s], PREC), PREC)
            Egpp = iv_add(Egpp, iv_mul(Qs[s], gpps[s], PREC), PREC)
        ES = iv_add(ES, IV(Decimal(0), tail_S), PREC)
        Egp = iv_add(Egp, IV(-tail_gp, tail_gp), PREC)
        Egpp = iv_add(Egpp, IV(-tail_gpp, tail_gpp), PREC)
        zp_iv = iv_div(Egp, ES, PREC)

        Evar = IV(0)
        for s in range(1, s_max + 1):
            diff = iv_sub(gps[s], iv_mul(IV(s), zp_iv, PREC), PREC)
            Evar = iv_add(Evar, iv_mul(Qs[s], iv_sqr(diff, PREC), PREC), PREC)

        num_lo = iv_add(Egpp, IV(Evar.lo, Evar.lo), PREC).lo
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            zpp_lo = num_lo / (ES.hi if num_lo >= 0 else ES.lo)

        t1 = iv_div(iv_add(IV(zpp_lo, zpp_lo), neg_hpp_iv, PREC), q_iv, PREC)
        t2 = iv_div(iv_mul(IV(2), iv_sub(zp_iv, hp_iv, PREC), PREC), iv_sqr(q_iv, PREC), PREC)
        t3 = iv_div(iv_mul(IV(2), iv_sub(z_iv, h_iv, PREC), PREC), iv_pow_nat(q_iv, 3, PREC), PREC)
        return iv_add(iv_add(t1, t2, PREC), t3, PREC).lo

    t1 = time.time()
    pts = [
        Decimal("0.08"), Decimal("0.14"), Decimal("0.20"), Decimal("0.25"),
        Decimal("0.30"), Decimal("0.35"), Decimal("0.38"), Decimal("0.40"),
        Decimal("0.41"), Decimal("0.416"), Decimal("0.420"), Decimal("0.422"),
    ]
    stack = [(pts[i - 1], pts[i]) for i in range(len(pts) - 1, 0, -1)]
    certified = 0
    min_Upp = Decimal("1e9")
    worst = None
    while stack:
        a, b = stack.pop()
        u_lo = eval_Upp_interval(a, b)
        if u_lo > Decimal(1):
            certified += 1
            if u_lo < min_Upp:
                min_Upp = u_lo
                worst = (a, b)
        else:
            m = (a + b) / Decimal(2)
            assert b - a > Decimal("1e-6"), f"Failed to certify at [{a}, {b}]: {u_lo}"
            stack.append((m, b))
            stack.append((a, m))

    print(f"[Claim 2] CERTIFIED U''(p) > 1 on [2/25, 422/1000] ({certified} subintervals, {time.time() - t1:.2f}s)")
    print(f"          Minimum certified lower bound: U''(p) >= {min_Upp:.8f} on [{worst[0]}, {worst[1]}]")
    assert min_Upp > Decimal(1)


# =============================================================================
# PART II: Shifted-Poisson 2nd-Order Expansion & High-Duplication Curvature
# =============================================================================

def shifted_poisson_mi_and_deriv(ks, ps, lam):
    """Exact I(K; K+Z) and -d/dlam I(K; K+Z) = E[D(pi_Y || pi_{Y+1})] for finite K."""
    ks = np.asarray(ks, dtype=int)
    ps = np.asarray(ps, dtype=float)
    ps = ps / ps.sum()
    kmax = int(ks.max())
    y_max = int(lam + kmax + 15 * math.sqrt(lam + 1.0) + 50)
    ys = np.arange(0, y_max + 2)
    z = ys[None, :] - ks[:, None]
    mask = z >= 0
    lw = np.where(mask, -lam + np.where(mask, z, 0) * math.log(lam) - gammaln(np.where(mask, z, 0) + 1), -np.inf)
    W = np.exp(lw)
    Q = ps @ W
    # I(K; Y) = H(Y) - H(Z)
    mQ = Q > 1e-300
    hY = -np.sum(Q[mQ] * np.log(Q[mQ]))
    lz = -lam + ys * math.log(lam) - gammaln(ys + 1)
    Qz = np.exp(lz)
    mZ = Qz > 1e-300
    hZ = -np.sum(Qz[mZ] * lz[mZ])
    mi = hY - hZ

    # E[D(pi_Y || pi_{Y+1})]
    # pi_y(k) = ps[k] * W[k, y] / Q[y]
    valid = (Q[:-1] > 1e-300) & (Q[1:] > 1e-300)
    y_idx = np.where(valid)[0]
    pi0 = (ps[:, None] * W[:, y_idx]) / Q[y_idx][None, :]
    pi1 = (ps[:, None] * W[:, y_idx + 1]) / Q[y_idx + 1][None, :]
    pos = pi0 > 1e-300
    D_y = np.sum(np.where(pos, pi0 * np.log(np.where(pos, pi0 / np.where(pos, pi1, 1.0), 1.0)), 0.0), axis=0)
    neg_fp = float(np.sum(Q[y_idx] * D_y))
    return float(mi), neg_fp


def verify_part2():
    print("\n" + "=" * 78)
    print("PART II: Shifted-Poisson 2nd-Order Expansion & High-Duplication Curvature")
    print("=" * 78)

    # 1. Verify Claim 4(1): exact birth-process derivative and universal lambda^-2 bound
    tests = [
        ([0, 1], [0.5, 0.5]),
        ([0, 3], [0.8, 0.2]),
        ([0, 4, 10], [0.7, 0.2, 0.1]),
        ([0, 1, 5], [0.6, 0.25, 0.15]),
    ]
    max_fd_err = 0.0
    max_bound_ratio = 0.0
    for ks, ps in tests:
        ks_a = np.array(ks, dtype=float)
        ps_a = np.array(ps, dtype=float)
        ek1 = float(np.sum(ps_a * ks_a))
        ek2 = float(np.sum(ps_a * ks_a**2))
        for lam in [0.1, 0.5, 2.0, 10.0, 50.0]:
            _, neg_fp = shifted_poisson_mi_and_deriv(ks, ps, lam)
            h = lam * 1e-5
            mi_p, _ = shifted_poisson_mi_and_deriv(ks, ps, lam + h)
            mi_m, _ = shifted_poisson_mi_and_deriv(ks, ps, lam - h)
            neg_fp_fd = -(mi_p - mi_m) / (2 * h)
            max_fd_err = max(max_fd_err, abs(neg_fp - neg_fp_fd) / max(1e-12, abs(neg_fp)))
            # Exact bound: (E[K^2]/2) * E[1/(Z+1)^2] + (e^-lam / lam) * E[K]
            # and universal bound: (1 + 1/e) * E[K^2] / lam^2
            zs = np.arange(0, int(lam + 15 * math.sqrt(lam + 1) + 50))
            qz = np.exp(-lam + zs * math.log(lam) - gammaln(zs + 1))
            e_inv_z1_sq = float(np.sum(qz / (zs + 1.0)**2))
            tight_bd = 0.5 * ek2 * e_inv_z1_sq + (math.exp(-lam) / lam) * ek1
            univ_bd = (1.0 + math.exp(-1.0)) * ek2 / (lam**2)
            assert 0.0 <= neg_fp <= tight_bd + 1e-12 <= univ_bd + 1e-12
            max_bound_ratio = max(max_bound_ratio, neg_fp / tight_bd if tight_bd > 0 else 0.0)
    print(f"[Claim 4(1)] Birth-process derivative FD rel err <= {max_fd_err:.2e}; max ratio to tight bound = {max_bound_ratio:.4f} <= 1")
    assert max_fd_err < 1e-6

    # 2. Verify Claim 4(2): Charlier 2nd-order expansion I(K; K+Z) = v/(2*lam) + (v - v^2 - 2/3 m3)/(4*lam^2) + O(lam^-3)
    print("[Claim 4(2)] Checking 2nd-order Charlier expansion (error * lam^3 should stabilize):")
    for ks, ps in [([0, 1], [0.8, 0.2]), ([0, 4, 10], [0.7, 0.2, 0.1]), ([0, 1, 4], [0.5, 0.3, 0.2])]:
        ks_a = np.array(ks, dtype=float)
        ps_a = np.array(ps, dtype=float)
        mu = float(np.sum(ps_a * ks_a))
        v = float(np.sum(ps_a * (ks_a - mu)**2))
        m3 = float(np.sum(ps_a * (ks_a - mu)**3))
        c2 = 0.25 * (v - v**2 - (2.0 / 3.0) * m3)
        scaled_errs = []
        for lam in [200.0, 400.0, 800.0]:
            mi, _ = shifted_poisson_mi_and_deriv(ks, ps, lam)
            err = mi - v / (2.0 * lam) - c2 / (lam**2)
            scaled_errs.append(err * (lam**3))
        print(f"   K={ks}, ps={ps}: err*lam^3 at lam=200,400,800 -> {[round(x, 4) for x in scaled_errs]}")
        assert abs(scaled_errs[2] - scaled_errs[1]) < 0.05 * (abs(scaled_errs[2]) + 1.0)

    # 3. Verify Claim 5: exact IBP identity & 2nd-order high-duplication expansion for P on {1, 5, 11}
    u_nodes, u_weights = np.polynomial.legendre.leggauss(1400)
    Tmax = 240.0
    Umax = math.sqrt(Tmax)
    u = 0.5 * Umax * (u_nodes + 1.0)
    w = 0.5 * Umax * u_weights * (2.0 * u)
    t = u**2

    rs_test = np.array([1, 5, 11], dtype=float)
    P_test = np.array([0.73, 0.22, 0.05], dtype=float)
    mu_test = float(rs_test @ P_test)
    log_h_test = (rs_test[:, None] - 1.0) * np.log(t[None, :]) - t[None, :] - gammaln(rs_test[:, None])
    H_test = np.exp(log_h_test)
    Q_test = P_test @ H_test
    pi_test = (P_test[:, None] * H_test) / Q_test[None, :]
    m1_t = rs_test @ pi_test
    diff_t = rs_test[:, None] - m1_t[None, :]
    v_t = np.sum(pi_test * diff_t**2, axis=0)
    m3_t = np.sum(pi_test * diff_t**3, axis=0)

    h_row_test = rs_test + gammaln(rs_test) + (1.0 - rs_test) * digamma(rs_test)
    F_gam_test = float((-np.sum(Q_test * w * np.log(np.maximum(Q_test, 1e-300))) - P_test @ h_row_test) / mu_test)
    beta_test = float(0.5 * np.sum(Q_test * w * (v_t / t)) / mu_test)
    ibp_lhs = float(np.sum(Q_test * w * (m3_t / t**2)))
    ibp_rhs = float(np.sum(Q_test * w * (v_t / t - v_t * (m1_t - 2.0) / t**2)))
    assert abs(ibp_lhs - ibp_rhs) < 1e-12
    kappa_1 = float(np.sum(Q_test * w * (v_t / t + (v_t - v_t**2 - (2.0 / 3.0) * m3_t) / (2.0 * t**2))) / mu_test)
    kappa_2 = float(np.sum(Q_test * w * ((2.0 / 3.0) * v_t / t + v_t * (2.0 * m1_t - 1.0 - 3.0 * v_t) / (6.0 * t**2))) / mu_test)
    assert abs(kappa_1 - kappa_2) < 1e-12
    print(f"[Claim 5] Test prior P={{1:0.73, 5:0.22, 11:0.05}}: IBP diff = {ibp_lhs - ibp_rhs:.2e}")
    print(f"          F_Gamma={F_gam_test:.10f}, beta={beta_test:.10f}, kappa={kappa_1:.10f}")

    # Compare exact NegBin rate F(P_test, 1-q) against F_Gamma + beta*q + (kappa/2)*q^2
    for q in [0.02, 0.01, 0.005, 0.0025]:
        p = 1.0 - q
        Smax = int(11.0 / q + 18.0 * math.sqrt(11.0 * p) / q + 300)
        s = np.arange(1, Smax + 1, dtype=float)
        r_col = rs_test[:, None]
        s_row = s[None, :]
        mask = s_row >= r_col
        lw = np.where(mask, gammaln(s_row) - gammaln(r_col) - gammaln(np.where(mask, s_row - r_col + 1, 1))
                      + r_col * math.log(q) + np.where(mask, s_row - r_col, 0) * math.log(p), -np.inf)
        W = np.exp(lw)
        Q = P_test @ W
        mQ = Q > 1e-300
        hS = -np.sum(Q[mQ] * np.log(Q[mQ]))
        mW = W > 1e-300
        lw_safe = np.where(mW, lw, 0.0)
        hSgR = -np.sum(P_test[:, None] * np.where(mW, W * lw_safe, 0.0))
        F_exact = float((hS - hSgR) / mu_test)
        pred = F_gam_test + beta_test * q + 0.5 * kappa_1 * (q**2)
        err = F_exact - pred
        print(f"   q={q:.4f}: F_exact - (F_Gamma + beta*q + kappa/2*q^2) = {err:+.3e}  (err/q^3 = {err/q**3:+.4f})")
        assert abs(err) < 0.2 * (q**2)

    # 4. Claim 6 (Numerical evidence): Gamma channel optimizer & fixed-prior curvature across (0, 1)
    Rmax = 130
    rs = np.arange(1, Rmax + 1, dtype=float)
    log_h = (rs[:, None] - 1.0) * np.log(t[None, :]) - t[None, :] - gammaln(rs[:, None])
    Hmat = np.exp(log_h)
    h_row = rs + gammaln(rs) + (1.0 - rs) * digamma(rs)

    P = np.exp(-0.2 * rs)
    P /= P.sum()
    lam = 0.2
    for _ in range(35):
        for _ in range(250):
            Q = P @ Hmat
            D = -h_row - (Hmat * np.log(np.maximum(Q, 1e-300))[None, :]) @ w
            a = D - lam * rs
            P = P * np.exp(a - a.max())
            P /= P.sum()
        Q = P @ Hmat
        D = -h_row - (Hmat * np.log(np.maximum(Q, 1e-300))[None, :]) @ w
        lam = float((P @ D) / (P @ rs))

    Q = P @ Hmat
    mu_G = float(P @ rs)
    pi = (P[:, None] * Hmat) / Q[None, :]
    m1 = rs @ pi
    diff = rs[:, None] - m1[None, :]
    v = np.sum(pi * diff**2, axis=0)
    m3 = np.sum(pi * diff**3, axis=0)
    beta_G = float(0.5 * np.sum(Q * w * (v / t)) / mu_G)
    kappa_G = float(np.sum(Q * w * (v / t + (v - v**2 - (2.0 / 3.0) * m3) / (2.0 * t**2))) / mu_G)
    kappa_G_ibp = float(np.sum(Q * w * ((2.0 / 3.0) * v / t + v * (2.0 * m1 - 1.0 - 3.0 * v) / (6.0 * t**2))) / mu_G)
    assert abs(kappa_G - kappa_G_ibp) < 1e-12

    slacks = [round(float(D[r - 1] - lam * r), 6) for r in range(1, 9)]
    print(f"\n[Claim 6] Gamma optimizer (Rmax={Rmax}, n_quad=1400):")
    print(f"          C_Gamma = {lam:.10f} nats ({lam / math.log(2):.10f} bits), mu_Gamma = {mu_G:.8f}")
    print(f"          beta    = {beta_G:.10f} nats ({beta_G / math.log(2):.10f} bits)")
    print(f"          kappa_G = {kappa_G:.10f} nats ({kappa_G / math.log(2):.10f} bits), IBP diff = {kappa_G - kappa_G_ibp:.2e}")
    print(f"          KKT slacks D(h_r||Q_G) - C_G*r for r=1..8: {slacks}")

    # Check fixed-prior curvature F_pp(P_p, p) at certified optimizers across (0, 1)
    jsonl_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "dup_certified_bounds.jsonl")
    if os.path.exists(jsonl_path):
        by_p = {}
        with open(jsonl_path) as f:
            for line in f:
                d = json.loads(line)
                if not d.get("exclude"):
                    num, den = map(int, d["p"].split("/"))
                    by_p[round(num / den, 6)] = d
        print("          Fixed-prior curvature F_pp(P_p, p) at certified optimizers (nats):")
        sample_ps = [0.05, 0.10, 0.25, 0.42, 0.50, 0.60, 0.75, 0.90, 0.95, 0.98]
        for pv in sample_ps:
            d = by_p[pv]
            rs_p = np.array(sorted(int(k) for k in d["masses"].keys()), dtype=float)
            Pp = np.array([float(d["masses"][str(int(r))]) for r in rs_p], dtype=float)
            Pp /= Pp.sum()
            mu_p = float(rs_p @ Pp)
            qv = 1.0 - pv
            Smax = int(rs_p.max() / qv + 15 * math.sqrt(rs_p.max() * pv) / qv + 200)
            s = np.arange(1, Smax + 1, dtype=float)
            r_col = rs_p[:, None]
            s_row = s[None, :]
            mask = s_row >= r_col
            lw = np.where(mask, gammaln(s_row) - gammaln(r_col) - gammaln(np.where(mask, s_row - r_col + 1, 1))
                          + r_col * math.log(qv) + np.where(mask, s_row - r_col, 0) * math.log(pv), -np.inf)
            W = np.exp(lw)
            Q = Pp @ W
            score = np.where(mask, (s_row - r_col) / pv - r_col / qv, 0.0)
            Wp = W * score
            Qp = Pp @ Wp
            dscore = np.where(mask, -(s_row - r_col) / (pv**2) - r_col / (qv**2), 0.0)
            Wpp = W * (score**2 + dscore)
            Qpp = Pp @ Wpp
            mQ = Q > 1e-300
            H_Q_pp = -np.sum(Qpp[mQ] * np.log(Q[mQ])) - np.sum((Qp[mQ]**2) / Q[mQ])
            mW = W > 1e-300
            lw_safe = np.where(mW, lw, 0.0)
            W_safe = np.where(mW, W, 1.0)
            H_SgR_pp = np.sum(Pp[:, None] * np.where(mW, -Wpp * lw_safe - (Wp**2) / W_safe, 0.0))
            Fpp = float((H_Q_pp - H_SgR_pp) / mu_p)
            print(f"            p={pv:4.2f}: F_pp(P_p, p) = {Fpp:10.6f} nats")
            assert Fpp > 0.08


if __name__ == "__main__":
    t_start = time.time()
    verify_part1()
    verify_part2()
    print(f"\nALL CHECKS PASSED in {time.time() - t_start:.2f}s.")
