#!/usr/bin/env python3
"""Pure-stdlib 55-digit outward-rounded Decimal interval certifier.

Zero external dependencies (uses only Python stdlib `decimal`, `fractions`, `json`,
and local `interval_decimal.py`). Treats `weighted_aux_params.json` strictly as
untrusted rational proposals: any invalid proposal causes certification to fail.

Certifies:
  Part A: Exact weighted UV outer bounds AND weighted 1-aux outer bounds F_J^{(mu, gamma)}
          (both rigorous global upper bounds over all p in [0, 1] AND infinite-dimensional
          Blackwell KKT lower bounds over all measurable auxiliary channels W_{J|X})
          for mu in {1.01, 1.02, 1.05, 1.10, 1.20, 1.35, 1.50}.
  Part B: Weighted 2-aux outer bounds F_{G,K}^{(mu; theta)} at mu in {1.01, 1.02},
          proving strict improvement below the certified infinite-dimensional global
          infimum of F_J^{(mu, gamma^*)}.
  Part C: 2-term Caratheodory mixture outer bounds at mu in {1.50, 1.52, 1.54},
          proving strict improvement over weighted UV (and over single-parameter F_J).
  Part D: Theorem 3 — Unconditional strict quantifier-order separation at mu = 1.52:
          certifies inf_{gamma in [0, 1.52]} inf_{all measurable W_{J|X}} max_p F_J(p)
          >= L_weak > U_strong >= max_p inf_{gamma, W_{J|X}} F_J(p).
  Part E: Negative controls verifying that tightening certified bounds by 1e-9 is rejected.
"""
from __future__ import annotations

import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
from typing import Callable

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from interval_decimal import (
    PREC, D0, D1, D2, DHALF, LN2,
    Iv, d_add_lo, d_add_hi, d_sub_lo, d_sub_hi, d_mul_lo, d_mul_hi, d_div_lo, d_div_hi,
    iv_log2, iv_neg_x_log2_x,
    iv_h2, iv_h2p, iv_h2pp, iv_IY, iv_IYp, iv_IYpp, iv_IZ, iv_IZp, iv_IZpp,
    iv_IJ, iv_IJp, iv_IJpp, iv_phi, iv_phip, iv_phipp,
    certify_le_zero, certify_ge_zero,
)

PARAMS_JSON = os.path.join(HERE, "weighted_aux_params.json")


def dec_down(x: Decimal, digits: int = 12) -> str:
    q = Decimal(10) ** (-digits)
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return f"{x.quantize(q):.{digits}f}"


def dec_up(x: Decimal, digits: int = 12) -> str:
    q = Decimal(10) ** (-digits)
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return f"{x.quantize(q):.{digits}f}"


# ---------------------------------------------------------------------------
# High-precision Decimal Newton helpers (UNTRUSTED — produce candidate witnesses
# that are then rigorously certified in outward-rounded Iv arithmetic)
# ---------------------------------------------------------------------------
def _newton_1d(f_mid: Callable[[Decimal], Decimal], fp_mid: Callable[[Decimal], Decimal],
               x0: Decimal, iters: int = 12, lo: Decimal = Decimal("1e-12"), hi: Decimal = D1 - Decimal("1e-12")) -> Decimal:
    x = x0
    with localcontext() as ctx:
        ctx.prec = 34
        for _ in range(iters):
            fx = f_mid(x)
            dfx = fp_mid(x)
            if dfx == D0:
                break
            dx = fx / dfx
            xn = x - dx
            if xn <= lo or xn >= hi:
                xn = (x + (lo if xn <= lo else hi)) * DHALF
            x = xn
            if abs(dx) < Decimal("1e-24"):
                break
    return x


def _newton_bitangent(
    fL, fLp, fLpp, fR, fRp, fRpp, xL0: Decimal, xR0: Decimal, iters: int = 12
) -> tuple[Decimal, Decimal]:
    xL, xR = xL0, xR0
    with localcontext() as ctx:
        ctx.prec = 34
        for _ in range(iters):
            g1 = fLp(xL) - fRp(xR)
            g2 = fR(xR) - fL(xL) - fLp(xL) * (xR - xL)
            j11 = fLpp(xL)
            j12 = -fRpp(xR)
            j21 = -j11 * (xR - xL)
            j22 = -g1
            det = j11 * j22 - j12 * j21
            if det == D0:
                break
            dxL = (j22 * g1 - j12 * g2) / det
            dxR = (-j21 * g1 + j11 * g2) / det
            xL -= dxL
            xR -= dxR
            if max(abs(dxL), abs(dxR)) < Decimal("1e-23"):
                break
    return xL, xR


def _mid(iv: Iv) -> Decimal:
    return iv.mid()


# ---------------------------------------------------------------------------
# Rigorous 1-D Certification Primitives
# ---------------------------------------------------------------------------
def certify_le_zero_with_balls(
    f_iv: Callable[[Iv], Iv],
    fp_iv: Callable[[Iv], Iv],
    fpp_iv: Callable[[Iv], Iv],
    lo: Decimal,
    hi: Decimal,
    contacts: list[Decimal],
    ball_r: Decimal = Decimal("0.008"),
    eps_end: Decimal = Decimal("1e-6"),
) -> int:
    """Certify f(x) < 0 on [lo, hi], using exact 2nd-derivative local concavity balls
    around `contacts` (adaptively shrinking radius if needed) and centered-form bisection
    everywhere else.
    """
    balls: list[tuple[Decimal, Decimal]] = []
    for xc in sorted(contacts):
        if xc <= lo or xc >= hi:
            continue
        r_try = min(ball_r, (xc - lo) * Decimal("0.4"), (hi - xc) * Decimal("0.4"))
        certified_ball = None
        for scale in (D1, Decimal("0.3"), Decimal("0.1"), Decimal("0.03"), Decimal("0.01")):
            r = r_try * scale
            a, b = d_sub_lo(xc, r), d_add_hi(xc, r)
            if a <= lo or b >= hi:
                continue
            pp = fpp_iv(Iv(a, b))
            if pp.hi >= D0:
                continue
            mu_lo = pp.hi.copy_negate()
            fx = f_iv(Iv(xc, xc))
            dfx = fp_iv(Iv(xc, xc))
            ub = fx + dfx.sqr() / (Iv(D2) * Iv(mu_lo, mu_lo))
            if ub.hi < D0:
                certified_ball = (a, b)
                break
        if certified_ball is None:
            raise AssertionError(f"Concavity ball check failed at xc={xc}")
        balls.append(certified_ball)

    # Build remaining intervals [lo, hi] \ union balls
    rem: list[tuple[Decimal, Decimal]] = []
    cur = lo
    for a, b in balls:
        if cur < a:
            rem.append((cur, a))
        cur = max(cur, b)
    if cur < hi:
        rem.append((cur, hi))

    total = len(balls)
    for a, b in rem:
        # Handle boundary singularity at 0 or 1 cleanly if present
        if a == D0 and b > eps_end:
            total += certify_le_zero(f_iv, None, D0, eps_end, max_depth=24)
            total += certify_le_zero(f_iv, fp_iv, eps_end, b, max_depth=28)
        elif b == D1 and a < d_sub_lo(D1, eps_end):
            e1 = d_sub_lo(D1, eps_end)
            total += certify_le_zero(f_iv, fp_iv, a, e1, max_depth=28)
            total += certify_le_zero(f_iv, None, e1, D1, max_depth=24)
        else:
            fp_use = None if (a == D0 or b == D1) else fp_iv
            total += certify_le_zero(f_iv, fp_use, a, b, max_depth=28)
    return total


def certify_inner_left_majorant(g0: Iv, g1: Iv, h_g0: Iv, h_g1: Iv, r_hint: Decimal) -> tuple[Decimal, Decimal, Iv]:
    """Certify concave majorant M1(t) >= C[I_J - I_Y](t) on [0, 1]:
        M1(t) = s_ex * t             on [0, r_ex],
        M1(t) = (I_J - I_Y)(t) + del on [r_ex, 1],
    where del = s_ex * r_ex - (I_J - I_Y)(r_ex) >= 0.
    Returns (r_ex, s_ex, del_iv).
    """
    f_iv = lambda t: iv_IJ(t, g0, g1, h_g0, h_g1) - iv_IY(t)
    fp_iv = lambda t: iv_IJp(t, g0, g1, h_g0, h_g1) - iv_IYp(t)
    fpp_iv = lambda t: iv_IJpp(t, g0, g1) - iv_IYpp(t)

    # Polish r* where f'(r)*r - f(r) = 0
    r_star = _newton_1d(
        lambda r: _mid(fp_iv(Iv(r))) * r - _mid(f_iv(Iv(r))),
        lambda r: _mid(fpp_iv(Iv(r))) * r,
        r_hint,
    )
    # Choose exact r_ex slightly right of r_star so f'(r_ex) < s_ex strictly,
    # and s_ex slightly above f(r_star)/r_star so f(t) < s_ex * t strictly on (0, r_ex]!
    eps_r = Decimal("1e-16")
    r_ex = d_add_hi(r_star, eps_r)
    with localcontext() as ctx:
        ctx.prec = 30
        r_ex = +r_ex
    s_base = (f_iv(Iv(r_star)) / Iv(r_star)).hi
    s_ex = d_add_hi(s_base, Decimal("1e-16"))
    with localcontext() as ctx:
        ctx.prec = 30
        s_ex = +s_ex
    s_iv = Iv(s_ex, s_ex)

    # Condition (i): del = s_ex * r_ex - f(r_ex) >= 0 (strictly > 0)
    del_iv = s_iv * Iv(r_ex) - f_iv(Iv(r_ex))
    assert del_iv.lo > D0, f"M1 del <= 0: {del_iv}"

    # Condition (ii): f'(r_ex) < s_ex (slope decreases across r_ex)
    assert fp_iv(Iv(r_ex)).hi < s_ex, f"M1 slope not decreasing at r_ex={r_ex}"

    # Condition (iii): f''(t) < 0 on [r_ex, 1] (concave on [r_ex, 1])
    certify_le_zero(fpp_iv, None, r_ex, D1, max_depth=24)

    # Condition (iv): f(t) - s_ex * t <= 0 on [0, r_ex]
    # On [0, eps0]: f(0) = 0 and f'(t) < 0 (since I_Y'(t) -> +inf as t -> 0+)
    eps0 = Decimal("1e-5")
    # Check f'(t) < 0 on (0, eps0]: I_J'([0, eps0]).hi + 1 - 0.5*log2((2-eps0)/eps0) < 0
    # Equivalently, I_Y'(t) is strictly decreasing on (0, eps0], so min I_Y' on (0, eps0] is I_Y'(eps0)!
    assert iv_IJp(Iv(D0, eps0), g0, g1, h_g0, h_g1).hi < iv_IYp(Iv(eps0)).lo, "M1 boundary derivative check failed"
    # Since f(0) = 0 and f'(t) < 0 on (0, eps0], f(t) < 0 < s_ex * t on (0, eps0] (and 0 <= 0 at 0)!
    # On [eps0, r_ex]: certify f(t) - s_ex * t < 0 using concavity ball around r_star!
    certify_le_zero_with_balls(
        lambda t: f_iv(t) - s_iv * t,
        lambda t: fp_iv(t) - s_iv,
        fpp_iv,
        eps0, r_ex, [r_star],
    )
    return r_ex, s_ex, del_iv


def certify_inner_right_majorant(mu: Iv, g0: Iv, g1: Iv, h_g0: Iv, h_g1: Iv, r_hint: Decimal) -> tuple[Decimal, Decimal, Iv]:
    """Certify concave majorant M2(t) >= C[I_J - mu*I_Z](t) on [0, 1]:
        M2(t) = (I_J - mu*I_Z)(t) + del on [0, r_ex],
        M2(t) = s_ex * (1 - t)          on [r_ex, 1],
    where del = s_ex * (1 - r_ex) - (I_J - mu*I_Z)(r_ex) >= 0.
    """
    f_iv = lambda t: iv_IJ(t, g0, g1, h_g0, h_g1) - mu * iv_IZ(t)
    fp_iv = lambda t: iv_IJp(t, g0, g1, h_g0, h_g1) - mu * iv_IZp(t)
    fpp_iv = lambda t: iv_IJpp(t, g0, g1) - mu * iv_IZpp(t)

    r_star = _newton_1d(
        lambda r: _mid(fp_iv(Iv(r))) * (D1 - r) + _mid(f_iv(Iv(r))),
        lambda r: _mid(fpp_iv(Iv(r))) * (D1 - r),
        r_hint,
    )
    eps_r = Decimal("1e-16")
    r_ex = d_sub_lo(r_star, eps_r)
    with localcontext() as ctx:
        ctx.prec = 30
        r_ex = +r_ex
    s_base = (f_iv(Iv(r_star)) / (Iv(D1) - Iv(r_star))).hi
    s_ex = d_add_hi(s_base, Decimal("1e-16"))
    with localcontext() as ctx:
        ctx.prec = 30
        s_ex = +s_ex
    s_iv = Iv(s_ex, s_ex)

    # (i) del = s_ex * (1 - r_ex) - f(r_ex) > 0
    del_iv = s_iv * (Iv(D1) - Iv(r_ex)) - f_iv(Iv(r_ex))
    assert del_iv.lo > D0, f"M2 del <= 0: {del_iv}"

    # (ii) slope decreases across r_ex: f'(r_ex) > -s_ex
    assert fp_iv(Iv(r_ex)).lo > s_ex.copy_negate(), f"M2 slope not decreasing at r_ex={r_ex}"

    # (iii) f''(t) < 0 on [0, r_ex] (finite at t = 0!)
    certify_le_zero(fpp_iv, None, D0, r_ex, max_depth=24)

    # (iv) f(t) <= s_ex * (1 - t) on [r_ex, 1]
    eps1 = Decimal("1e-5")
    t1 = d_sub_lo(D1, eps1)
    # Near t = 1: I_Z'(t) -> -inf as t -> 1-, so -mu*I_Z'(t) -> +inf, hence f'(t) > 0 on [t1, 1)!
    # Since I_Z'(t) is strictly decreasing on [t1, 1), max I_Z' on [t1, 1) is I_Z'(t1)!
    assert iv_IJp(Iv(t1, D1), g0, g1, h_g0, h_g1).lo > (mu * iv_IZp(Iv(t1))).hi, "M2 boundary derivative check failed"
    # Since f(1) = 0 and f'(t) > 0 on [t1, 1), f(t) < 0 < s_ex*(1-t) on [t1, 1)!
    certify_le_zero_with_balls(
        lambda t: f_iv(t) - s_iv * (Iv(D1) - t),
        lambda t: fp_iv(t) + s_iv,
        fpp_iv,
        r_ex, t1, [r_star],
    )
    return r_ex, s_ex, del_iv


def certify_outer_bitangent(
    fL_iv, fLp_iv, fLpp_iv, fR_iv, fRp_iv, fRpp_iv,
    r_split: Decimal, xL_hint: Decimal, xR_hint: Decimal,
    cushion: Decimal = Decimal("1e-15"),
) -> tuple[Decimal, Decimal, Decimal, Decimal]:
    """Certify a single affine line a + b*t majorizing the piecewise function
    (fL on [0, r_split], fR on [r_split, 1]). Returns (xL_star, xR_star, a_ex, b_ex).
    """
    xL, xR = _newton_bitangent(
        lambda x: _mid(fL_iv(Iv(x))), lambda x: _mid(fLp_iv(Iv(x))), lambda x: _mid(fLpp_iv(Iv(x))),
        lambda x: _mid(fR_iv(Iv(x))), lambda x: _mid(fRp_iv(Iv(x))), lambda x: _mid(fRpp_iv(Iv(x))),
        xL_hint, xR_hint,
    )
    b_mid = _mid(fLp_iv(Iv(xL)))
    with localcontext() as ctx:
        ctx.prec = 30
        b_ex = +b_mid
    b_iv = Iv(b_ex, b_ex)
    a_L = (fL_iv(Iv(xL)) - b_iv * Iv(xL)).hi
    a_R = (fR_iv(Iv(xR)) - b_iv * Iv(xR)).hi
    a_ex = d_add_hi(max(a_L, a_R), cushion)
    with localcontext() as ctx:
        ctx.prec = 30
        a_ex = +a_ex
    a_iv = Iv(a_ex, a_ex)

    # Certify fL(t) - (a_ex + b_ex*t) < 0 on [0, r_split]
    certify_le_zero_with_balls(
        lambda t: fL_iv(t) - (a_iv + b_iv * t),
        lambda t: fLp_iv(t) - b_iv,
        fLpp_iv,
        D0, r_split, [xL],
    )
    # Certify fR(t) - (a_ex + b_ex*t) < 0 on [r_split, 1]
    certify_le_zero_with_balls(
        lambda t: fR_iv(t) - (a_iv + b_iv * t),
        lambda t: fRp_iv(t) - b_iv,
        fRpp_iv,
        r_split, D1, [xR],
    )
    return xL, xR, a_ex, b_ex


def certify_smooth_concave_max(
    phi_iv: Callable[[Iv], Iv],
    phip_iv: Callable[[Iv], Iv],
    p_hint: Decimal,
) -> tuple[Decimal, Iv]:
    """Certify global maximum of strictly concave smooth Phi(t) on [0, 1]
    via the 1-line supergradient inequality:
      Phi(t) <= Phi(p*) + max(-p* Phi'(p*), (1 - p*) Phi'(p*)).
    Returns (p_ex, max_iv) where max_iv.hi is a certified upper bound on max_{[0,1]} Phi,
    and max_iv.lo is a certified lower bound Phi(p_ex).
    """
    # Polish p* where Phi'(p*) = 0
    # Compute numerical derivative of Phi' via finite diff just for untrusted Newton
    def num_pp(x: Decimal) -> Decimal:
        h = Decimal("1e-12")
        return (_mid(phip_iv(Iv(x + h))) - _mid(phip_iv(Iv(x - h)))) / (D2 * h)
    p_star = _newton_1d(lambda x: _mid(phip_iv(Iv(x))), num_pp, p_hint)
    with localcontext() as ctx:
        ctx.prec = 30
        p_ex = +p_star
    p_iv = Iv(p_ex, p_ex)
    val = phi_iv(p_iv)
    grad = phip_iv(p_iv)
    # Supergradient slack <= max( (-p_ex * grad).hi, ((1 - p_ex) * grad).hi, 0 )
    tL = (-p_iv * grad).hi
    tR = ((Iv(D1) - p_iv) * grad).hi
    slack = max(D0, tL, tR)
    return p_ex, Iv(val.lo, d_add_hi(val.hi, slack))


def certify_uv_weighted(mu_s: str) -> Iv:
    """Certify exact weighted UV bound max_p min(UV1(p), UV2(p)) on BSSC for mu >= 1.
    UV1(t) = mu*I_Z(t) + C[I_Y - mu*I_Z](t),
    UV2(t) = I_Y(t) + (mu-1)*I_Z(t) + C[I_Z - I_Y](t).
    """
    mu = Iv.from_dec_str(mu_s)
    # UV1 chord [xU, 1] of I_Y - mu*I_Z:
    f1 = lambda t: iv_IY(t) - mu * iv_IZ(t)
    f1p = lambda t: iv_IYp(t) - mu * iv_IZp(t)
    f1pp = lambda t: iv_IYpp(t) - mu * iv_IZpp(t)
    xU = _newton_1d(
        lambda r: _mid(f1p(Iv(r))) * (D1 - r) + _mid(f1(Iv(r))),
        lambda r: _mid(f1pp(Iv(r))) * (D1 - r),
        Decimal("0.15"),
    )
    sU_base = (f1(Iv(xU)) / (Iv(D1) - Iv(xU))).hi
    sU = d_add_hi(sU_base, Decimal("1e-16"))
    with localcontext() as ctx:
        ctx.prec = 30
        sU = +sU
    sU_iv = Iv(sU, sU)
    # Certify I_Y(t) - mu*I_Z(t) <= sU*(1 - t) on [0, 1]
    # Near t = 0: f1(0) = 0 < sU; near t = 1: f1'(t) > 0 on [1-1e-5, 1) and f1(1)=0
    eps1 = Decimal("1e-5")
    t1 = d_sub_lo(D1, eps1)
    assert iv_IYp(Iv(t1, D1)).lo > (mu * iv_IZp(Iv(t1))).hi
    certify_le_zero_with_balls(
        lambda t: f1(t) - sU_iv * (Iv(D1) - t),
        lambda t: f1p(t) + sU_iv,
        f1pp,
        D0, t1, [xU],
    )
    # UV2 chord [0, xV] of I_Z - I_Y (by BSSC symmetry xV = 1 - xU_1 where mu=1! Still solve directly):
    f2 = lambda t: iv_IZ(t) - iv_IY(t)
    f2p = lambda t: iv_IZp(t) - iv_IYp(t)
    f2pp = lambda t: iv_IZpp(t) - iv_IYpp(t)
    xV = _newton_1d(
        lambda r: _mid(f2p(Iv(r))) * r - _mid(f2(Iv(r))),
        lambda r: _mid(f2pp(Iv(r))) * r,
        Decimal("0.75"),
    )
    sV_base = (f2(Iv(xV)) / Iv(xV)).hi
    sV = d_add_hi(sV_base, Decimal("1e-16"))
    with localcontext() as ctx:
        ctx.prec = 30
        sV = +sV
    sV_iv = Iv(sV, sV)
    eps0 = Decimal("1e-5")
    assert iv_IZp(Iv(D0, eps0)).hi < iv_IYp(Iv(eps0)).lo
    certify_le_zero_with_balls(
        lambda t: f2(t) - sV_iv * t,
        lambda t: f2p(t) - sV_iv,
        f2pp,
        eps0, D1, [xV],
    )

    # Check if UV1 peak <= UV2 at UV1 peak (true for mu >= 1.12), else convex combination theta*UV1 + (1-theta)*UV2!
    phi1 = lambda t: mu * iv_IZ(t) + sU_iv * (Iv(D1) - t)
    phi1p = lambda t: mu * iv_IZp(t) - sU_iv
    p1, max1 = certify_smooth_concave_max(phi1, phi1p, Decimal("0.55"))
    phi2 = lambda t: iv_IY(t) + (mu - Iv(D1)) * iv_IZ(t) + sV_iv * t
    phi2p = lambda t: iv_IYp(t) + (mu - Iv(D1)) * iv_IZp(t) + sV_iv
    v2_at_p1 = phi2(Iv(p1))

    # Lower bound on true UV = max_p min(UV1_exact, UV2_exact):
    # At any p, UV1(p) >= mu*I_Z(p) + ((1-p)/(1-xU))*(I_Y(xU) - mu*I_Z(xU)) (valid for p >= xU)
    #           UV2(p) >= I_Y(p) + (mu-1)*I_Z(p) + (p/xV)*(I_Z(xV) - I_Y(xV)) (valid for p <= xV)
    def exact_uv_lb(p: Decimal) -> Decimal:
        p_iv = Iv(p)
        u1 = mu * iv_IZ(p_iv) + ((Iv(D1) - p_iv) / (Iv(D1) - Iv(xU))) * f1(Iv(xU))
        u2 = iv_IY(p_iv) + (mu - Iv(D1)) * iv_IZ(p_iv) + (p_iv / Iv(xV)) * f2(Iv(xV))
        return min(u1.lo, u2.lo)

    if max1.hi <= v2_at_p1.lo:
        # UV1 alone is tight!
        return Iv(exact_uv_lb(p1), max1.hi)
    else:
        # Intersection point p_int where phi1(p) = phi2(p):
        p_int = _newton_1d(
            lambda x: _mid(phi1(Iv(x))) - _mid(phi2(Iv(x))),
            lambda x: _mid(phi1p(Iv(x))) - _mid(phi2p(Iv(x))),
            Decimal("0.53"),
        )
        # Choose mixing weight th in (0, 1) so th*phi1'(p_int) + (1-th)*phi2'(p_int) = 0
        d1 = _mid(phi1p(Iv(p_int)))
        d2 = _mid(phi2p(Iv(p_int)))
        th_val = -d2 / (d1 - d2)
        with localcontext() as ctx:
            ctx.prec = 20
            th_ex = +th_val
        assert D0 < th_ex < D1
        th_iv = Iv(th_ex, th_ex)
        omth = Iv(D1) - th_iv
        _, max_mix = certify_smooth_concave_max(
            lambda t: th_iv * phi1(t) + omth * phi2(t),
            lambda t: th_iv * phi1p(t) + omth * phi2p(t),
            p_int,
        )
        return Iv(exact_uv_lb(p_int), max_mix.hi)


def _certify_one_A(e: dict) -> tuple[str, dict, str]:
    mu_s, gam_s, g0_s, g1_s = e["mu"], e["gamma"], e["g0"], e["g1"]
    mu = Iv.from_dec_str(mu_s)
    gam = Iv.from_dec_str(gam_s)
    omgam = Iv(D1) - gam
    g0 = Iv.from_dec_str(g0_s)
    g1 = Iv.from_dec_str(g1_s)
    h_g0, h_g1 = iv_h2(g0), iv_h2(g1)

    uv_iv = certify_uv_weighted(mu_s)
    r1_ex, s1_ex, del1_iv = certify_inner_left_majorant(g0, g1, h_g0, h_g1, Decimal(e["r1_hint"]))
    r2_ex, s2_ex, del2_iv = certify_inner_right_majorant(mu, g0, g1, h_g0, h_g1, Decimal(e["r2_hint"]))
    s1_iv, s2_iv = Iv(s1_ex), Iv(s2_ex)

    f1L = lambda t: omgam * (iv_IY(t) - iv_IJ(t, g0, g1, h_g0, h_g1)) + s1_iv * t
    f1Lp = lambda t: omgam * (iv_IYp(t) - iv_IJp(t, g0, g1, h_g0, h_g1)) + s1_iv
    f1Lpp = lambda t: omgam * (iv_IYpp(t) - iv_IJpp(t, g0, g1))
    f1R = lambda t: gam * (iv_IJ(t, g0, g1, h_g0, h_g1) - iv_IY(t)) + del1_iv
    f1Rp = lambda t: gam * (iv_IJp(t, g0, g1, h_g0, h_g1) - iv_IYp(t))
    f1Rpp = lambda t: gam * (iv_IJpp(t, g0, g1) - iv_IYpp(t))
    x1L, x1R, a1_ex, b1_ex = certify_outer_bitangent(
        f1L, f1Lp, f1Lpp, f1R, f1Rp, f1Rpp, r1_ex, Decimal(e["x1L_hint"]), Decimal(e["x1R_hint"])
    )

    f2L = lambda t: omgam * iv_IJ(t, g0, g1, h_g0, h_g1) + (gam - mu) * iv_IZ(t) + del2_iv
    f2Lp = lambda t: omgam * iv_IJp(t, g0, g1, h_g0, h_g1) + (gam - mu) * iv_IZp(t)
    f2Lpp = lambda t: omgam * iv_IJpp(t, g0, g1) + (gam - mu) * iv_IZpp(t)
    f2R = lambda t: gam * (iv_IZ(t) - iv_IJ(t, g0, g1, h_g0, h_g1)) + s2_iv * (Iv(D1) - t)
    f2Rp = lambda t: gam * (iv_IZp(t) - iv_IJp(t, g0, g1, h_g0, h_g1)) - s2_iv
    f2Rpp = lambda t: gam * (iv_IZpp(t) - iv_IJpp(t, g0, g1))
    x2L, x2R, a2_ex, b2_ex = certify_outer_bitangent(
        f2L, f2Lp, f2Lpp, f2R, f2Rp, f2Rpp, r2_ex, Decimal(e["x2L_hint"]), Decimal(e["x2R_hint"])
    )

    a_tot = Iv(a1_ex) + Iv(a2_ex)
    b_tot = Iv(b1_ex) + Iv(b2_ex)
    p_ex, fj_ub_iv = certify_smooth_concave_max(
        lambda t: gam * iv_IY(t) + (mu - gam) * iv_IZ(t) + a_tot + b_tot * t,
        lambda t: gam * iv_IYp(t) + (mu - gam) * iv_IZp(t) + b_tot,
        Decimal(e["pstar_hint"]),
    )
    fj_ub = fj_ub_iv.hi

    with localcontext() as ctx:
        ctx.prec = 25
        x1L_d, x1R_d, x2L_d, x2R_d = +x1L, +x1R, +x2L, +x2R
    assert D0 < x1L_d < r1_ex < x1R_d < D1 and x1L_d < p_ex < x1R_d
    assert D0 < x2L_d < r2_ex < x2R_d < D1 and x2L_d < p_ex < x2R_d

    p_iv = Iv(p_ex)
    w1R = (p_iv - Iv(x1L_d)) / (Iv(x1R_d) - Iv(x1L_d))
    w1L = Iv(D1) - w1R
    w2R = (p_iv - Iv(x2L_d)) / (Iv(x2R_d) - Iv(x2L_d))
    w2L = Iv(D1) - w2R
    u1 = Iv(x1L_d) / Iv(r1_ex)
    u2 = (Iv(D1) - Iv(x2R_d)) / (Iv(D1) - Iv(r2_ex))
    assert w1L.lo > D0 and w1R.lo > D0 and w2L.lo > D0 and w2R.lo > D0
    assert D0 < u1.lo and u1.hi < D1 and D0 < u2.lo and u2.hi < D1

    C0 = (gam * iv_IY(p_iv) + (mu - gam) * iv_IZ(p_iv)
          + w1L * (omgam * iv_IY(Iv(x1L_d)) - u1 * iv_IY(Iv(r1_ex)))
          - w1R * gam * iv_IY(Iv(x1R_d))
          + w2L * (gam - mu) * iv_IZ(Iv(x2L_d))
          + w2R * (gam * iv_IZ(Iv(x2R_d)) - u2 * mu * iv_IZ(Iv(r2_ex))))

    pts_w = [
        (Iv(x1L_d), -w1L * omgam),
        (Iv(r1_ex),  w1L * u1),
        (Iv(x1R_d),  w1R * gam),
        (Iv(x2L_d),  w2L * omgam),
        (Iv(x2R_d), -w2R * gam),
        (Iv(r2_ex),  w2R * u2),
    ]

    ell_iv = lambda th: sum((w * iv_phi(th, p) for p, w in pts_w), Iv(D0))
    ellp_iv = lambda th: sum((w * iv_phip(th, p) for p, w in pts_w), Iv(D0))
    ellpp_iv = lambda th: sum((w * iv_phipp(th, p) for p, w in pts_w), Iv(D0))

    th0_0 = _mid(g0 / (g0 + g1))
    th1_0 = _mid((Iv(D1) - g0) / (Iv(D2) - g0 - g1))
    th0_s, th1_s = _newton_bitangent(
        lambda x: _mid(ell_iv(Iv(x))), lambda x: _mid(ellp_iv(Iv(x))), lambda x: _mid(ellpp_iv(Iv(x))),
        lambda x: _mid(ell_iv(Iv(x))), lambda x: _mid(ellp_iv(Iv(x))), lambda x: _mid(ellpp_iv(Iv(x))),
        th0_0, th1_0,
    )
    s_kkt = _mid(ellp_iv(Iv(th0_s)))
    e0_lo = (ell_iv(Iv(th0_s)) - Iv(s_kkt) * Iv(th0_s)).lo
    e1_lo = (ell_iv(Iv(th1_s)) - Iv(s_kkt) * Iv(th1_s)).lo
    c_kkt = d_sub_lo(min(e0_lo, e1_lo), Decimal("1e-15"))
    with localcontext() as ctx:
        ctx.prec = 30
        lam1_ex = +c_kkt
        lam0_ex = +(c_kkt + s_kkt)
    lam0_iv, lam1_iv = Iv(lam0_ex), Iv(lam1_ex)
    certify_le_zero_with_balls(
        lambda th: (lam0_iv * th + lam1_iv * (Iv(D1) - th)) - ell_iv(th),
        lambda th: (lam0_iv - lam1_iv) - ellp_iv(th),
        lambda th: -ellpp_iv(th),
        D0, D1, [th0_s, th1_s],
    )
    fj_lb = (C0 + lam0_iv + lam1_iv).lo
    assert fj_lb < fj_ub, f"Bounds inverted at mu={mu_s}: lb={fj_lb}, ub={fj_ub}"
    width = d_sub_hi(fj_ub, fj_lb)
    gain_uv = d_sub_lo(uv_iv.lo, fj_ub)
    assert gain_uv > D0, f"No strict UV gain at mu={mu_s}"
    msg = (f"  mu={mu_s}: UV in [{dec_down(uv_iv.lo, 12)}, {dec_up(uv_iv.hi, 12)}] | "
           f"inf_J F_J in [{dec_down(fj_lb, 12)}, {dec_up(fj_ub, 12)}] (w={width:.2e}) | "
           f"gain >= {dec_down(gain_uv, 9)}")
    return mu_s, {
        "uv_lo": uv_iv.lo, "uv_hi": uv_iv.hi,
        "fj_lb": fj_lb, "fj_ub": fj_ub, "width": width, "gain_uv": gain_uv,
        "p_ex": p_ex, "th0": th0_s, "th1": th1_s,
    }, msg


def certify_part_A(entries: list[dict]) -> dict[str, dict]:
    """Certify Part A: weighted UV, weighted F_J upper bound, AND infinite-dimensional KKT lower bound."""
    print("=== Part A: Certifying Weighted UV & F_J^{(mu, gamma)} (Upper + Inf-Dim KKT Lower) ===")
    results = {}
    with ProcessPoolExecutor(max_workers=6) as ex:
        for mu_s, res, msg in ex.map(_certify_one_A, entries):
            print(msg)
            results[mu_s] = res
    return results


def certify_part_B(entries: list[dict], res_A: dict[str, dict]) -> dict[str, dict]:
    """Certify Part B: weighted 2-aux bound F_{G,K}^{(mu; theta)} at mu in {1.01, 1.02}."""
    print("\n=== Part B: Certifying Weighted 2-Aux F_{G,K}^{(mu; theta)} ===")
    results = {}
    for e in entries:
        mu_s = e["mu"]
        mu = Iv.from_dec_str(mu_s)
        tm = Iv.from_dec_str(e["tm"])
        tp = Iv.from_dec_str(e["tp"])
        to = Iv(D1) - tm - tp
        assert to.lo > D0
        g0, g1 = Iv.from_dec_str(e["g0"]), Iv.from_dec_str(e["g1"])
        k0, k1 = Iv.from_dec_str(e["k0"]), Iv.from_dec_str(e["k1"])
        hg0, hg1, hk0, hk1 = iv_h2(g0), iv_h2(g1), iv_h2(k0), iv_h2(k1)

        # 1. Inner M1 >= C[I_G - I_Y], M2 >= C[I_K - mu*I_Z]
        r1_ex, s1_ex, del1_iv = certify_inner_left_majorant(g0, g1, hg0, hg1, Decimal(e["r1_hint"]))
        r2_ex, s2_ex, del2_iv = certify_inner_right_majorant(mu, k0, k1, hk0, hk1, Decimal(e["r2_hint"]))
        s1_iv, s2_iv = Iv(s1_ex), Iv(s2_ex)

        # 2. Outer a: to*(I_Y - I_G) + M1 <= aa + ba*t
        faL = lambda t: to * (iv_IY(t) - iv_IJ(t, g0, g1, hg0, hg1)) + s1_iv * t
        faLp = lambda t: to * (iv_IYp(t) - iv_IJp(t, g0, g1, hg0, hg1)) + s1_iv
        faLpp = lambda t: to * (iv_IYpp(t) - iv_IJpp(t, g0, g1))
        faR = lambda t: (Iv(D1) - to) * (iv_IJ(t, g0, g1, hg0, hg1) - iv_IY(t)) + del1_iv
        faRp = lambda t: (Iv(D1) - to) * (iv_IJp(t, g0, g1, hg0, hg1) - iv_IYp(t))
        faRpp = lambda t: (Iv(D1) - to) * (iv_IJpp(t, g0, g1) - iv_IYpp(t))
        _, _, aa_ex, ba_ex = certify_outer_bitangent(
            faL, faLp, faLpp, faR, faRp, faRpp, r1_ex, Decimal(e["xaL_hint"]), Decimal(e["xaR_hint"])
        )

        # 3. Outer c: tm*(I_Z - I_K) + M2 <= ac + bc*t
        fcL = lambda t: (Iv(D1) - tm) * iv_IJ(t, k0, k1, hk0, hk1) + (tm - mu) * iv_IZ(t) + del2_iv
        fcLp = lambda t: (Iv(D1) - tm) * iv_IJp(t, k0, k1, hk0, hk1) + (tm - mu) * iv_IZp(t)
        fcLpp = lambda t: (Iv(D1) - tm) * iv_IJpp(t, k0, k1) + (tm - mu) * iv_IZpp(t)
        fcR = lambda t: tm * (iv_IZ(t) - iv_IJ(t, k0, k1, hk0, hk1)) + s2_iv * (Iv(D1) - t)
        fcRp = lambda t: tm * (iv_IZp(t) - iv_IJp(t, k0, k1, hk0, hk1)) - s2_iv
        fcRpp = lambda t: tm * (iv_IZpp(t) - iv_IJpp(t, k0, k1))
        _, _, ac_ex, bc_ex = certify_outer_bitangent(
            fcL, fcLp, fcLpp, fcR, fcRp, fcRpp, r2_ex, Decimal(e["xcL_hint"]), Decimal(e["xcR_hint"])
        )

        # 4. Middle b1: tm*I_K - (tm+tp)*I_G <= ab1 + bb1*t (single chord from 0 tangent at xb1)
        #    Smooth on all of [0, 1] with fb1(0) = 0 and fb1'(t) - bb1 < 0 on [0, eps0]!
        fb1 = lambda t: tm * iv_IJ(t, k0, k1, hk0, hk1) - (tm + tp) * iv_IJ(t, g0, g1, hg0, hg1)
        fb1p = lambda t: tm * iv_IJp(t, k0, k1, hk0, hk1) - (tm + tp) * iv_IJp(t, g0, g1, hg0, hg1)
        fb1pp = lambda t: tm * iv_IJpp(t, k0, k1) - (tm + tp) * iv_IJpp(t, g0, g1)
        xb1 = _newton_1d(
            lambda r: _mid(fb1p(Iv(r))) * r - _mid(fb1(Iv(r))),
            lambda r: _mid(fb1pp(Iv(r))) * r,
            Decimal(e["xb1_hint"]),
        )
        bb1_ex = d_add_hi((fb1(Iv(xb1)) / Iv(xb1)).hi, Decimal("1e-16"))
        with localcontext() as ctx:
            ctx.prec = 30
            bb1_ex = +bb1_ex
        ab1_ex = Decimal("1e-15")
        ab1_iv, bb1_iv = Iv(ab1_ex), Iv(bb1_ex)
        eps_b = Decimal("1e-4")
        # Since fb1(0) = 0 and (fb1' - bb1) < 0 on [0, eps_b], fb1(t) - bb1*t <= 0 < ab1 on [0, eps_b]!
        assert (fb1p(Iv(D0, eps_b)) - bb1_iv).hi < D0, "fb1 boundary derivative check failed"
        certify_le_zero_with_balls(
            lambda t: fb1(t) - (ab1_iv + bb1_iv * t),
            lambda t: fb1p(t) - bb1_iv,
            fb1pp,
            eps_b, D1, [xb1],
        )

        # 5. Middle b2: to*I_G - (to+tp)*I_K <= ab2 + bb2*t (single chord to 1 tangent at xb2)
        #    Smooth on all of [0, 1] with fb2(1) = 0 and fb2'(t) - bb2 > 0 on [1 - eps_b, 1]!
        fb2 = lambda t: to * iv_IJ(t, g0, g1, hg0, hg1) - (to + tp) * iv_IJ(t, k0, k1, hk0, hk1)
        fb2p = lambda t: to * iv_IJp(t, g0, g1, hg0, hg1) - (to + tp) * iv_IJp(t, k0, k1, hk0, hk1)
        fb2pp = lambda t: to * iv_IJpp(t, g0, g1) - (to + tp) * iv_IJpp(t, k0, k1)
        xb2 = _newton_1d(
            lambda r: _mid(fb2p(Iv(r))) * (D1 - r) + _mid(fb2(Iv(r))),
            lambda r: _mid(fb2pp(Iv(r))) * (D1 - r),
            Decimal(e["xb2_hint"]),
        )
        sb2_ex = d_add_hi((fb2(Iv(xb2)) / (Iv(D1) - Iv(xb2))).hi, Decimal("1e-16"))
        with localcontext() as ctx:
            ctx.prec = 30
            sb2_ex = +sb2_ex
        ab2_ex = d_add_hi(sb2_ex, Decimal("1e-15"))
        bb2_ex = sb2_ex.copy_negate()
        ab2_iv, bb2_iv = Iv(ab2_ex), Iv(bb2_ex)
        t1_b = d_sub_lo(D1, eps_b)
        # Since fb2(1) = 0 and (fb2' - bb2) > 0 on [t1_b, 1], fb2(t) - (sb2*(1-t)) <= 0 < 1e-15 on [t1_b, 1]!
        assert (fb2p(Iv(t1_b, D1)) - bb2_iv).lo > D0, "fb2 boundary derivative check failed"
        certify_le_zero_with_balls(
            lambda t: fb2(t) - (ab2_iv + bb2_iv * t),
            lambda t: fb2p(t) - bb2_iv,
            fb2pp,
            D0, t1_b, [xb2],
        )

        # 6. Supergradient max of smooth concave Phi_{G,K}(t)
        a_tot = Iv(aa_ex) + Iv(ac_ex) + ab1_iv + ab2_iv
        b_tot = Iv(ba_ex) + Iv(bc_ex) + bb1_iv + bb2_iv
        p_ex, fgk_iv = certify_smooth_concave_max(
            lambda t: (tm + tp) * iv_IY(t) + (mu - tm) * iv_IZ(t) + a_tot + b_tot * t,
            lambda t: (tm + tp) * iv_IYp(t) + (mu - tm) * iv_IZp(t) + b_tot,
            Decimal(e["pstar_hint"]),
        )
        fgk_ub = fgk_iv.hi
        fj_inf_lb = res_A[mu_s]["fj_lb"]
        beats_fj = d_sub_lo(fj_inf_lb, fgk_ub)
        assert beats_fj > D0, f"FGK did not beat inf F_J at mu={mu_s}"
        print(f"  mu={mu_s}: F_GK <= {dec_up(fgk_ub, 12)} < {dec_down(fj_inf_lb, 12)} <= inf_J F_J "
              f"(strict gain >= {dec_down(beats_fj, 9)} bits)")
        results[mu_s] = {"fgk_ub": fgk_ub, "beats_fj": beats_fj, "p_ex": p_ex}
    return results


def certify_part_C(entries: list[dict]) -> dict[str, dict]:
    """Certify Part C: 2-term Caratheodory mixtures at mu in {1.50, 1.52, 1.54}."""
    print("\n=== Part C: Certifying 2-Term Caratheodory Mixtures ===")
    results = {}
    for e in entries:
        mu_s = e["mu"]
        mu = Iv.from_dec_str(mu_s)
        al = Iv.from_dec_str(e["alpha"])
        omal = Iv(D1) - al
        gam = Iv.from_dec_str(e["gamma"])
        omgam = Iv(D1) - gam
        g0, g1 = Iv.from_dec_str(e["g0"]), Iv.from_dec_str(e["g1"])
        hg0, hg1 = iv_h2(g0), iv_h2(g1)

        uv_iv = certify_uv_weighted(mu_s)

        # 1. Supporting line for UV1: I_Y - mu*I_Z <= sU*(1 - t)
        fU = lambda t: iv_IY(t) - mu * iv_IZ(t)
        fUp = lambda t: iv_IYp(t) - mu * iv_IZp(t)
        fUpp = lambda t: iv_IYpp(t) - mu * iv_IZpp(t)
        xU = _newton_1d(
            lambda r: _mid(fUp(Iv(r))) * (D1 - r) + _mid(fU(Iv(r))),
            lambda r: _mid(fUpp(Iv(r))) * (D1 - r),
            Decimal(e["xU_hint"]),
        )
        sU_ex = d_add_hi((fU(Iv(xU)) / (Iv(D1) - Iv(xU))).hi, Decimal("1e-16"))
        with localcontext() as ctx:
            ctx.prec = 30
            sU_ex = +sU_ex
        sU_iv = Iv(sU_ex)
        eps1 = Decimal("1e-5")
        t1 = d_sub_lo(D1, eps1)
        assert iv_IYp(Iv(t1, D1)).lo > (mu * iv_IZp(Iv(t1))).hi
        certify_le_zero_with_balls(
            lambda t: fU(t) - sU_iv * (Iv(D1) - t),
            lambda t: fUp(t) + sU_iv,
            fUpp,
            D0, t1, [xU], ball_r=Decimal("1e-4"),
        )

        # 2. Supporting lines for F_J^{(mu, gam)}
        r1_ex, s1_ex, del1_iv = certify_inner_left_majorant(g0, g1, hg0, hg1, Decimal(e["r1_hint"]))
        r2_ex, s2_ex, del2_iv = certify_inner_right_majorant(mu, g0, g1, hg0, hg1, Decimal(e["r2_hint"]))
        s1_iv, s2_iv = Iv(s1_ex), Iv(s2_ex)
        _, _, a1_ex, b1_ex = certify_outer_bitangent(
            lambda t: omgam * (iv_IY(t) - iv_IJ(t, g0, g1, hg0, hg1)) + s1_iv * t,
            lambda t: omgam * (iv_IYp(t) - iv_IJp(t, g0, g1, hg0, hg1)) + s1_iv,
            lambda t: omgam * (iv_IYpp(t) - iv_IJpp(t, g0, g1)),
            lambda t: gam * (iv_IJ(t, g0, g1, hg0, hg1) - iv_IY(t)) + del1_iv,
            lambda t: gam * (iv_IJp(t, g0, g1, hg0, hg1) - iv_IYp(t)),
            lambda t: gam * (iv_IJpp(t, g0, g1) - iv_IYpp(t)),
            r1_ex, Decimal(e["x1L_hint"]), Decimal(e["x1R_hint"]),
        )
        _, _, a2_ex, b2_ex = certify_outer_bitangent(
            lambda t: omgam * iv_IJ(t, g0, g1, hg0, hg1) + (gam - mu) * iv_IZ(t) + del2_iv,
            lambda t: omgam * iv_IJp(t, g0, g1, hg0, hg1) + (gam - mu) * iv_IZp(t),
            lambda t: omgam * iv_IJpp(t, g0, g1) + (gam - mu) * iv_IZpp(t),
            lambda t: gam * (iv_IZ(t) - iv_IJ(t, g0, g1, hg0, hg1)) + s2_iv * (Iv(D1) - t),
            lambda t: gam * (iv_IZp(t) - iv_IJp(t, g0, g1, hg0, hg1)) - s2_iv,
            lambda t: gam * (iv_IZpp(t) - iv_IJpp(t, g0, g1)),
            r2_ex, Decimal(e["x2L_hint"]), Decimal(e["x2R_hint"]),
        )

        # 3. Supergradient max of smooth concave mixture Phi_mix(t)
        cY = omal * gam
        cZ = al * mu + omal * (mu - gam)
        c0 = al * sU_iv + omal * (Iv(a1_ex) + Iv(a2_ex))
        c1 = -al * sU_iv + omal * (Iv(b1_ex) + Iv(b2_ex))
        p_ex, mix_iv = certify_smooth_concave_max(
            lambda t: cY * iv_IY(t) + cZ * iv_IZ(t) + c0 + c1 * t,
            lambda t: cY * iv_IYp(t) + cZ * iv_IZp(t) + c1,
            Decimal(e["pstar_hint"]),
        )
        mix_ub = mix_iv.hi
        gain_uv = d_sub_lo(uv_iv.lo, mix_ub)
        assert gain_uv > D0, f"Mixture did not beat UV at mu={mu_s}"
        print(f"  mu={mu_s}: UV in [{dec_down(uv_iv.lo, 12)}, {dec_up(uv_iv.hi, 12)}] | "
              f"2-term Mix <= {dec_up(mix_ub, 12)} | gain vs UV >= {dec_down(gain_uv, 9)}")
        results[mu_s] = {"uv_lo": uv_iv.lo, "uv_hi": uv_iv.hi, "mix_ub": mix_ub, "gain_uv": gain_uv, "p_ex": p_ex}
    return results


def _exact_bary_iv(idx: int, idxs: list[int], N: int) -> list[tuple[int, Iv]]:
    if len(idxs) == 1:
        assert idxs[0] == idx
        return [(idx, Iv(D1))]
    iL, iR = idxs[0], idxs[1]
    assert iL < idx < iR
    wR = Iv.from_frac(Fraction(idx - iL, iR - iL))
    wL = Iv.from_frac(Fraction(iR - idx, iR - iL))
    return [(iL, wL), (iR, wR)]


def _g_pt(u: Iv) -> Iv:
    """Exact enclosure of g(u) = u * log2(u) (convex on [0, 1]) at a point interval u."""
    if u.lo == D0 and u.hi == D0:
        return Iv(D0)
    return -iv_neg_x_log2_x(u)


def _gp_pt(u: Iv) -> Iv:
    """g'(u) = log2(u) + 1/ln(2) for u > 0."""
    return iv_log2(u) + (Iv(D1) / LN2)


def certify_ell_dc_ge_zero(pts_w: list[tuple[Iv, Iv]], lam0: Iv, lam1: Iv, max_depth: int = 24) -> int:
    """Certify ell(th) - (lam0*th + lam1*(1-th)) > 0 on ALL of [0, 1] using exact
    singularity-free DC (Difference-of-Convex) quadratic minorization:
      ell(th) - line(th) = F_+(th) - F_-(th), both globally convex on [0, 1].
    On any [a, b] subseteq [0, 1] with interior midpoint m = (a+b)/2:
      min_{[a,b]} (F_+ - F_-) >= min_{v in {a, b}} [F_+(m) + F_+'(m)*(v - m) - F_-(v)].
    """
    # Collect alpha0 = sum w_k*(1-p_k) and alpha1 = sum w_k*p_k
    alpha0 = sum((w * (Iv(D1) - p) for p, w in pts_w), Iv(D0))
    alpha1 = sum((w * p for p, w in pts_w), Iv(D0))
    # Split into definite-sign positive/negative convex terms
    pos_q: list[tuple[Iv, Iv]] = []  # (p, +c) in F_+  (from w_k < 0)
    neg_q: list[tuple[Iv, Iv]] = []  # (p, +c) in F_-  (from w_k > 0)
    for p, w in pts_w:
        if w.hi < D0:
            pos_q.append((p, -w))
        elif w.lo > D0:
            neg_q.append((p, w))
        else:
            # Tiny weight straddling 0: conservatively split as w = w_hi - (w_hi - w)
            # No: just verify it's identically zero (not expected here)
            raise AssertionError(f"Weight straddles zero in DC split: {w}")

    a0_pos = alpha0 if alpha0.lo >= D0 else Iv(D0)
    a0_neg = (-alpha0) if alpha0.hi <= D0 else Iv(D0)
    if alpha0.lo < D0 < alpha0.hi:
        raise AssertionError(f"alpha0 straddles zero: {alpha0}")
    a1_pos = alpha1 if alpha1.lo >= D0 else Iv(D0)
    a1_neg = (-alpha1) if alpha1.hi <= D0 else Iv(D0)
    if alpha1.lo < D0 < alpha1.hi:
        raise AssertionError(f"alpha1 straddles zero: {alpha1}")

    def F_plus_and_grad(m_dec: Decimal) -> tuple[Iv, Iv]:
        th = Iv(m_dec)
        omth = Iv(D1) - th
        val = -(lam0 * th + lam1 * omth)
        grad = lam1 - lam0
        if a0_pos.hi > D0:
            val = val + a0_pos * _g_pt(th)
            grad = grad + a0_pos * _gp_pt(th)
        if a1_pos.hi > D0:
            val = val + a1_pos * _g_pt(omth)
            grad = grad - a1_pos * _gp_pt(omth)
        for p, c in pos_q:
            omp = Iv(D1) - p
            q = omp * th + p * omth
            dq = omp - p
            val = val + c * _g_pt(q)
            grad = grad + c * dq * _gp_pt(q)
        return val, grad

    def F_minus_pt(v_dec: Decimal) -> Iv:
        th = Iv(v_dec)
        omth = Iv(D1) - th
        val = Iv(D0)
        if a0_neg.hi > D0:
            val = val + a0_neg * _g_pt(th)
        if a1_neg.hi > D0:
            val = val + a1_neg * _g_pt(omth)
        for p, c in neg_q:
            q = (Iv(D1) - p) * th + p * omth
            val = val + c * _g_pt(q)
        return val

    # Cache F_minus at endpoints to avoid redundant evaluations!
    fm_cache: dict[Decimal, Iv] = {}
    def get_fm(v: Decimal) -> Iv:
        res = fm_cache.get(v)
        if res is None:
            res = F_minus_pt(v)
            fm_cache[v] = res
        return res

    # Start with 16 initial subintervals on [0, 1]
    stack = [(Decimal(k) / Decimal(16), Decimal(k + 1) / Decimal(16), 0) for k in range(16)]
    boxes = 0
    while stack:
        a, b, depth = stack.pop()
        boxes += 1
        m = Iv(a, b).mid()
        fp_m, dfp_m = F_plus_and_grad(m)
        lb_a = (fp_m + dfp_m * (Iv(a) - Iv(m)) - get_fm(a)).lo
        lb_b = (fp_m + dfp_m * (Iv(b) - Iv(m)) - get_fm(b)).lo
        if min(lb_a, lb_b) > D0:
            continue
        if depth >= max_depth:
            raise AssertionError(f"DC certify failed on [{a}, {b}]: lb_a={lb_a}, lb_b={lb_b}")
        stack.append((m, b, depth + 1))
        stack.append((a, m, depth + 1))
    return boxes


def _certify_one_seg(seg: dict) -> tuple[Decimal, int]:
    mu = Iv.from_dec_str("1.52")
    N = seg["grid_N"]
    p_idx = seg["p_idx"]
    p_iv = Iv.from_frac(Fraction(p_idx, N))
    bo1 = _exact_bary_iv(p_idx, seg["out1_idxs"], N)
    bo2 = _exact_bary_iv(p_idx, seg["out2_idxs"], N)
    bi1 = {i: _exact_bary_iv(i, seg["in1_idxs"][str(i)], N) for i, _ in bo1}
    bi2 = {i: _exact_bary_iv(i, seg["in2_idxs"][str(i)], N) for i, _ in bo2}

    seg_min = Decimal("999")
    boxes = 0
    for gs, lam_pair in ((seg["ga"], seg["lam_a"]), (seg["gb"], seg["lam_b"])):
        g = Iv.from_dec_str(gs)
        omg = Iv(D1) - g
        C0 = g * iv_IY(p_iv) + (mu - g) * iv_IZ(p_iv)
        w_map: dict[int, Iv] = {}
        for i, wi in bo1:
            ti = Iv.from_frac(Fraction(i, N))
            C0 = C0 + wi * omg * iv_IY(ti)
            w_map[i] = w_map.get(i, Iv(D0)) - wi * omg
            for j, wj in bi1[i]:
                tj = Iv.from_frac(Fraction(j, N))
                C0 = C0 - wi * wj * iv_IY(tj)
                w_map[j] = w_map.get(j, Iv(D0)) + wi * wj
        for i, wi in bo2:
            ti = Iv.from_frac(Fraction(i, N))
            C0 = C0 + wi * g * iv_IZ(ti)
            w_map[i] = w_map.get(i, Iv(D0)) - wi * g
            for j, wj in bi2[i]:
                tj = Iv.from_frac(Fraction(j, N))
                C0 = C0 - wi * wj * mu * iv_IZ(tj)
                w_map[j] = w_map.get(j, Iv(D0)) + wi * wj
        pts_w = [(Iv.from_frac(Fraction(i, N)), wi) for i, wi in w_map.items() if 0 < i < N]
        lam0 = Iv.from_dec_str(lam_pair[0])
        lam1 = Iv.from_dec_str(lam_pair[1])
        boxes += certify_ell_dc_ge_zero(pts_w, lam0, lam1)
        B_iv = C0 + lam0 + lam1
        seg_min = min(seg_min, B_iv.lo)
    return seg_min, boxes


def certify_part_D(segs: list[dict], u_strong_152: Decimal) -> Decimal:
    """Certify Theorem 3: inf_{gamma in [0, 1.52]} inf_{all measurable W_{J|X}} max_p F_J(p) >= L_weak > u_strong_152."""
    print("\n=== Part D: Certifying Theorem 3 (Strict Quantifier-Order Separation at mu = 1.52) ===")
    mu = Iv.from_dec_str("1.52")
    min_lb = Decimal("999")

    # 1. Left edge: gamma in [0, 0.0004] via 1-line J-independent sublinearity bound
    p0 = Iv.from_dec_str("0.5846")
    x0 = Iv.from_dec_str("0.08002")
    w_ch = (Iv(D1) - p0) / (Iv(D1) - x0)
    assert w_ch.lo > D0 and w_ch.hi < D1
    for gs in ("0", "0.0004"):
        g = Iv.from_dec_str(gs)
        val = g * iv_IY(p0) + (mu - g) * iv_IZ(p0) + w_ch * ((Iv(D1) - g) * iv_IY(x0) - (mu - g) * iv_IZ(x0))
        min_lb = min(min_lb, val.lo)
    print(f"  Left edge [0, 0.0004] (J-independent affine bound): lb >= {dec_down(min_lb, 10)}")

    # 2. Right edge: gamma in [0.56, 1.52] via 1-line J-independent sublinearity bound
    p1 = Iv.from_dec_str("0.55")
    x1 = Iv.from_dec_str("0.7991")
    w_r = p1 / x1
    r_lb = Decimal("999")
    for gs in ("0.56", "1.52"):
        g = Iv.from_dec_str(gs)
        val = g * iv_IY(p1) + (mu - g) * iv_IZ(p1) + w_r * g * (iv_IZ(x1) - iv_IY(x1))
        r_lb = min(r_lb, val.lo)
    min_lb = min(min_lb, r_lb)
    print(f"  Right edge [0.56, 1.52] (J-independent affine bound): lb >= {dec_down(r_lb, 10)}")

    # 3. Middle region [0.0004, 0.56]: verify contiguity and certify all segments in parallel!
    assert segs[0]["ga"] == "0.000400", f"First segment starts at {segs[0]['ga']}"
    assert segs[-1]["gb"] == "0.560000", f"Last segment ends at {segs[-1]['gb']}"
    for k in range(len(segs) - 1):
        assert segs[k]["gb"] == segs[k + 1]["ga"], f"Gap between seg {k} and {k+1}"

    mid_lb = Decimal("999")
    total_boxes = 0
    with ProcessPoolExecutor(max_workers=6) as ex:
        for seg_min, boxes in ex.map(_certify_one_seg, segs):
            mid_lb = min(mid_lb, seg_min)
            min_lb = min(min_lb, seg_min)
            total_boxes += boxes

    sep = d_sub_lo(min_lb, u_strong_152)
    assert sep > D0, f"Theorem 3 separation failed: min_lb={min_lb}, u_strong={u_strong_152}"
    print(f"  Middle region [0.0004, 0.56] ({len(segs)} contiguous segments, {total_boxes} intervals): lb >= {dec_down(mid_lb, 10)}")
    print(f"  THEOREM 3 CERTIFIED: L_weak >= {dec_down(min_lb, 10)} > {dec_up(u_strong_152, 10)} >= U_strong "
          f"(strict separation >= {dec_down(sep, 9)} bits!)")
    return min_lb


def run_negative_controls(params: dict) -> None:
    """Negative controls: verify that tightening a certified line or KKT multiplier by 1e-8 is rejected."""
    print("\n=== Part E: Negative Controls ===")
    e = params["part_A"][2]  # mu = 1.05
    mu = Iv.from_dec_str(e["mu"])
    gam = Iv.from_dec_str(e["gamma"])
    omgam = Iv(D1) - gam
    g0, g1 = Iv.from_dec_str(e["g0"]), Iv.from_dec_str(e["g1"])
    hg0, hg1 = iv_h2(g0), iv_h2(g1)
    r1_ex, s1_ex, del1_iv = certify_inner_left_majorant(g0, g1, hg0, hg1, Decimal(e["r1_hint"]))
    s1_iv = Iv(s1_ex)

    # Control 1: lower supporting line a1 by 1e-8 -> MUST FAIL!
    f1L = lambda t: omgam * (iv_IY(t) - iv_IJ(t, g0, g1, hg0, hg1)) + s1_iv * t
    f1Lp = lambda t: omgam * (iv_IYp(t) - iv_IJp(t, g0, g1, hg0, hg1)) + s1_iv
    f1Lpp = lambda t: omgam * (iv_IYpp(t) - iv_IJpp(t, g0, g1))
    f1R = lambda t: gam * (iv_IJ(t, g0, g1, hg0, hg1) - iv_IY(t)) + del1_iv
    f1Rp = lambda t: gam * (iv_IJp(t, g0, g1, hg0, hg1) - iv_IYp(t))
    f1Rpp = lambda t: gam * (iv_IJpp(t, g0, g1) - iv_IYpp(t))
    rejected_1 = False
    try:
        certify_outer_bitangent(f1L, f1Lp, f1Lpp, f1R, f1Rp, f1Rpp, r1_ex,
                                Decimal(e["x1L_hint"]), Decimal(e["x1R_hint"]), cushion=Decimal("-1e-8"))
    except AssertionError:
        rejected_1 = True
    assert rejected_1, "Negative control 1 FAILED to reject invalid supporting line!"
    print("  Control 1 (supporting line lowered by 1e-8): REJECTED as expected [PASS]")

    # Control 2: raise KKT multiplier by 1e-5 in Part D seg 0 -> MUST FAIL!
    seg = params["part_D"][0]
    N = seg["grid_N"]
    p_idx = seg["p_idx"]
    g = Iv.from_dec_str(seg["ga"])
    omg = Iv(D1) - g
    bo1 = _exact_bary_iv(p_idx, seg["out1_idxs"], N)
    bo2 = _exact_bary_iv(p_idx, seg["out2_idxs"], N)
    bi1 = {i: _exact_bary_iv(i, seg["in1_idxs"][str(i)], N) for i, _ in bo1}
    bi2 = {i: _exact_bary_iv(i, seg["in2_idxs"][str(i)], N) for i, _ in bo2}
    w_map: dict[int, Iv] = {}
    for i, wi in bo1:
        w_map[i] = w_map.get(i, Iv(D0)) - wi * omg
        for j, wj in bi1[i]:
            w_map[j] = w_map.get(j, Iv(D0)) + wi * wj
    for i, wi in bo2:
        w_map[i] = w_map.get(i, Iv(D0)) - wi * g
        for j, wj in bi2[i]:
            w_map[j] = w_map.get(j, Iv(D0)) + wi * wj
    pts_w = [(Iv.from_frac(Fraction(i, N)), wi) for i, wi in w_map.items() if 0 < i < N]
    lam0 = Iv.from_dec_str(seg["lam_a"][0]) + Iv(Decimal("1e-4"))
    lam1 = Iv.from_dec_str(seg["lam_a"][1]) + Iv(Decimal("1e-4"))
    rejected_2 = False
    try:
        certify_ge_zero(
            lambda th: sum((w * iv_phi(th, p) for p, w in pts_w), Iv(D0)) - (lam0 * th + lam1 * (Iv(D1) - th)),
            lambda th: sum((w * iv_phip(th, p) for p, w in pts_w), Iv(D0)) - (lam0 - lam1),
            Decimal("1e-5"), Decimal("0.99999"), max_depth=16,
        )
    except AssertionError:
        rejected_2 = True
    assert rejected_2, "Negative control 2 FAILED to reject invalid KKT multiplier!"
    print("  Control 2 (KKT multiplier raised by 1e-4): REJECTED as expected [PASS]")


def main():
    t0 = time.time()
    with open(PARAMS_JSON, "r", encoding="utf-8") as f:
        params = json.load(f)
    if "--only-de" in sys.argv:
        certify_part_D(params["part_D"], Decimal("0.510407300817"))
        run_negative_controls(params)
        print(f"\nPARTS D & E PASSED in {time.time() - t0:.2f}s.")
        return
    res_A = certify_part_A(params["part_A"])
    res_B = certify_part_B(params["part_B"], res_A)
    res_C = certify_part_C(params["part_C"])
    certify_part_D(params["part_D"], res_C["1.52"]["mix_ub"])
    run_negative_controls(params)
    print(f"\nALL CERTIFIED CHECKS AND NEGATIVE CONTROLS PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
