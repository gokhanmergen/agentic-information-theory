#!/usr/bin/env python3
"""Rigorous certificate: upper bounds on the private-message sum capacity of HLL's lifted channel T~.

Reads certificate_params.json (produced by the untrusted design.py) and proves, with exact
rationals and Arb balls (certlib.py), every inequality the bounds rely on:

UV bound (Nair-El Gamal outer bound, sum-rate form; Claim 2 of the attempt):
  (U1)  I1 - I2 < l_a        on the closed simplex          => C[I1-I2] <= l_a
  (U2)  I2 - I1 < l_b        on the closed simplex          => C[I2-I1] <= l_b
  (U3)  Phi_UV(p) = lam[theta (I2 + l_a) + (1-theta)(I1 + l_b)](p) + shaping(p) is concave, and by
        the supergradient inequality (Lemma B of the lifting-verification attempt)
        max Phi_UV <= Phi_UV(p_e) + range(grad Phi_UV(p_e)).
J bound (auxiliary-receiver bound, Lemma A of the BSSC attempt at w = 1/2; Claim 3):
  (J1)  IJ - I1 < m_k  for every inner plane m_k (list inner1)   => C[-D]  <= min_k m_k
  (J2)  IJ - I2 < n_k  for every inner plane n_k (list inner2)   => C[-D'] <= min_k n_k
  (J3)  (I1 - IJ)/2 + min_k m_k < l_1 on the simplex             => C[D/2 + C[-D]]   <= l_1
  (J4)  (I2 - IJ)/2 + min_k n_k < l_2 on the simplex             => C[D'/2 + C[-D']] <= l_2
  (J5)  Phi_J(p) = lam[(I1+I2)/2 + l_1 + l_2](p) + shaping(p) concave; Lemma B at p_e.
Here shaping(p) = d0 [h2(p0) + p0 L] + d1 [h2(p1) + p1 L], L = M ln 2.

Usage:  python -I certify.py [--procs 5]
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time
from fractions import Fraction as Fr
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import numpy as np  # noqa: E402  (only for the untrusted candidate ordering)
from flint import arb, fmpq  # noqa: E402

import certlib as CL  # noqa: E402
import hll_data as HD  # noqa: E402

PAR = json.load(open(os.path.join(HERE, "certificate_params.json"), encoding="utf-8"))
CH_Y = CL.Channel(HD.TY, "Y")
CH_Z = CL.Channel(HD.TZ, "Z")
CH_J = CL.Channel([[Fr(v) for v in r] for r in PAR["J"]], "J")
LAM, D0, D1 = CL.q(HD.LAM), CL.q(HD.D0), CL.q(HD.D1)
LARB = arb(HD.MEXP) * arb(2).log()


def aff(lst):
    return CL.Affine(*[Fr(v) for v in lst])


def neg_aff(A):
    return CL.Affine(-A.a[0], -A.a[1], -A.a[2])


def diff_aff(A, B):
    return CL.Affine(A.a[0] - B.a[0], A.a[1] - B.a[1], A.a[2] - B.a[2])


# ------------------------------------------------------------------ jobs (picklable by name)
def job(spec):
    kind, idx = spec
    t = time.time()
    U = PAR["UV"]
    JB = PAR["Jbound"]
    if kind == "U1":
        st = CL.certify_nonpos([(1, CH_Y), (-1, CH_Z)], [neg_aff(aff(U["l_a"]))])
    elif kind == "U2":
        st = CL.certify_nonpos([(1, CH_Z), (-1, CH_Y)], [neg_aff(aff(U["l_b"]))])
    elif kind == "B1":
        st = CL.certify_nonpos([(1, CH_Y), (-1, CH_Z)], [neg_aff(aff(PAR["base"]["l"]))])
    elif kind in ("J1", "J2"):
        lst = JB["inner1" if kind == "J1" else "inner2"]
        other = CH_Y if kind == "J1" else CH_Z
        st = CL.certify_nonpos([(1, CH_J), (-1, other)], [neg_aff(aff(lst[idx]))])
    elif kind in ("J3", "J4"):
        inner = [aff(x) for x in JB["inner1" if kind == "J3" else "inner2"]]
        outer = aff(JB["outer1" if kind == "J3" else "outer2"])
        other = CH_Y if kind == "J3" else CH_Z
        affs = [diff_aff(m, outer) for m in inner]
        coef = np.array([[float(x) for x in m.a] for m in inner])

        def order_fn(c, coef=coef):
            p = np.array([c[0], c[1], 1 - c[0] - c[1]])
            return list(np.argsort(coef @ p)[:3])
        st = CL.certify_nonpos([(fmpq(1, 2), other), (fmpq(-1, 2), CH_J)], affs, order_fn=order_fn)
    else:
        raise ValueError(kind)
    st["job"] = "%s:%d" % (kind, idx)
    st["seconds"] = round(time.time() - t, 1)
    st["certified"] = True
    return st


# ------------------------------------------------------------------ Lemma B evaluation
def shaping_val_grad(P):
    p0, p1 = P
    val = arb(D0) * (CL.h2(p0) + arb(p0) * LARB) + arb(D1) * (CL.h2(p1) + arb(p1) * LARB)
    g = [arb(D0) * ((1 - arb(p0)).log() - arb(p0).log() + LARB),
         arb(D1) * ((1 - arb(p1)).log() - arb(p1).log() + LARB),
         arb(0)]
    return val, g


def lemma_b(weighted_I, affines, P, lam=None, shaping=True):
    """Phi = LAM [sum_c a_c I_c + sum affines] + shaping; returns (Phi(P), range grad, bound)."""
    val = arb(0)
    grad = [arb(0)] * 3
    for a, T in weighted_I:
        val += arb(a) * T.I_at(P)
        gi = T.grad_I_at(P)
        grad = [grad[x] + arb(a) * gi[x] for x in range(3)]
    for A in affines:
        val += arb(A.at(P))
        grad = [grad[x] + arb(A.a[x]) for x in range(3)]
    lam = LAM if lam is None else lam
    val = arb(lam) * val
    grad = [arb(lam) * g for g in grad]
    if shaping:
        sv, sg = shaping_val_grad(P)
        val += sv
        grad = [grad[x] + sg[x] for x in range(3)]
    # supergradient inequality at P for the concave, differentiable Phi:
    #   Phi(p) <= Phi(P) + <s, p - P> <= Phi(P) + max_x s_x - <s, P>    (p in the simplex)
    # (this is Lemma B of the lifting-verification attempt, slightly sharpened; it is also
    #  valid when P lies on a face, as long as Phi is differentiable there).
    full = (P[0], P[1], CL.ONE - P[0] - P[1])
    sp = sum((grad[x] * arb(full[x]) for x in range(3)), arb(0))
    hi = max((g.upper() for g in grad), key=lambda z: float(z))
    rng = arb(hi) - sp
    bound = val + rng
    return val, rng, bound


def _exact(a_endpoint):
    m, e = a_endpoint.man_exp()
    m, e = int(m), int(e)
    return Fr(m) * (Fr(2) ** e)


def dec_down(a, digits=12):
    """decimal string <= every point of the ball a (outward rounding)."""
    x = _exact(a.lower())
    n = (x * 10**digits).__floor__()
    return "%s" % (Fr(n, 10**digits).__format__(".%df" % digits))


def dec_up(a, digits=12):
    """decimal string >= every point of the ball a (outward rounding)."""
    x = _exact(a.upper())
    n = (x * 10**digits).__ceil__()
    return "%s" % (Fr(n, 10**digits).__format__(".%df" % digits))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=5)
    args = ap.parse_args()
    print("python-flint Arb, precision %d bits; natural logs (nats)" % CL.ctx.prec)
    for name, ok in HD.crosscheck():
        print(("PASS " if ok else "FAIL ") + name)
        assert ok
    JB = PAR["Jbound"]
    U = PAR["UV"]
    th = Fr(U["theta"])
    assert 0 <= th <= 1
    specs = [("B1", 0), ("U1", 0), ("U2", 0)]
    specs += [("J1", i) for i in range(len(JB["inner1"]))]
    specs += [("J2", i) for i in range(len(JB["inner2"]))]
    specs += [("J3", 0), ("J4", 0)]
    t0 = time.time()
    with Pool(args.procs) as pool:
        results = pool.map(job, specs, chunksize=1)
    tot_nodes = sum(r["nodes"] for r in results)
    for r in results:
        if r["job"][:2] in ("B1", "U1", "U2", "J3", "J4"):
            print("PASS", json.dumps(r))
    nj = [r for r in results if r["job"][:2] in ("J1", "J2")]
    print("PASS  %d inner-plane majorisation jobs (J1: %d, J2: %d); max nodes %d, max depth %d, worst leaf upper %.3e"
          % (len(nj), len(JB["inner1"]), len(JB["inner2"]), max(r["nodes"] for r in nj),
             max(r["max_depth"] for r in nj), max(r["worst_leaf_upper"] for r in nj)))
    print("   total B&B nodes %d, wall %.1fs" % (tot_nodes, time.time() - t0))

    # base channel T: C_sum(T) = max_p I(X;Y) up to the printed tolerance
    Bp = PAR["base"]
    Pb = tuple(CL.q(Fr(x)) for x in Bp["p_eval"])
    assert Pb[0] == 0 and 0 < Pb[1] < 1
    v, r, b = lemma_b([(1, CH_Z)], [aff(Bp["l"])], Pb, lam=CL.ONE, shaping=False)
    c1_lo = CH_Y.I_at(Pb)
    print("\nbase T: achievable sum rate I(X;Y) at p_e = (0, %s, 1-.) : %s" % (Pb[1], c1_lo.str(20, radius=True)))
    print("        C_sum(T) <= max_p [I2 + l](p) <= %s   (supergradient term %s)" % (b.str(20, radius=True), r.str(5, radius=True)))
    print("        => C1 <= C_sum(T) <= C1 + %s, with C1 = max_p I(X;Y) in [%s, %s] nats"
          % (dec_up(arb(b.upper()) - arb(c1_lo.lower()), 15), dec_down(c1_lo, 15), dec_up(b, 15)))

    # UV final
    Pu = tuple(CL.q(Fr(x)) for x in U["p_eval"])
    assert Pu[0] > 0 and Pu[1] > 0 and Pu[0] + Pu[1] < 1
    la, lb = aff(U["l_a"]), aff(U["l_b"])
    thq = CL.q(th)
    la_w = CL.Affine(thq * la.a[0], thq * la.a[1], thq * la.a[2])
    lb_w = CL.Affine((1 - thq) * lb.a[0], (1 - thq) * lb.a[1], (1 - thq) * lb.a[2])
    v, r, b = lemma_b([(thq, CH_Z), (1 - thq, CH_Y)], [la_w, lb_w], Pu)
    print("\nUV:  Phi_UV(p_e) = %s,  supergradient term = %s" % (v.str(20, radius=True), r.str(5, radius=True)))
    print("     C_sum(T~) <= max Phi_UV <= %s   [outward-rounded: <= %s]" % (b.str(20, radius=True), dec_up(b)))
    uv_ub = b.upper()

    # J final
    Pj = tuple(CL.q(Fr(x)) for x in JB["p_eval"])
    assert Pj[0] > 0 and Pj[1] > 0 and Pj[0] + Pj[1] < 1
    v, r, b = lemma_b([(fmpq(1, 2), CH_Y), (fmpq(1, 2), CH_Z)], [aff(JB["outer1"]), aff(JB["outer2"])], Pj)
    print("J :  Phi_J(p_e)  = %s,  supergradient term = %s" % (v.str(20, radius=True), r.str(5, radius=True)))
    print("     C_sum(T~) <= max Phi_J  <= %s   [outward-rounded: <= %s]" % (b.str(20, radius=True), dec_up(b)))
    j_ub = b.upper()

    # consistency: recompute HLL (52) from the quoted exact two-letter functional M* and C = I(U;V|W)
    # of the Appendix-A law (lifting-verification attempt, Details 5), with q_X1 = q_X2 = p*:
    #   M_{T~x2} >= lam^2 M* + 2 L (d0 p0* + d1 p1*) - (1 - lam^2) C
    Mstar = arb(HD.MSTAR_LO)
    Cuv = arb(HD.C_UV_HI)
    ps = [CL.q(x) for x in HD.PSTAR]
    r52 = arb(LAM) ** 2 * Mstar + 2 * LARB * (arb(D0) * arb(ps[0]) + arb(D1) * arb(ps[1])) - (1 - arb(LAM) ** 2) * Cuv
    print("\nrecomputed (52) from quoted M* >= %s, C <= %s:  M_{T~x2} >= %s" % (HD.MSTAR_LO, HD.C_UV_HI, r52.str(22, radius=True)))
    assert r52.lower() > arb(HD.TWO_LETTER_LB_STR) - arb("1e-21")

    lb2 = arb(HD.TWO_LETTER_LB_STR) - arb(HD.TWO_LETTER_LB_RAD)
    lb_sum = (lb2 / 2).lower()
    ub1 = (arb(HD.ONE_LETTER_UB_STR) + arb(HD.ONE_LETTER_UB_RAD)).upper()
    print("\nquoted (lifting-verification attempt): M_T~ <= %s ; M_{T~x2}/2 >= %s"
          % (arb(ub1).str(22), arb(lb_sum).str(22)))
    print("certified window for C_sum(T~):  [%s, %s] nats   width <= %s"
          % (dec_down(arb(lb_sum)), dec_up(arb(j_ub)), dec_up(arb(j_ub) - arb(lb_sum), 9)))
    print("one-letter Marton gap  C_sum(T~) - M_T~ >= %s nats" % dec_down(arb(lb_sum) - arb(ub1), 15))
    print("UV-only window width <= %s ; J-bound improvement over UV >= %s"
          % (dec_up(arb(uv_ub) - arb(lb_sum), 9), dec_down(arb(uv_ub) - arb(j_ub), 9)))
    assert arb(j_ub) < arb(uv_ub)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
