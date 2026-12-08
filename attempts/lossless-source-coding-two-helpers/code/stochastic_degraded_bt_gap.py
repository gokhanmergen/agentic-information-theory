#!/usr/bin/env python3
"""Verification for attempts/lossless-source-coding-two-helpers/
2026-12-08-claude-opus-5-5-stochastic-degraded-bt-gap.md

Source P_{eps,delta} on {0,1} x {0,1,2} x {0,1}:
  Y1 ~ (1/4, 1/4, 1/2);  X0 = Y1 if Y1 in {0,1}, X0 ~ Bern(1/2) if Y1 = 2;
  X = X0 xor Bern(delta);  Y2 = 1{Y1 = 2} xor Bern(eps).
Weights (alpha0, alpha1, alpha2) = (14, 10, 3).

Checks
 1. closed-form cost of the k=6 block scheme equals brute-force enumeration
    of the block law (12^6 states) for several (eps, delta);
 2. the explicit point eps = delta = 1/2000 has block cost / 6 < 14, and the
    hand-derived analytic slack bound;
 3. numerical minimisation of the Berger-Tung weighted objective at
    P_{eps,delta} returns >= 14 (sanity check of Claim 1);
 4. exact integer check (64/63)^63 < 4  (the eps=delta=0 margin).
"""
import itertools, math
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize

A0, A1, A2 = 14, 10, 3
K = 6


def h(p):
    return 0.0 if p <= 0 or p >= 1 else -p*math.log2(p) - (1-p)*math.log2(1-p)


def Hv(v):
    v = np.asarray(v, float).ravel(); v = v[v > 0]
    return float(-(v*np.log2(v)).sum())


def single(eps, dlt):
    """P[x, y1, y2]"""
    P = np.zeros((2, 3, 2))
    py1 = [0.25, 0.25, 0.5]
    for y1 in range(3):
        px0 = [1.0, 0.0] if y1 == 0 else ([0.0, 1.0] if y1 == 1 else [0.5, 0.5])
        for x0 in range(2):
            for x in range(2):
                pxx = (1-dlt) if x == x0 else dlt
                f = 1 if y1 == 2 else 0
                for y2 in range(2):
                    pyy = (1-eps) if y2 == f else eps
                    P[x, y1, y2] += py1[y1]*px0[x0]*pxx*pyy
    return P


def closed_form(eps, dlt, k=K):
    a = 2.0**-k
    pab = a*(1-eps)**k; d = a - pab
    HAB = Hv([pab, d, d, 1-pab-2*d]); HB = h(a)
    HX = k*(1-a) + k*a*h(dlt)
    HM2 = HB
    HM1gM2 = (HAB - HB) + k*a
    return A0*HX + A2*HM2 + A1*HM1gM2


def brute(eps, dlt, k=K):
    P = single(eps, dlt).ravel()          # index = x*6 + y1*2 + y2
    xs = np.array([i // 6 for i in range(12)])
    y1s = np.array([(i // 2) % 3 for i in range(12)])
    y2s = np.array([i % 2 for i in range(12)])
    prob = np.ones(1); xi = np.zeros(1, np.int64); m1 = np.zeros(1, np.int64)
    allzero_f = np.ones(1, bool); allzero_y2 = np.ones(1, bool)
    for _ in range(k):
        prob = np.outer(prob, P).ravel()
        xi = (xi[:, None]*2 + xs[None, :]).ravel()
        m1 = (m1[:, None]*3 + y1s[None, :]).ravel()
        allzero_f = (allzero_f[:, None] & (y1s != 2)[None, :]).ravel()
        allzero_y2 = (allzero_y2[:, None] & (y2s == 0)[None, :]).ravel()
    M1 = np.where(allzero_f, m1, -1)       # helper 1 sends Y1^k iff f(Y1^k)=0^k
    M2 = allzero_y2.astype(np.int64)      # helper 2 sends 1{Y2^k = 0^k}
    _, inv1 = np.unique(M1, return_inverse=True)
    n1 = inv1.max()+1
    j12 = inv1*2 + M2
    jx = j12*(2**k) + xi
    H12 = Hv(np.bincount(j12, prob)); H2 = Hv(np.bincount(M2, prob))
    Hx12 = Hv(np.bincount(jx, prob))
    return A0*(Hx12 - H12) + A2*H2 + A1*(H12 - H2)


def bt_objective(theta, P, nu, nv):
    tu = theta[:2*nu].reshape(2, nu); tv = theta[2*nu:].reshape(3, nv)
    KU = np.exp(tu - tu.max(1, keepdims=True)); KU /= KU.sum(1, keepdims=True)
    KV = np.exp(tv - tv.max(1, keepdims=True)); KV /= KV.sum(1, keepdims=True)
    J = np.einsum('xab,au,bv->xabuv', P, KV, KU)  # note: a=y1, b=y2 ; KV on y1, KU on y2
    # J[x,y1,y2,v,u]
    def H(*keep):
        axes = tuple(i for i in range(5) if i not in keep)
        return Hv(J.sum(axis=axes))
    HXgUV = H(0, 3, 4) - H(3, 4)
    I_Y1V_gU = H(1, 4) + H(3, 4) - H(1, 3, 4) - H(4)
    I_Y2U = H(2) + H(4) - H(2, 4)
    return A0*HXgUV + A1*I_Y1V_gU + A2*I_Y2U


def main():
    ok = True
    print("1. closed form vs brute force (block cost, k=6)")
    for eps, dlt in [(0, 0), (1e-3, 0), (5e-4, 5e-4), (0.01, 0.02), (0.2, 0.1)]:
        c, b = closed_form(eps, dlt), brute(eps, dlt)
        print(f"   eps={eps:<7} delta={dlt:<7} closed={c:.12f} brute={b:.12f} per-symbol={c/K:.9f}")
        ok &= abs(c-b) < 1e-9
    print("2. explicit point eps=delta=1/2000")
    c = closed_form(1/2000, 1/2000)/K
    print(f"   per-symbol cost {c:.9f} < 14 : {c < 14}")
    ok &= c < 14
    l2e = 1.443
    margin = 3/8 - (9/32 + 3/64*l2e)
    p = 3/32000; dl = 1/2000
    hp = p*(14 + l2e); hd = dl*(11 + l2e)
    print(f"   analytic: margin {margin:.6f} > 10 h(p) + 21/16 h(delta) <= {10*hp + 21/16*hd:.6f}")
    ok &= margin > 10*hp + 21/16*hd and math.log2(math.e) < l2e and 32000/3 < 2**14 and 2000 < 2**11
    print(f"   true values: 10h(p)={10*h(p):.6f}, 21/16 h(d)={21/16*h(dl):.6f}, 3h(1/64)={3*h(1/64):.6f}")
    print("   eps-threshold at delta=0 (bisection):", end=" ")
    lo, hi = 0.0, 0.5
    for _ in range(80):
        m = (lo+hi)/2
        lo, hi = (m, hi) if closed_form(m, 0) < 14*K else (lo, m)
    print(f"{lo:.6g}")
    print("3. numerical Berger-Tung minimum at P_{eps,delta} (should be >= 14)")
    rng = np.random.default_rng(1)
    for eps, dlt in [(0, 0), (5e-4, 5e-4), (0.05, 0.05)]:
        P = single(eps, dlt); best = 1e9
        for nu, nv in [(2, 3), (3, 4)]:
            for _ in range(40):
                th = rng.normal(scale=3, size=2*nu+3*nv)
                th = np.clip(th, -30, 30)
                r = minimize(bt_objective, th, args=(P, nu, nv), method='L-BFGS-B',
                             bounds=[(-30, 30)]*len(th))
                val = bt_objective(r.x, P, nu, nv)   # re-evaluate at the returned point
                assert np.isfinite(val)
                best = min(best, val)
        print(f"   eps={eps}, delta={dlt}: min BT objective found = {best:.8f}")
        ok &= best > 14 - 1e-6
    print("4. exact: (64/63)^63 < 4 :", Fraction(64, 63)**63 < 4)
    ok &= Fraction(64, 63)**63 < 4
    print("ALL OK" if ok else "FAILURE")
    raise SystemExit(0 if ok else 1)


if __name__ == "__main__":
    main()
