#!/usr/bin/env python3
"""
100-bit outward-rounded mpmath.iv certificate for Theorem 2:
Strict separation between the Coupled Product-Mixture Gel'fand-Pinsker outer bound
C_out^CPM(W_{3/10}) and min(C_coop(W_{3/10}), C_dec-CSI(W_{3/10})) on the
2x2x2 -> 2 cost-free state-dependent MAC W_{3/10}:
  Y = X_1           if X_1 == X_2,
  Y ~ BSC_{3/10}(S) if X_1 != X_2,
with S ~ Bern(1/2).

By exact involution symmetry + Lagrangian duality + exact 9-corner convexity
reduction (proved analytically in the attempt writeup), for ANY rational
parameters (lam, nu_a, nu_b) with lam in (0, 1),
  C_out^CPM(W_{3/10}) <= T_1(lam, nu_a, nu_b) + T_2(lam, nu_a, nu_b),
where:
  T_1 = max_{i in {0,1,2}, j in {0,1,2}} sup_{pS in [0,1]}
          [ lam * (h(pS) - h((1 - pS)*y0_i + pS*y1_j)) - (1 - pS)*c0_i - pS*c1_j ],
  T_2 = sup_{(p1, p2) in [0,1]^2}
          [ (1 - lam) * (h(r1 + eps*rd) - rd*h(eps)) + nu_a*r0 + nu_b*r1 ],
with r0 = (1-p1)(1-p2), r1 = p1*p2, rd = 1 - r0 - r1 = p1 + p2 - 2*p1*p2.
"""

import time
import heapq
import mpmath as mp
from mpmath import iv

mp.mp.dps = 35
iv.dps = 35  # > 115 bits of precision
LOG2 = iv.log(2)

def lo_of(x):
    return mp.mpf(x.a)

def hi_of(x):
    return mp.mpf(x.b)

def iv_h(x):
    """Outward-rounded binary entropy h(x) on an interval x subset [0, 1]."""
    a = max(mp.mpf(0), lo_of(x))
    b = min(mp.mpf(1), hi_of(x))
    if a > b:
        return iv.mpf([0, 0])

    def h_pt(t):
        if t <= 0 or t >= 1:
            return iv.mpf(0)
        ti = iv.mpf(t)
        return -(ti * iv.log(ti) + (1 - ti) * iv.log(1 - ti)) / LOG2

    ha = h_pt(a)
    hb = h_pt(b)
    lo = min(lo_of(ha), lo_of(hb))
    hi = max(hi_of(ha), hi_of(hb))
    if a <= mp.mpf('0.5') <= b:
        hi = max(hi, mp.mpf(1))
    return iv.mpf([lo, hi])


def certify_T1_1d(lam, nu_a, nu_b, eps, tol=mp.mpf('1e-5')):
    """Priority-queue 1D branch-and-bound over pS in [0, 1] across all 9 vertex pairs."""
    C0 = [
        (iv.mpf(0), nu_a),
        (eps, iv.mpf(0)),
        (iv.mpf(1), nu_b),
    ]
    C1 = [
        (iv.mpf(0), nu_b),
        (iv.mpf(1) - eps, iv.mpf(0)),
        (iv.mpf(1), nu_a),
    ]

    overall_ub = mp.mpf('-inf')
    overall_lb = mp.mpf('-inf')
    total_boxes = 0

    for (y0, c0) in C0:
        for (y1, c1) in C1:
            def eval_box(a, b):
                pS = iv.mpf([a, b])
                pY = y0 + pS * (y1 - y0)
                cost = c0 + pS * (c1 - c0)
                return lam * (iv_h(pS) - iv_h(pY)) - cost

            # Use max-heap (negated ub)
            pq = []
            N0 = 32
            best_lb = mp.mpf('-inf')
            for k in range(N0):
                a = mp.mpf(k) / N0
                b = mp.mpf(k + 1) / N0
                v = eval_box(a, b)
                mid = (a + b) / 2
                vm = eval_box(mid, mid)
                if lo_of(vm) > best_lb:
                    best_lb = lo_of(vm)
                heapq.heappush(pq, (-hi_of(v), total_boxes, a, b))
                total_boxes += 1

            while True:
                neg_ub, _, a, b = pq[0]
                ub = -neg_ub
                if ub <= max(best_lb, overall_lb) + tol:
                    break
                heapq.heappop(pq)
                m = (a + b) / 2
                for (la, lb) in [(a, m), (m, b)]:
                    v = eval_box(la, lb)
                    mid = (la + lb) / 2
                    vm = eval_box(mid, mid)
                    if lo_of(vm) > best_lb:
                        best_lb = lo_of(vm)
                    heapq.heappush(pq, (-hi_of(v), total_boxes, la, lb))
                    total_boxes += 1

            pair_ub = -pq[0][0]
            if pair_ub > overall_ub:
                overall_ub = pair_ub
            if best_lb > overall_lb:
                overall_lb = best_lb

    return overall_ub, overall_lb, total_boxes


def certify_T2_2d(lam, nu_a, nu_b, eps, tol=mp.mpf('5e-5')):
    """Priority-queue 2D branch-and-bound over (p1, p2) in [0, 1]^2 (with symmetry p1 <= p2)."""
    h_eps = iv_h(eps)
    one_m_lam = iv.mpf(1) - lam
    c_rd = -one_m_lam * h_eps

    def eval_box(a1, b1, a2, b2):
        # py(p1, p2) = p1*p2 + eps*(p1 + p2 - 2*p1*p2) is strictly increasing in both p1 and p2
        # since d(py)/dp1 = eps + (1 - 2*eps)*p2 > 0 for eps = 3/10 < 1/2.
        ia1, ib1, ia2, ib2 = iv.mpf(a1), iv.mpf(b1), iv.mpf(a2), iv.mpf(b2)
        py_lo = ia1 * ia2 + eps * (ia1 + ia2 - 2 * ia1 * ia2)
        py_hi = ib1 * ib2 + eps * (ib1 + ib2 - 2 * ib1 * ib2)
        py = iv.mpf([lo_of(py_lo), hi_of(py_hi)])

        # L(p1, p2) = -(1 - lam)*h(eps)*rd + nu_a*r0 + nu_b*r1 is bilinear in (p1, p2),
        # so its minimum and maximum on [a1, b1] x [a2, b2] are attained at the 4 corners!
        L_lo = mp.mpf('inf')
        L_hi = mp.mpf('-inf')
        for x1 in (ia1, ib1):
            for x2 in (ia2, ib2):
                rr0 = (iv.mpf(1) - x1) * (iv.mpf(1) - x2)
                rr1 = x1 * x2
                rrd = x1 + x2 - 2 * rr1
                val = c_rd * rrd + nu_a * rr0 + nu_b * rr1
                if lo_of(val) < L_lo:
                    L_lo = lo_of(val)
                if hi_of(val) > L_hi:
                    L_hi = hi_of(val)
        L_box = iv.mpf([L_lo, L_hi])
        return one_m_lam * iv_h(py) + L_box

    def eval_pt(x1, x2):
        ix1, ix2 = iv.mpf(x1), iv.mpf(x2)
        rr0 = (iv.mpf(1) - ix1) * (iv.mpf(1) - ix2)
        rr1 = ix1 * ix2
        rrd = ix1 + ix2 - 2 * rr1
        py = rr1 + eps * rrd
        return one_m_lam * (iv_h(py) - rrd * h_eps) + nu_a * rr0 + nu_b * rr1

    pq = []
    N0 = 16
    best_lb = mp.mpf('-inf')
    total_boxes = 0
    for i in range(N0):
        a1 = mp.mpf(i) / N0
        b1 = mp.mpf(i + 1) / N0
        for j in range(i, N0):
            a2 = mp.mpf(j) / N0
            b2 = mp.mpf(j + 1) / N0
            v = eval_box(a1, b1, a2, b2)
            vm = eval_pt((a1 + b1) / 2, (a2 + b2) / 2)
            if lo_of(vm) > best_lb:
                best_lb = lo_of(vm)
            heapq.heappush(pq, (-hi_of(v), total_boxes, a1, b1, a2, b2))
            total_boxes += 1

    while True:
        neg_ub, _, a1, b1, a2, b2 = pq[0]
        ub = -neg_ub
        if ub <= best_lb + tol:
            break
        heapq.heappop(pq)
        m1 = (a1 + b1) / 2
        m2 = (a2 + b2) / 2
        for (la1, lb1) in [(a1, m1), (m1, b1)]:
            for (la2, lb2) in [(a2, m2), (m2, b2)]:
                if lb2 < la1:
                    continue
                v = eval_box(la1, lb1, la2, lb2)
                vm = eval_pt((la1 + lb1) / 2, (la2 + lb2) / 2)
                if lo_of(vm) > best_lb:
                    best_lb = lo_of(vm)
                heapq.heappush(pq, (-hi_of(v), total_boxes, la1, lb1, la2, lb2))
                total_boxes += 1

    return -pq[0][0], best_lb, total_boxes


def main():
    t0 = time.time()
    eps = iv.mpf(3) / iv.mpf(10)
    lam = iv.mpf(421) / iv.mpf(1000)
    nu_a = iv.mpf(532) / iv.mpf(1000)
    nu_b = iv.mpf(320) / iv.mpf(1000)

    # Certified lower bound on C_dec-CSI(W_{3/10}) at explicit rational witness p1 = p2 = p*
    h_eps = iv_h(eps)
    best_dec_lb = mp.mpf(0)
    best_dec_p = None
    for num in range(650, 750):
        p = iv.mpf(num) / iv.mpf(1000)
        rd = 2 * p * (1 - p)
        py = p * p + eps * rd
        val = iv_h(py) - rd * h_eps
        if lo_of(val) > best_dec_lb:
            best_dec_lb = lo_of(val)
            best_dec_p = num

    print("=== 100-bit mpmath.iv Certificate for Theorem 2 (W_{3/10}) ===")
    print("Channel: W_{3/10} (Agree -> X_1, Disagree -> BSC_{3/10}(S), S ~ Bern(1/2))")
    print("Exact rational dual parameters: lam = 421/1000, nu_a = 532/1000, nu_b = 320/1000")
    print("C_coop(W_{3/10}) = 1 (exact, via X_1 = X_2 = U ~ Bern(1/2))")
    print(f"C_dec-CSI(W_{{3/10}}) >= {mp.nstr(best_dec_lb, 12)}  (witnessed at p1 = p2 = {best_dec_p}/1000)")

    t1_ub, t1_lb, b1 = certify_T1_1d(lam, nu_a, nu_b, eps, tol=mp.mpf('1e-5'))
    t2_ub, t2_lb, b2 = certify_T2_2d(lam, nu_a, nu_b, eps, tol=mp.mpf('5e-5'))
    cpm_ub = t1_ub + t2_ub
    gap_lb = best_dec_lb - cpm_ub

    print(f"T_1 <= {mp.nstr(t1_ub, 12)}  (lb = {mp.nstr(t1_lb, 12)}, {b1} 1D boxes across 9 vertex pairs)")
    print(f"T_2 <= {mp.nstr(t2_ub, 12)}  (lb = {mp.nstr(t2_lb, 12)}, {b2} 2D boxes on [0,1]^2)")
    print(f"C_out^CPM(W_{{3/10}}) <= T_1 + T_2 <= {mp.nstr(cpm_ub, 12)}")
    print(f"CERTIFIED STRICT GAP: min(C_coop, C_dec-CSI) - C_out^CPM >= {mp.nstr(gap_lb, 12)} bits")
    print(f"Elapsed: {time.time() - t0:.2f}s")
    assert gap_lb > mp.mpf('0.038'), "Expected strict gap > 0.038 bits!"
    print("ALL ASSERTIONS PASSED!")

if __name__ == "__main__":
    main()
