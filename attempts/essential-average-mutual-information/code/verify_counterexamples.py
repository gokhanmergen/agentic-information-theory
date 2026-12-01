#!/usr/bin/env python3
"""
High-precision interval-arithmetic (mpmath.iv) certification of counterexamples to
Abu-Mostafa's conjecture a(N, M) = (M - 1) / (N - 1) for M >= 3.

Certifies:
1. Exact rational 4x3 counterexample P0 (matching Lean 4 `InfoTheory.Solutions.EssentialAverageMutualInformation`)
   checked exhaustively over ALL 3^4 = 81 maps Fin 4 -> Fin 3.
2. Asymptotic Family B for (M+1, M) across M = 3, 4, 5, 6, 8, 10, 20, showing a(M+1, M) < (M-1)/M
   and M * (1 - a(M+1, M)) -> 2 * ln(2) > 1.
3. Concrete finite-MI counterexamples for (5, 4) and (6, 5) checked over all surjective partitions.
"""

import itertools
import mpmath as mp

mp.mp.dps = 80
mp.iv.dps = 80


def mi_iv(M):
    """Exact interval enclosure of I(S; C) in nats using the cancellation-free KL formula."""
    N = len(M)
    K = len(M[0])
    R = [sum(row) for row in M]
    C = [sum(M[s][c] for s in range(N)) for c in range(K)]
    S = sum(R)
    acc = mp.iv.mpf(0)
    for s in range(N):
        for c in range(K):
            p = M[s][c]
            q = R[s] * C[c] / S
            if p == 0:
                acc += q
            else:
                acc += p * mp.iv.log(p / q) - p + q
    return acc / S


def all_partitions_at_most(N, M):
    res = []

    def rec(i, used, cur):
        if i == N:
            res.append(tuple(cur))
            return
        for b in range(used):
            cur.append(b)
            rec(i + 1, used, cur)
            cur.pop()
        if used < M:
            cur.append(used)
            rec(i + 1, used + 1, cur)
            cur.pop()

    rec(0, 0, [])
    return res


def certify_P0_4x3():
    print("=== 1. Certifying Lean 4 witness P0 on (N=4, M=3) in 80-digit mpmath.iv ===")
    B = mp.iv.mpf(2) ** 60
    M0 = [
        [mp.iv.mpf(0), mp.iv.mpf(1), mp.iv.mpf(1)],
        [7 * B, mp.iv.mpf(0), mp.iv.mpf(60)],
        [7 * B, mp.iv.mpf(60), mp.iv.mpf(0)],
        [B, mp.iv.mpf(30), mp.iv.mpf(30)],
    ]
    I_full = mi_iv(M0)
    assert I_full.a > 0, "I(P0) must be strictly positive"

    worst_upper = mp.mpf(-1)
    worst_f = None
    for f in itertools.product(range(3), repeat=4):
        Q = [[mp.iv.mpf(0)] * 3 for _ in range(3)]
        for s in range(4):
            for c in range(3):
                Q[f[s]][c] += M0[s][c]
        # Drop zero rows to avoid 0/0 in q
        Q_nz = [row for row in Q if sum(row).b > 0]
        r = mi_iv(Q_nz) / I_full
        if r.b > worst_upper:
            worst_upper = r.b
            worst_f = f

    target = mp.mpf(2) / 3
    print(f"  I(P0) [nats]    in [{mp.nstr(I_full.a, 15)}, {mp.nstr(I_full.b, 15)}]")
    print(f"  max_f ratio     <= {mp.nstr(worst_upper, 18)}  (attained at f={worst_f})")
    print(f"  conjectured 2/3  = {mp.nstr(target, 18)}")
    print(f"  STRICTLY < 2/3  :  {worst_upper < target}  (gap = {mp.nstr(target - worst_upper, 10)})")
    assert worst_upper < target


def certify_family_B():
    print("\n=== 2. Certifying Analytic Family B for (N=M+1, M) ===")
    # Explicit parameters (t, p) proving a(M+1, M) < (M-1)/M for M = 3, 4, 5, 6, 8, 10, 20
    cases = [
        (3, mp.mpf("0.06456742"), mp.mpf("0.34749694")),
        (4, mp.mpf("0.0475"), mp.mpf("0.1966")),
        (5, mp.mpf("0.0381"), mp.mpf("0.1337")),
        (6, mp.mpf("0.0315"), mp.mpf("0.0980")),
        (8, mp.mpf("0.0235"), mp.mpf("0.0640")),
        (10, mp.mpf("0.0196"), mp.mpf("0.0476")),
        (20, mp.mpf("0.00846"), mp.mpf("0.01685")),
    ]
    for M, t_val, p_val in cases:
        k = M - 1
        t = mp.iv.mpf(t_val)
        p = mp.iv.mpf(p_val)
        w = (1 - t) / k
        a = (1 - p) / (k - 1)
        J = k * ((1 - p) * mp.iv.log(a / w) + p * mp.iv.log(p / t))
        J12 = J - 2 * a * mp.iv.log(2)
        D_1M_hit = (k - 1) * a * mp.iv.log(a / w) + p * mp.iv.log(p / (w + t))
        D_1M_oth = (k - 2) * a * mp.iv.log(a / w) + (a + p) * mp.iv.log((a + p) / (w + t))
        J1M = D_1M_hit + (k - 1) * D_1M_oth
        rho_hi = max((J12 / J).b, (J1M / J).b)
        R_hi = 1 / (2 - rho_hi)
        target = mp.mpf(M - 1) / M
        assert R_hi < target
        print(
            f"  (N={M+1:2d}, M={M:2d}): a(M+1,M) <= {mp.nstr(R_hi, 12)} < {mp.nstr(target, 10)}"
            f"  [M*(1-R) >= {mp.nstr(M * (1 - R_hi), 7)}]"
        )


def certify_concrete_higher_M():
    print("\n=== 3. Certifying Concrete Rational Counterexamples for (5,4) and (6,5) ===")
    # Rounded integer matrices from C++ global search:
    M54 = [
        [0, 13117, 62117, 658109],
        [349, 16, 9233, 150448],
        [456, 1115, 6, 21510],
        [0, 931, 506, 32],
        [819, 682, 12479, 68076],
    ]
    M65 = [
        [3, 40341, 35, 211, 2667],
        [15744, 140, 616, 9327, 3958],
        [151597, 336888, 5, 101556, 94561],
        [24074, 27474, 3585, 0, 14527],
        [21886, 46478, 4724, 15016, 42],
        [4732, 32887, 4043, 22468, 20413],
    ]
    for name, raw in [("(5,4)", M54), ("(6,5)", M65)]:
        N = len(raw)
        M = len(raw[0])
        Mat = [[mp.iv.mpf(x) for x in row] for row in raw]
        I_full = mi_iv(Mat)
        # By data processing, every map Fin N -> Fin M (N = M+1) merges at least one pair
        # Check all C(N, 2) pair merges (plus verify every partition into <= M blocks!)
        parts = all_partitions_at_most(N, M)
        worst_hi = mp.mpf(-1)
        for pt in parts:
            K = max(pt) + 1
            Q = [[mp.iv.mpf(0)] * M for _ in range(K)]
            for s in range(N):
                for c in range(M):
                    Q[pt[s]][c] += Mat[s][c]
            r = mi_iv(Q) / I_full
            if r.b > worst_hi:
                worst_hi = r.b
        target = mp.mpf(M - 1) / (N - 1)
        print(
            f"  {name}: I = {mp.nstr(I_full.a, 10)} nats, max ratio <= {mp.nstr(worst_hi, 12)} "
            f"< {mp.nstr(target, 10)}  BEATS={worst_hi < target}"
        )
        assert worst_hi < target


if __name__ == "__main__":
    certify_P0_4x3()
    certify_family_B()
    certify_concrete_higher_M()
    print("\nALL INTERVAL CERTIFICATIONS PASSED.")
