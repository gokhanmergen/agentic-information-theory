#!/usr/bin/env python3
"""
Exact integer/rational + 50-digit outward-rounded Decimal certification and
brute-force UD tests for the Iterated Top-Level Promotion Tower:
  attempts/zero-error-mac-adder/2026-12-05-gemini-4-neon-top-level-promotion-tower.md

Standard library only (zero external dependencies).
"""

from collections import defaultdict
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
import itertools
import math
import time

# ============================================================================
# 6-bit seed (Balogh et al. 2025 / Yu 2026)
# ============================================================================
A0 = [3, 4, 7, 10, 14, 17, 21, 27, 32, 36, 42, 49, 56, 59, 60]
B0 = [8, 9, 16, 18, 24, 29, 30, 31, 32, 33, 34, 39, 45, 47, 54, 55]


def S4(x):
    return (x >> 2).bit_count()


def tern6(x):
    r, p = 0, 1
    for i in range(6):
        if (x >> i) & 1:
            r += p
        p *= 3
    return r


# ============================================================================
# Exact rational log2 enclosure (self-contained)
# ============================================================================
def ln_rat_enclosure(x, terms=45):
    """Exact rational (lo, hi) enclosing ln(x) for rational x in [1, 2]."""
    assert Fraction(1) <= x <= Fraction(2)
    z = (x - 1) / (x + 1)
    z2 = z * z
    s = Fraction(0)
    zp = z
    for k in range(terms):
        s += zp / (2 * k + 1)
        zp *= z2
    lo = 2 * s
    # Tail: 2 * sum_{k>=terms} z^{2k+1}/(2k+1) <= 2 * z^{2*terms+1} / ((2*terms+1)*(1 - z^2))
    hi = lo + (2 * zp) / ((2 * terms + 1) * (1 - z2))
    return lo, hi


def log2_int_enclosure(N, terms=45, prec_bits=120):
    """Exact rational (lo, hi) enclosing log2(N) for positive integer N.
    Brackets x = N / 2^e between tight prec_bits-bit dyadic rationals so
    exact rational evaluation stays O(1) even for 100,000-digit integers.
    """
    assert N >= 1
    e = N.bit_length() - 1
    if e <= prec_bits:
        x_lo = x_hi = Fraction(N, 1 << e)
    else:
        shift = e - prec_bits
        q = N >> shift
        rem = N & ((1 << shift) - 1)
        x_lo = Fraction(q, 1 << prec_bits)
        x_hi = Fraction(q + (1 if rem else 0), 1 << prec_bits)
        assert x_lo * (1 << e) <= N <= x_hi * (1 << e)
    lnx_lo, _ = ln_rat_enclosure(x_lo, terms=terms)
    _, lnx_hi = ln_rat_enclosure(x_hi, terms=terms)
    ln2_lo, ln2_hi = ln_rat_enclosure(Fraction(2), terms=terms)
    lo = Fraction(e) + lnx_lo / ln2_hi
    hi = Fraction(e) + lnx_hi / ln2_lo
    return lo, hi


# ============================================================================
# Part 1: Verify the 6-bit seed and Property (P_0)
# ============================================================================
def check_seed():
    assert len(A0) == 15 and len(B0) == 16
    assert set(B0) == {63 - b for b in B0}
    # Check UD of (A0, B0)
    sums = {tern6(a) + tern6(b) for a in A0 for b in B0}
    assert len(sums) == 240
    C0 = set(A0) & {63 - a for a in A0}
    E0 = set(A0) - C0
    E0p = {63 - a for a in E0}
    assert len(C0) == 12 and E0 == {10, 17, 32} and E0p == {31, 46, 53}
    # Check Property (P_0): every cross-collision e + b = e' + b' (e in E0, e' in E0')
    # satisfies S4(b') - S4(b) = -2.
    arcs = set()
    for e in E0:
        for ep in E0p:
            for b in B0:
                for bp in B0:
                    if tern6(e) + tern6(b) == tern6(ep) + tern6(bp):
                        assert S4(bp) - S4(b) == -2
                        arcs.add((b, bp))
    assert arcs == {(29, 8), (30, 16), (31, 32), (45, 9), (47, 33), (54, 18), (55, 34)}
    hist = [sum(S4(b) == k for b in B0) for k in (1, 2, 3)]
    assert hist == [7, 2, 7]
    print("[PASS] Part 1: 6-bit seed (15x16) UD and Property (P_0) verified (7 arcs, all shift -2).")


# ============================================================================
# Part 2: Brute-force UD + (P_k) verification for Stages 1, 2, 3 (+ negative controls)
# ============================================================================
def build_stage_explicit(A_prev, A_prev_dag, B_prev, rho_prev, pi_prev, score_fn, m_k, T_k, w_k):
    """Explicitly construct (A_k, A_k^dag, B_k, rho_k, pi_k) for brute-force testing."""
    C_prev = A_prev & A_prev_dag
    E_prev = A_prev - A_prev_dag

    # Choose optimal window of width w_k on B_prev^{m_k}
    by_score = defaultdict(list)
    for Y in itertools.product(B_prev, repeat=m_k):
        by_score[sum(score_fn(y) for y in Y)].append(Y)
    min_s, max_s = min(by_score), max(by_score)
    best_L = max(
        range(min_s, max_s + 1),
        key=lambda L: sum(len(by_score[s]) for s in range(L, L + w_k + 1)),
    )
    B_k = [Y for s in range(best_L, best_L + w_k + 1) for Y in by_score[s]]

    A_k = set()
    A_k_dag = set()
    rho_k = {}
    pi_k = {}

    def switch_word(X, r):
        return tuple(
            pi_prev[X[i]] if (i < r and X[i] in E_prev) else X[i]
            for i in range(m_k)
        )

    for X in itertools.product(A_prev, repeat=m_k):
        d = [rho_prev[x] if x in E_prev else 0 for x in X]
        cuts = [0]
        acc = 0
        for i, di in enumerate(d):
            acc += di
            if acc >= T_k:
                cuts.append(i + 1)
                acc = 0
        rem = acc  # in {0, ..., T_k - 1}
        for r in cuts:
            A_k.add(switch_word(X, r))
        if rem == 0:
            for r in cuts:
                A_k_dag.add(switch_word(X, r))
        else:
            for r in cuts[:-1]:
                A_k_dag.add(switch_word(X, r))
            top_w = switch_word(X, cuts[-1])
            prom_w = switch_word(X, m_k)
            A_k_dag.add(prom_w)
            rho_k[top_w] = rem
            rho_k[prom_w] = rem
            pi_k[top_w] = prom_w

    return A_k, A_k_dag, B_k, rho_k, pi_k


def check_brute_force_stages():
    print("=== Part 2: Brute-force UD & (P_k) checks (Stages 1, 2, 3 + negative controls) ===")
    # 2a. Real 6-bit seed Stage 1 at m1=2, t1=2, w1=3 (and negative control w1=4)
    A0s = set(A0)
    A0d = {63 - a for a in A0}
    E0 = A0s - A0d
    rho0 = {e: 1 for e in E0} | {63 - e: 1 for e in E0}
    pi0 = {e: 63 - e for e in E0}

    def enc_tuple(t, base, enc_elem):
        r, p = 0, 1
        for x in t:
            r += enc_elem(x) * p
            p *= base
        return r

    def count_collisions(Aset, Blist, base, enc_elem):
        seen = set()
        cols = 0
        tA = [enc_tuple(a, base, enc_elem) for a in Aset]
        tB = [enc_tuple(b, base, enc_elem) for b in Blist]
        for ta in tA:
            for tb in tB:
                s = ta + tb
                if s in seen:
                    cols += 1
                else:
                    seen.add(s)
        return cols

    A1, A1d, B1, rho1, pi1 = build_stage_explicit(A0s, A0d, B0, rho0, pi0, S4, m_k=2, T_k=2, w_k=3)
    assert len(A1) == len(A1d) == 234 and len(B1) == 207
    assert count_collisions(A1, B1, 729, tern6) == 0
    assert count_collisions(A1d, B1, 729, tern6) == 0
    # Negative control: w1=4 (= 2*T_1) MUST have collisions
    A1_bad, _, B1_bad, _, _ = build_stage_explicit(A0s, A0d, B0, rho0, pi0, S4, m_k=2, T_k=2, w_k=4)
    cols_bad = count_collisions(A1_bad, B1_bad, 729, tern6)
    assert cols_bad > 0
    print(f"  [PASS] 6-bit seed Stage 1 (m1=2, t1=2, w1=3): 0 collisions (control w1=4: {cols_bad} collisions).")

    # 2b. Full 3-stage brute-force check on 2-bit seed A={0,1}, B={0,2}, g=1, S(b)=bit1(b)
    # Stage 1: m1=3, T1=2, w1=1 -> length 6
    # Stage 2: m2=3, T2=2, w2=1 -> length 18? Too big for 3^9; use m1=2, T1=2 (w1=1 -> wait j=2, rem=0!)
    # Instead use m1=3, T1=2, w1=1 -> |A1|=16, |B1|=6, |E1|=8 (rem=1);
    # Then Stage 2: m2=3, T2=2, w2=1 -> |A2|=16^3 + ...? Wait: 16^3 = 4096, |B2| ~ 6^3/2 = 108 -> 4.4e5 sums!
    # Wait: use 1-bit seed A={0}, B={0,1}? No, |A|=1!
    # With A={0}, B={0,1}: A_dag={1}, C=empty, E={0}, E'={1}, g=1, S(b)=b!
    # THAT HAS |A0|=1, |B0|=2, SO WE CAN BRUTE-FORCE STAGE 1, STAGE 2, AND STAGE 3 COMPLETELY EXHAUSTIVELY!!
    At0 = {0}
    At0d = {1}
    Bt0 = [0, 1]
    rhot0 = {0: 1, 1: 1}
    pit0 = {0: 1}

    def St0(x):
        return x

    def enc0(x):
        return x

    # Stage 1: m1=3, T1=2, w1=1 (every base word has j=3 -> cuts=[0,2], rem=1!)
    At1, At1d, Bt1, rhot1, pit1 = build_stage_explicit(At0, At0d, Bt0, rhot0, pit0, St0, m_k=3, T_k=2, w_k=1)
    enc1 = lambda t: enc_tuple(t, 3, enc0)
    St1 = lambda t: sum(St0(x) for x in t)
    assert count_collisions(At1, Bt1, 3, enc0) == 0
    assert count_collisions(At1d, Bt1, 3, enc0) == 0

    # Stage 2: m2=3, T2=2, w2=1 (each block has weight 0 or 1, total weight up to 3, rem in {0, 1}!)
    At2, At2d, Bt2, rhot2, pit2 = build_stage_explicit(At1, At1d, Bt1, rhot1, pit1, St1, m_k=3, T_k=2, w_k=1)
    enc2 = lambda t: enc_tuple(t, 27, enc1)
    St2 = lambda t: sum(St1(x) for x in t)
    assert count_collisions(At2, Bt2, 27, enc1) == 0
    assert count_collisions(At2d, Bt2, 27, enc1) == 0

    # Check Property (P_2) exhaustively on (E2, E2', B2)!
    E2 = At2 - At2d
    E2p = At2d - At2
    sums_E2 = defaultdict(list)
    for u in E2:
        eu = enc2(u)
        for y in Bt2:
            sums_E2[eu + enc2(y)].append((u, y))
    cross2 = 0
    for up in E2p:
        eup = enc2(up)
        for yp in Bt2:
            key = eup + enc2(yp)
            if key in sums_E2:
                for u, y in sums_E2[key]:
                    cross2 += 1
                    assert rhot2[u] == rhot2[up]
                    assert St2(yp) - St2(y) == -rhot2[up]
    assert cross2 > 0

    # Stage 3: m3=2, T3=2, w3=1 (total length 18 bits!)
    At3, At3d, Bt3, rhot3, pit3 = build_stage_explicit(At2, At2d, Bt2, rhot2, pit2, St2, m_k=2, T_k=2, w_k=1)
    assert count_collisions(At3, Bt3, 27**3, enc2) == 0
    assert count_collisions(At3d, Bt3, 27**3, enc2) == 0
    # Negative control at Stage 3: w3=2 (= T_3) MUST collide!
    At3_bad, _, Bt3_bad, _, _ = build_stage_explicit(At2, At2d, Bt2, rhot2, pit2, St2, m_k=2, T_k=2, w_k=2)
    cols3_bad = count_collisions(At3_bad, Bt3_bad, 27**3, enc2)
    assert cols3_bad > 0
    print(
        f"  [PASS] 3-Stage exhaustive check (1-bit seed, len=18): "
        f"|A1|={len(At1)}, |A2|={len(At2)}, |A3|={len(At3)}, |B3|={len(Bt3)}, "
        f"P_2 cross-collisions={cross2} (all exact), Stage-3 cols=0 (control w3=2: {cols3_bad} collisions)."
    )


# ============================================================================
# Part 3: Exact integer DP & convolution for Stages 1, 2, 3
# ============================================================================
def poly_mul_int(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] += x * y
    return res


def poly_pow_int(hist, m):
    res = [1]
    base = list(hist)
    e = m
    while e > 0:
        if e & 1:
            res = poly_mul_int(res, base)
        e >>= 1
        if e:
            base = poly_mul_int(base, base)
    return res


def stage_exact_int(c_prev, B_hist_prev, L_prev, m_k, T_k):
    """Exact integer step: returns (c_new, B_hist_new, L_new, NA, NB)."""
    D = len(c_prev)
    dp_cnt = [0] * T_k
    dp_lvl = [0] * T_k
    dp_cnt[0] = 1
    dp_lvl[0] = 1
    for _ in range(m_k):
        nc = [0] * T_k
        nl = [0] * T_k
        for s in range(T_k):
            cnt = dp_cnt[s]
            lvl = dp_lvl[s]
            if cnt == 0:
                continue
            for d in range(D):
                mult = c_prev[d]
                if mult == 0:
                    continue
                ns = s + d
                if ns >= T_k:
                    nc[0] += cnt * mult
                    nl[0] += (lvl + cnt) * mult
                else:
                    nc[ns] += cnt * mult
                    nl[ns] += lvl * mult
        dp_cnt, dp_lvl = nc, nl
    NA = sum(dp_lvl)
    c_new = [NA - sum(dp_cnt[1:])] + dp_cnt[1:]

    w_k = 2 * T_k - 1
    pB = poly_pow_int(B_hist_prev, m_k)
    if w_k >= len(pB):
        best_lo = 0
        B_hist_new = pB
    else:
        pref = [0]
        for v in pB:
            pref.append(pref[-1] + v)
        best_lo = max(range(len(pB) - w_k), key=lambda i: pref[i + w_k + 1] - pref[i])
        B_hist_new = pB[best_lo : best_lo + w_k + 1]
    L_new = m_k * L_prev + best_lo
    NB = sum(B_hist_new)
    return c_new, B_hist_new, L_new, NA, NB


def fmt_rat(f, digits=20):
    getcontext().prec = digits + 15
    getcontext().rounding = ROUND_FLOOR
    val = Decimal(f.numerator) / Decimal(f.denominator)
    return f"{val:.{digits}f}"


def certify_exact_stages():
    print("=== Part 3: Exact integer + rational rate certifications (Stages 1, 2, 3) ===")
    c0 = [12, 3]
    B0_h = [7, 2, 7]
    L0 = 1

    # 3a. Cross-check Stage 1 record (52, 5) against Codex's length-312 record
    _, _, L1_c, NA1_c, NB1_c = stage_exact_int(c0, B0_h, L0, 52, 5)
    assert NA1_c == 38444168961062201681044969180129051155063096762411615966796875
    assert NB1_c == 221732553637832225296511493738427831377434110610009358845818032
    lo, hi = log2_int_enclosure(NA1_c * NB1_c)
    assert Fraction("1.319515195702792731861668928") < lo / 312
    assert hi / 312 < Fraction("1.319515195702792731861668929")
    print(f"  [PASS] Stage-1 Codex check (m1=52, T1=5, len=312): R in ({fmt_rat(lo/312, 18)}, {fmt_rat(hi/312, 18)})")

    # 3b. Stage 2 optimal record: (m1=42, T1=7), (m2=14, T2=16), length = 3,528
    t0 = time.time()
    c1, B1_h, L1, NA1, NB1 = stage_exact_int(c0, B0_h, L0, 42, 7)
    c2, B2_h, L2, NA2, NB2 = stage_exact_int(c1, B1_h, L1, 14, 16)
    n2 = 6 * 42 * 14
    assert n2 == 3528
    lo2, hi2 = log2_int_enclosure(NA2 * NB2)
    r2_lo, r2_hi = lo2 / n2, hi2 / n2
    assert r2_lo > Fraction("1.3196461447007")
    print(
        f"  [PASS] Stage-2 EXACT (len={n2}, L1={L1}, L2={L2}, {time.time()-t0:.2f}s):\n"
        f"         digits(NA2)={len(str(NA2))}, digits(NB2)={len(str(NB2))}\n"
        f"         R_2 in ({fmt_rat(r2_lo, 20)}, {fmt_rat(r2_hi, 20)})"
    )

    # 3c. Stage 3 optimal record: (m1=42, T1=7), (m2=12, T2=16), (m3=12, T3=34), length = 36,288
    t0 = time.time()
    c1b, B1b_h, L1b, NA1b, NB1b = stage_exact_int(c0, B0_h, L0, 42, 7)
    c2b, B2b_h, L2b, NA2b, NB2b = stage_exact_int(c1b, B1b_h, L1b, 12, 16)
    c3b, B3b_h, L3b, NA3b, NB3b = stage_exact_int(c2b, B2b_h, L2b, 12, 34)
    n3 = 6 * 42 * 12 * 12
    assert n3 == 36288
    lo3, hi3 = log2_int_enclosure(NA3b * NB3b)
    r3_lo, r3_hi = lo3 / n3, hi3 / n3
    assert r3_lo > Fraction("1.31965727289")
    print(
        f"  [PASS] Stage-3 EXACT (len={n3}, L1={L1b}, L2={L2b}, L3={L3b}, {time.time()-t0:.2f}s):\n"
        f"         bits(NA3)={NA3b.bit_length()}, bits(NB3)={NB3b.bit_length()}\n"
        f"         R_3 in ({fmt_rat(r3_lo, 20)}, {fmt_rat(r3_hi, 20)})"
    )


# ============================================================================
# Part 4: Outward-rounded 50-digit Decimal interval certification for Stage 4
#         Parameters: (42, 7), (12, 16), (11, 35), (12, 75), length = 399,168
# ============================================================================
def certify_stage4_interval():
    print("=== Part 4: 50-digit outward-rounded Decimal interval certification (Stage 4, len=399,168) ===")
    getcontext().prec = 60
    GUARD = Decimal("1e-45")

    def iv_add(a, b):
        getcontext().rounding = ROUND_FLOOR
        lo = a[0] + b[0]
        getcontext().rounding = ROUND_CEILING
        hi = a[1] + b[1]
        return (lo, hi)

    def iv_mul(a, b):
        assert a[0] >= 0 and b[0] >= 0
        getcontext().rounding = ROUND_FLOOR
        lo = a[0] * b[0]
        getcontext().rounding = ROUND_CEILING
        hi = a[1] * b[1]
        return (lo, hi)

    def iv_div(a, b):
        assert a[0] >= 0 and b[0] > 0
        getcontext().rounding = ROUND_FLOOR
        lo = a[0] / b[1]
        getcontext().rounding = ROUND_CEILING
        hi = a[1] / b[0]
        return (lo, hi)

    def iv_ln(a):
        assert a[0] > 0
        getcontext().rounding = ROUND_FLOOR
        lo = a[0].ln() - GUARD
        getcontext().rounding = ROUND_CEILING
        hi = a[1].ln() + GUARD
        return (lo, hi)

    def iv_poly_mul(A, B):
        res = [(Decimal(0), Decimal(0))] * (len(A) + len(B) - 1)
        for i, a in enumerate(A):
            if a[1] == 0:
                continue
            for j, b in enumerate(B):
                if b[1] == 0:
                    continue
                res[i + j] = iv_add(res[i + j], iv_mul(a, b))
        return res

    def iv_poly_pow(H, m):
        res = [(Decimal(1), Decimal(1))]
        base = list(H)
        e = m
        while e > 0:
            if e & 1:
                res = iv_poly_mul(res, base)
            e >>= 1
            if e:
                base = iv_poly_mul(base, base)
        return res

    def iv_stage(p_phi, p_B, m_k, T_k, L_prev):
        D = len(p_phi)
        dp_cnt = [(Decimal(0), Decimal(0))] * T_k
        dp_lvl = [(Decimal(0), Decimal(0))] * T_k
        dp_cnt[0] = (Decimal(1), Decimal(1))
        dp_lvl[0] = (Decimal(1), Decimal(1))
        for _ in range(m_k):
            nc = [(Decimal(0), Decimal(0))] * T_k
            nl = [(Decimal(0), Decimal(0))] * T_k
            for s in range(T_k):
                cnt = dp_cnt[s]
                lvl = dp_lvl[s]
                if cnt[1] == 0:
                    continue
                for d in range(D):
                    pr = p_phi[d]
                    if pr[1] == 0:
                        continue
                    ns = s + d
                    if ns >= T_k:
                        nc[0] = iv_add(nc[0], iv_mul(cnt, pr))
                        nl[0] = iv_add(nl[0], iv_mul(iv_add(lvl, cnt), pr))
                    else:
                        nc[ns] = iv_add(nc[ns], iv_mul(cnt, pr))
                        nl[ns] = iv_add(nl[ns], iv_mul(lvl, pr))
            dp_cnt, dp_lvl = nc, nl
        exp_lvls = (Decimal(0), Decimal(0))
        for x in dp_lvl:
            exp_lvls = iv_add(exp_lvls, x)
        # New normalized p_phi: p_new[s] = dp_cnt[s] / exp_lvls for s >= 1,
        # and p_new[0] = (exp_lvls - sum_{s>=1} dp_cnt[s]) / exp_lvls
        sum_pos = (Decimal(0), Decimal(0))
        for s in range(1, T_k):
            sum_pos = iv_add(sum_pos, dp_cnt[s])
        getcontext().rounding = ROUND_FLOOR
        c0_lo = max(Decimal(0), exp_lvls[0] - sum_pos[1])
        getcontext().rounding = ROUND_CEILING
        c0_hi = max(Decimal(0), exp_lvls[1] - sum_pos[0])
        p_phi_new = [iv_div((c0_lo, c0_hi), exp_lvls)] + [
            iv_div(dp_cnt[s], exp_lvls) for s in range(1, T_k)
        ]

        # B window
        w_k = 2 * T_k - 1
        pB = iv_poly_pow(p_B, m_k)
        # Pick best window by midpoint
        mids = [float(x[0] + x[1]) * 0.5 for x in pB]
        pref = [0.0]
        for v in mids:
            pref.append(pref[-1] + v)
        best_lo = max(range(len(pB) - w_k), key=lambda i: pref[i + w_k + 1] - pref[i])
        win = pB[best_lo : best_lo + w_k + 1]
        keep_B = (Decimal(0), Decimal(0))
        for x in win:
            keep_B = iv_add(keep_B, x)
        p_B_new = [iv_div(x, keep_B) for x in win]
        L_new = m_k * L_prev + best_lo
        return p_phi_new, p_B_new, L_new, exp_lvls, keep_B

    ln2_iv = iv_ln((Decimal(2), Decimal(2)))
    # Base rate = log2(240)/6
    r_iv = iv_div(iv_ln((Decimal(240), Decimal(240))), iv_mul((Decimal(6), Decimal(6)), ln2_iv))
    p_phi = [iv_div((Decimal(12), Decimal(12)), (Decimal(15), Decimal(15))),
             iv_div((Decimal(3), Decimal(3)), (Decimal(15), Decimal(15)))]
    p_B = [iv_div((Decimal(7), Decimal(7)), (Decimal(16), Decimal(16))),
           iv_div((Decimal(2), Decimal(2)), (Decimal(16), Decimal(16))),
           iv_div((Decimal(7), Decimal(7)), (Decimal(16), Decimal(16)))]
    L = 1
    M_prod = 1
    stages = [(42, 7), (12, 16), (11, 35), (12, 75)]
    t0 = time.time()
    for idx, (m_k, T_k) in enumerate(stages, 1):
        p_phi, p_B, L, exp_lvls, keep_B = iv_stage(p_phi, p_B, m_k, T_k, L)
        M_prod *= m_k
        # Rate gain = (ln(exp_lvls) + ln(keep_B)) / (6 * M_prod * ln(2))
        # Note keep_B <= 1 so ln(keep_B) <= 0; use iv_ln(exp_lvls * keep_B) since product > 1!
        prod_iv = iv_mul(exp_lvls, keep_B)
        assert prod_iv[0] > Decimal(1), f"Stage {idx} prod <= 1: {prod_iv}"
        gain_iv = iv_div(iv_ln(prod_iv), iv_mul((Decimal(6 * M_prod), Decimal(6 * M_prod)), ln2_iv))
        r_iv = iv_add(r_iv, gain_iv)
        print(f"  Stage {idx} (m={m_k}, T={T_k}, L={L}, len={6*M_prod}): R_{idx} in ({r_iv[0]:.20f}, {r_iv[1]:.20f})")
    assert r_iv[0] > Decimal("1.31965834689")
    print(f"  [PASS] Stage-4 interval certified in {time.time()-t0:.2f}s: R_4 > 1.31965834689 (len=399,168).")


if __name__ == "__main__":
    check_seed()
    check_brute_force_stages()
    certify_exact_stages()
    certify_stage4_interval()
    print("\nALL PROMOTION-TOWER VERIFICATIONS AND CERTIFICATIONS PASSED.")
