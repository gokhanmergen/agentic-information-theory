"""Independent 60-digit mpmath.iv certification of explicit k-letter Cover-Leung strategies:
  1) kramer_k2_best.npz : Kramer's binary additive noisy MAC Y = X1 + X2 + N, k = 2
  2) whalf_k2_best.npz  : W_{1/2} (Y = X_J), k = 2
  3) whalf_k3_best.npz  : W_{1/2} (Y = X_J), k = 3
  4) whalf_k4_best.npz  : W_{1/2} (Y = X_J), k = 4 (if present)

Soundness & Independence:
- Every saved strategy law (pu, P1, P2) is first quantized to EXACT integers summing to
  D = 10^12 (dropping atoms with weight 0 so the joint table is exact and compact),
  so sum_u pu[u] = 1, sum_a P1[u,a] = 1, sum_b P2[u,b] = 1 hold as EXACT rational identities.
- The super-channel V[s1, s2, y^k] = prod_i W(y_i | s1_i(y^{i-1}), s2_i(y^{i-1})) is built
  from EXACT rational channel probabilities (1/2 for Kramer, 0/1/2/1 for W_{1/2}).
- Every rate is certified in 60-digit mpmath.iv via TWO independent formulas:
  (Path A) Literal Lean `coverLeungKLetterRegion` formulas directly on the full joint table
           J(u, s1, s2, y^k) = pu(u) * P1(u, s1) * P2(u, s2) * V(s1, s2, y^k):
             I(S1; Y^k | S2, U) = H(S1, S2, U) + H(Y^k, S2, U) - H(S1, Y^k, S2, U) - H(S2, U)
             I(S2; Y^k | S1, U) = H(S2, S1, U) + H(Y^k, S1, U) - H(S1, S2, Y^k, U) - H(S1, U)
             I(S1, S2; Y^k)     = H(S1, S2) + H(Y^k) - H(S1, S2, Y^k)
  (Path B) Factored form:
             H_cond = E[H(Y^k | S1, S2)],
             A1 = H(Y^k | S2, U) - H_cond,
             A2 = H(Y^k | S1, U) - H_cond,
             B  = H(Y^k) - H_cond.
- Both paths are verified to agree to < 1e-45, and outward-rounded LOWER bounds (.a) are reported!
"""
import itertools
import os
import time
from fractions import Fraction
import numpy as np
import mpmath as mp
from mpmath import iv

mp.mp.dps = 60
iv.dps = 60

LN2_IV = iv.log(iv.mpf(2))


def iv_lo(x):
    return mp.make_mpf(x._mpi_[0])


def iv_hi(x):
    return mp.make_mpf(x._mpi_[1])


def frac_to_iv(f: Fraction):
    if f.numerator == 0:
        return iv.mpf(0)
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def iv_H_list(probs_iv):
    """Entropy in bits of a list of nonnegative iv probabilities (exact 0 skipped)."""
    s = iv.mpf(0)
    for p in probs_iv:
        if iv_lo(p) == 0 and iv_hi(p) == 0:
            continue
        s -= p * iv.log(p)
    return s / LN2_IV


def quantize_pmf(arr, D=10**12):
    """Convert a float 1D probability vector into exact Fractions summing to 1."""
    arr = np.maximum(np.asarray(arr, dtype=float), 0.0)
    arr = arr / arr.sum()
    ints = [int(round(x * D)) for x in arr]
    diff = D - sum(ints)
    idx_max = int(np.argmax(ints))
    ints[idx_max] += diff
    assert sum(ints) == D and all(x >= 0 for x in ints)
    return [Fraction(x, D) for x in ints]


def all_strategies_k(k, nx, ny):
    per_step = []
    for i in range(k):
        prefixes = list(itertools.product(range(ny), repeat=i))
        per_step.append([dict(zip(prefixes, vals))
                         for vals in itertools.product(range(nx), repeat=len(prefixes))])
    return list(itertools.product(*per_step))


def strategy_from_k4_id(sid):
    """Decode bit-packed k=4 binary-input binary-output strategy ID into step dicts."""
    s0 = {(): (sid >> 0) & 1}
    s1 = {(y0,): (sid >> (1 + y0)) & 1 for y0 in range(2)}
    s2 = {(y0, y1): (sid >> (3 + 2 * y0 + y1)) & 1 for y0 in range(2) for y1 in range(2)}
    s3 = {(y0, y1, y2): (sid >> (7 + 4 * y0 + 2 * y1 + y2)) & 1
          for y0 in range(2) for y1 in range(2) for y2 in range(2)}
    return (s0, s1, s2, s3)


def eval_exact_V(W_frac, k, S1_list, S2_list, ny):
    """Build exact Fraction table V[a][b][c] = prod_i W(y_i | s1_i(y^{i-1}), s2_i(y^{i-1}))."""
    ys = list(itertools.product(range(ny), repeat=k))
    n1, n2, nyk = len(S1_list), len(S2_list), len(ys)
    V = [[[Fraction(0) for _ in range(nyk)] for _ in range(n2)] for _ in range(n1)]
    for a, s1 in enumerate(S1_list):
        for b, s2 in enumerate(S2_list):
            row_sum = Fraction(0)
            for c, y in enumerate(ys):
                pr = Fraction(1)
                for i in range(k):
                    pref = y[:i]
                    pr *= W_frac[s1[i][pref]][s2[i][pref]][y[i]]
                    if pr == 0:
                        break
                V[a][b][c] = pr
                row_sum += pr
            assert row_sum == 1, f"Row ({a},{b}) sum = {row_sum}"
    return V


def certify_law(label, W_frac, k, ny, pu_f, P1_f, P2_f, S1_all, S2_all):
    t0 = time.time()
    # Prune inactive u and strategies (only keep prob > 1e-9 so exact table stays small & fast)
    pu_clean = np.where(pu_f > 1e-9, pu_f, 0.0)
    act_u = [u for u in range(len(pu_clean)) if pu_clean[u] > 0]
    pu_q = quantize_pmf([pu_clean[u] for u in act_u])

    P1_sub = P1_f[act_u]
    P2_sub = P2_f[act_u]
    P1_sub = np.where(P1_sub > 1e-9, P1_sub, 0.0)
    P2_sub = np.where(P2_sub > 1e-9, P2_sub, 0.0)

    act_s1 = sorted(set(i for u in range(len(act_u)) for i in range(P1_sub.shape[1]) if P1_sub[u, i] > 0))
    act_s2 = sorted(set(j for u in range(len(act_u)) for j in range(P2_sub.shape[1]) if P2_sub[u, j] > 0))

    S1_used = [S1_all[i] for i in act_s1]
    S2_used = [S2_all[j] for j in act_s2]
    nu, n1, n2 = len(act_u), len(act_s1), len(act_s2)

    P1_q = [quantize_pmf([P1_sub[u, i] for i in act_s1]) for u in range(nu)]
    P2_q = [quantize_pmf([P2_sub[u, j] for j in act_s2]) for u in range(nu)]

    V_frac = eval_exact_V(W_frac, k, S1_used, S2_used, ny)
    nyk = ny ** k

    # --- PATH A: Literal Lean formulas on full joint table J(u, a, b, y) ---
    J_sum = Fraction(0)
    p_u_a_b_y = []
    p_u_a_b = []
    p_u_a_y = {}
    p_u_b_y = {}
    p_u_a = {}
    p_u_b = {}
    p_a_b_y = {}
    p_a_b = {}
    p_y = [Fraction(0)] * nyk

    for u in range(nu):
        for a in range(n1):
            pua = pu_q[u] * P1_q[u][a]
            if pua == 0:
                continue
            p_u_a[(u, a)] = p_u_a.get((u, a), Fraction(0)) + pua
            for b in range(n2):
                puab = pua * P2_q[u][b]
                if puab == 0:
                    continue
                p_u_a_b.append(puab)
                p_a_b[(a, b)] = p_a_b.get((a, b), Fraction(0)) + puab
                p_u_b[(u, b)] = p_u_b.get((u, b), Fraction(0)) + puab
                for c in range(nyk):
                    v = V_frac[a][b][c]
                    if v == 0:
                        continue
                    jval = puab * v
                    J_sum += jval
                    p_u_a_b_y.append(jval)
                    p_u_a_y[(u, a, c)] = p_u_a_y.get((u, a, c), Fraction(0)) + jval
                    p_u_b_y[(u, b, c)] = p_u_b_y.get((u, b, c), Fraction(0)) + jval
                    p_a_b_y[(a, b, c)] = p_a_b_y.get((a, b, c), Fraction(0)) + jval
                    p_y[c] += jval

    assert J_sum == 1, f"Joint sum != 1: {J_sum}"

    H_UABY = iv_H_list([frac_to_iv(x) for x in p_u_a_b_y])
    H_UAB = iv_H_list([frac_to_iv(x) for x in p_u_a_b])
    H_UAY = iv_H_list([frac_to_iv(x) for x in p_u_a_y.values()])
    H_UBY = iv_H_list([frac_to_iv(x) for x in p_u_b_y.values()])
    H_UA = iv_H_list([frac_to_iv(x) for x in p_u_a.values()])
    H_UB = iv_H_list([frac_to_iv(x) for x in p_u_b.values()])
    H_ABY = iv_H_list([frac_to_iv(x) for x in p_a_b_y.values()])
    H_AB = iv_H_list([frac_to_iv(x) for x in p_a_b.values()])
    H_Y = iv_H_list([frac_to_iv(x) for x in p_y])

    # Literal Lean formulas divided by k:
    A1_lean = (H_UAB + H_UBY - H_UABY - H_UB) / iv.mpf(k)
    A2_lean = (H_UAB + H_UAY - H_UABY - H_UA) / iv.mpf(k)
    B_lean = (H_AB + H_Y - H_ABY) / iv.mpf(k)

    # --- PATH B: Independent factored conditional entropy computation ---
    HV_iv = [[iv_H_list([frac_to_iv(V_frac[a][b][c]) for c in range(nyk)]) for b in range(n2)] for a in range(n1)]
    Hcond = iv.mpf(0)
    H_Y_g_UB = iv.mpf(0)
    H_Y_g_UA = iv.mpf(0)
    for u in range(nu):
        for a in range(n1):
            for b in range(n2):
                puab = pu_q[u] * P1_q[u][a] * P2_q[u][b]
                if puab > 0:
                    Hcond += frac_to_iv(puab) * HV_iv[a][b]
        for b in range(n2):
            pub = pu_q[u] * P2_q[u][b]
            if pub == 0:
                continue
            qy = [sum(P1_q[u][a] * V_frac[a][b][c] for a in range(n1)) for c in range(nyk)]
            H_Y_g_UB += frac_to_iv(pub) * iv_H_list([frac_to_iv(q) for q in qy])
        for a in range(n1):
            pua = pu_q[u] * P1_q[u][a]
            if pua == 0:
                continue
            qy = [sum(P2_q[u][b] * V_frac[a][b][c] for b in range(n2)) for c in range(nyk)]
            H_Y_g_UA += frac_to_iv(pua) * iv_H_list([frac_to_iv(q) for q in qy])

    A1_fac = (H_Y_g_UB - Hcond) / iv.mpf(k)
    A2_fac = (H_Y_g_UA - Hcond) / iv.mpf(k)
    B_fac = (H_Y - Hcond) / iv.mpf(k)

    # Cross-check Path A vs Path B!
    d1 = abs(iv_lo(A1_lean) - iv_lo(A1_fac))
    d2 = abs(iv_lo(A2_lean) - iv_lo(A2_fac))
    dB = abs(iv_lo(B_lean) - iv_lo(B_fac))
    assert max(d1, d2, dB) < mp.mpf("1e-45"), f"Path mismatch: {d1}, {d2}, {dB}"

    sum_lb = min(iv_lo(A1_lean + A2_lean), iv_lo(B_lean))
    sym_lb = min(iv_lo(A1_lean), iv_lo(A2_lean), iv_lo(B_lean / iv.mpf(2)))

    print(f"[{label}] (nu={nu}, |S1|={n1}, |S2|={n2}, |Y^k|={nyk}) [{time.time()-t0:.2f}s]")
    print(f"  I(S1;Y^k|S2,U)/k >= {mp.nstr(iv_lo(A1_lean), 16)}  (width {mp.nstr(iv_hi(A1_lean)-iv_lo(A1_lean), 3)})")
    print(f"  I(S2;Y^k|S1,U)/k >= {mp.nstr(iv_lo(A2_lean), 16)}  (width {mp.nstr(iv_hi(A2_lean)-iv_lo(A2_lean), 3)})")
    print(f"  I(S1,S2;Y^k)/k   >= {mp.nstr(iv_lo(B_lean), 16)}  (width {mp.nstr(iv_hi(B_lean)-iv_lo(B_lean), 3)})")
    print(f"  CERTIFIED SUM-RATE >= {mp.nstr(sum_lb, 16)}")
    print(f"  CERTIFIED SYM-RATE >= {mp.nstr(sym_lb, 16)}  (Path A vs B max diff: {mp.nstr(max(d1,d2,dB), 3)})", flush=True)
    return sum_lb, sym_lb


if __name__ == "__main__":
    # Exact channel fractions
    W_kr = [[[Fraction(0) for _ in range(4)] for _ in range(2)] for _ in range(2)]
    for x1 in range(2):
        for x2 in range(2):
            for n in range(2):
                W_kr[x1][x2][x1 + x2 + n] += Fraction(1, 2)

    W_half = [[[Fraction(0) for _ in range(2)] for _ in range(2)] for _ in range(2)]
    for x1 in range(2):
        for x2 in range(2):
            p = Fraction(x1 + x2, 2)
            W_half[x1][x2][0] = 1 - p
            W_half[x1][x2][1] = p

    base_dir = "attempts/mac-with-feedback/code/wave2-nit"

    # 1. Kramer k = 2
    d = np.load(f"{base_dir}/kramer_k2_best.npz")
    S_kr2 = all_strategies_k(2, 2, 4)
    certify_law("Kramer k=2 (sum/sym)", W_kr, 2, 4, d["pu"], d["P1"], d["P2"], S_kr2, S_kr2)
    print()

    # 2. W_{1/2} k = 2
    d = np.load(f"{base_dir}/whalf_k2_best.npz")
    S_h2 = all_strategies_k(2, 2, 2)
    certify_law("W_{1/2} k=2", W_half, 2, 2, d["pu"], d["P1"], d["P2"], S_h2, S_h2)
    print()

    # 3. W_{1/2} k = 3
    d = np.load(f"{base_dir}/whalf_k3_best.npz")
    S_h3 = all_strategies_k(3, 2, 2)
    certify_law("W_{1/2} k=3", W_half, 3, 2, d["pu"], d["P1"], d["P2"], S_h3, S_h3)
    print()

    # 4. W_{1/2} k = 4 (if already saved!)
    k4_path = f"{base_dir}/whalf_k4_best.npz"
    if os.path.exists(k4_path):
        d = np.load(k4_path)
        S1_h4 = [strategy_from_k4_id(int(i)) for i in d["pool1"]]
        S2_h4 = [strategy_from_k4_id(int(i)) for i in d["pool2"]]
        certify_law("W_{1/2} k=4", W_half, 4, 2, d["pu"], d["P1"], d["P2"], S1_h4, S2_h4)
