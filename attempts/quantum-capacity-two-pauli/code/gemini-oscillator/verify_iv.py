#!/usr/bin/env python3
r"""Independent rigorous interval-arithmetic verifier (mpmath.iv + Weyl residuals)
for finite-Fock-support bosonic codes on phase-insensitive Gaussian channels
Phi = Amp_g o Loss_tau with an output Fock erasure-flag truncation D.

Supports both:
  - two-Pauli Y-pole limit: tau = 1 - p, g = (1 - p)/(1 - 2p), 0 < p < 1/2
  - depolarizing limit:     eta = 1 - 4p/3, tau = 2 eta^2/(1 + eta),
                            g = (1 + eta)/(2 eta), 0 < p < 3/4

Certification method (independent of FLINT/Arb):
  1. Construct exact output blocks (B_ret, B_tail, RB_ret, R_tail) in mpmath.iv
     interval arithmetic from exact rational p and exact Gaussian-integer amplitudes.
  2. Automatically detect exact connected-component (e.g. mod-m) block structure
     directly from exact integer zero entries of the amplitudes, certifying each
     independent Hermitian block separately.
  3. Verify trace(B_ret) + trace(B_tail) contains 1 and
     trace(RB_ret) + trace(R_tail) contains 1.
  4. For each Hermitian block M, compute approximate eigenpairs (D, U) in float64
     (or high-precision mpmath.mp if requested), then compute rigorous mpmath.iv
     upper bounds on:
        delta = ||U^H U - I||_F  (requiring delta < 1)
        res   = ||M - U D U^H||_F
     By the unitary polar factor V = U (U^H U)^{-1/2}, ||U - V||_op <= delta / (1 + sqrt(1 - delta)) <= delta,
     and ||M - V D V^H||_op <= res + delta * (2 + delta) * ||D||_op =: eps.
     By Weyl's theorem, every exact eigenvalue lambda_k(M) lies in [d_k - eps, d_k + eps] \cap [0, 1].
  5. Bound each block entropy S_sub(M) = sum_k eta(lambda_k) by concavity of
     eta(x) = -x log_2(x) on [0, 1].
"""

import argparse
import json
import time
from fractions import Fraction
from math import comb
from pathlib import Path

import mpmath as mp
from mpmath import iv
import numpy as np


def iv_from_frac(f: Fraction):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def channel_params(channel: str, p_num: int, p_den: int):
    p = Fraction(p_num, p_den)
    if channel == "twopauli":
        if not (0 < 2 * p_num < p_den):
            raise ValueError("two-Pauli requires 0 < p < 1/2")
        tau = 1 - p
        inv_g = (1 - 2 * p) / (1 - p)
    elif channel == "depol":
        if not (0 < 4 * p_num < 3 * p_den):
            raise ValueError("depolarizing requires 0 < p < 3/4")
        eta = 1 - Fraction(4, 3) * p
        tau = (2 * eta * eta) / (1 + eta)
        inv_g = (2 * eta) / (1 + eta)
    else:
        raise ValueError(f"unknown channel: {channel}")
    return tau, inv_g


def build_fock_amplitudes(tau_frac: Fraction, inv_g_frac: Fraction, input_levels: int, output_levels: int):
    """Exact interval enclosures of L_{s, lost} and A_{h, r}."""
    tau = iv_from_frac(tau_frac)
    one_minus_tau = iv_from_frac(1 - tau_frac)
    inv_g = iv_from_frac(inv_g_frac)
    one_minus_inv_g = iv_from_frac(1 - inv_g_frac)

    sqrt_tau = iv.sqrt(tau)
    sqrt_loss = iv.sqrt(one_minus_tau)
    sqrt_inv_g = iv.sqrt(inv_g)
    sqrt_added = iv.sqrt(one_minus_inv_g)

    pow_st = [iv.mpf(1)]
    pow_sl = [iv.mpf(1)]
    for _ in range(input_levels):
        pow_st.append(pow_st[-1] * sqrt_tau)
        pow_sl.append(pow_sl[-1] * sqrt_loss)

    pow_sig = [iv.mpf(1)]
    for _ in range(input_levels + 1):
        pow_sig.append(pow_sig[-1] * sqrt_inv_g)
    pow_sa = [iv.mpf(1)]
    for _ in range(output_levels):
        pow_sa.append(pow_sa[-1] * sqrt_added)

    loss = [
        [iv.sqrt(iv.mpf(comb(s, lost))) * pow_st[s - lost] * pow_sl[lost]
         for lost in range(s + 1)]
        for s in range(input_levels)
    ]
    gain = [
        {r: iv.sqrt(iv.mpf(comb(r, h))) * pow_sig[h + 1] * pow_sa[r - h]
         for r in range(h, output_levels)}
        for h in range(input_levels)
    ]
    return loss, gain


def exact_is_real(integer_rows):
    return all(im == 0 for row in integer_rows for _, im in row)


def detect_mod_symmetry(integer_rows):
    """Check if every row i has exact integer support in a single residue class mod m
    for the largest useful modulus m in (6, 5, 4, 3, 2). Returns (m, residues) or (1, None)."""
    rank = len(integer_rows)
    for m in (6, 5, 4, 3, 2):
        residues = []
        ok = True
        for row in integer_rows:
            nz_res = {s % m for s, (re, im) in enumerate(row) if re != 0 or im != 0}
            if len(nz_res) == 0:
                residues.append(0)
            elif len(nz_res) == 1:
                residues.append(next(iter(nz_res)))
            else:
                ok = False
                break
        if ok:
            return m, residues
    return 1, None


def compute_blocks_iv(tau_frac: Fraction, inv_g_frac: Fraction, integer_rows, output_levels: int):
    """Construct exact interval matrices for RB_ret, R_tail, B_ret, B_tail using
    the factorized Loss -> Amp evaluation along each diagonal d = s - t."""
    rank = len(integer_rows)
    size = len(integer_rows[0])
    if any(len(row) != size for row in integer_rows):
        raise ValueError("ragged amplitude matrix")
    norm_int = sum(re * re + im * im for row in integer_rows for re, im in row)
    if norm_int <= 0:
        raise ValueError("zero amplitude matrix")
    norm_iv = iv.mpf(norm_int)
    is_real = exact_is_real(integer_rows)
    mod_m, residues = detect_mod_symmetry(integer_rows)

    loss, gain = build_fock_amplitudes(tau_frac, inv_g_frac, size, output_levels)

    # Exact nonzero support per row
    row_nz = [
        [s for s, (re, im) in enumerate(row) if re != 0 or im != 0]
        for row in integer_rows
    ]
    z_iv = [
        [iv.mpf(re) if is_real else iv.mpc(re, im) for re, im in row]
        for row in integer_rows
    ]
    z_conj_iv = [
        [iv.mpf(re) if is_real else iv.mpc(re, -im) for re, im in row]
        for row in integer_rows
    ]

    # Exact input marginal on R: ref[i][j] = sum_s z[i,s] z[j,s]* / norm
    zero_val = iv.mpf(0) if is_real else iv.mpc(0, 0)
    ref = [[zero_val for _ in range(rank)] for _ in range(rank)]
    for i in range(rank):
        for j in range(i, rank):
            acc_re = 0
            acc_im = 0
            for s in row_nz[i]:
                re_i, im_i = integer_rows[i][s]
                re_j, im_j = integer_rows[j][s]
                if re_j != 0 or im_j != 0:
                    acc_re += re_i * re_j + im_i * im_j
                    acc_im += im_i * re_j - re_i * im_j
            val = iv.mpf(acc_re) / norm_iv if is_real else iv.mpc(acc_re, acc_im) / norm_iv
            ref[i][j] = val
            if i != j:
                ref[j][i] = val if is_real else iv.mpc(acc_re, -acc_im) / norm_iv

    # Precompute needed diagonals d = s - t per (i, j) pair (i <= j)
    # Apply Loss_tau then Amp_g on each diagonal d!
    # Store output blocks as dicts (i, j) -> dict (r, c) -> iv value (only active entries)
    rb_blocks = {}
    for i in range(rank):
        for j in range(i, rank):
            # Group active (s, t) by d = s - t
            by_d = {}
            for s in row_nz[i]:
                for t in row_nz[j]:
                    d = s - t
                    by_d.setdefault(d, []).append((s, t))
            out_entries = {}
            for d, pairs in by_d.items():
                # 1) Loss step: Y[a] = sum_{l >= 0} L_{a+l, l} L_{a-d+l, l} X[a+l, a-d+l]
                # where a = s - l, b = t - l = a - d, a >= max(0, d), a < size if d>=0 else size+d
                a_min = max(0, d)
                a_max = min(size - 1, size - 1 + d)
                Y = {}
                for s, t in pairs:
                    x_val = z_iv[i][s] * z_conj_iv[j][t] / norm_iv
                    max_l = min(s, t)
                    for lost in range(max_l + 1):
                        a = s - lost
                        coeff = loss[s][lost] * loss[t][lost]
                        if a in Y:
                            Y[a] += x_val * coeff
                        else:
                            Y[a] = x_val * coeff
                # 2) Amp step: B[r, r-d] = sum_{a <= r, a in Y} A_{a, r} A_{a-d, r-d} Y[a]
                r_min = max(0, d)
                r_max = min(output_levels - 1, output_levels - 1 + d)
                if not Y:
                    continue
                active_a = sorted(Y.keys())
                for r in range(r_min, r_max + 1):
                    c = r - d
                    acc = zero_val
                    has_term = False
                    for a in active_a:
                        if a > r:
                            break
                        b = a - d
                        acc += Y[a] * (gain[a][r] * gain[b][c])
                        has_term = True
                    if has_term:
                        out_entries[(r, c)] = acc
            rb_blocks[(i, j)] = out_entries

    # Subtract retained diagonal trace from ref to obtain R_tail
    for i in range(rank):
        for j in range(i, rank):
            entries = rb_blocks[(i, j)]
            tr_ret = zero_val
            for r in range(output_levels):
                if (r, r) in entries:
                    tr_ret += entries[(r, r)]
            ref[i][j] -= tr_ret
            if i != j:
                ref[j][i] = ref[i][j] if is_real else iv.mpc(ref[i][j].real, -ref[i][j].imag)

    # Assemble Bob retained sparse entries
    b_entries = {}
    for i in range(rank):
        for (r, c), val in rb_blocks[(i, i)].items():
            if (r, c) in b_entries:
                b_entries[(r, c)] += val
            else:
                b_entries[(r, c)] = val

    b_tail_val = sum((ref[i][i].real if not is_real else ref[i][i]) for i in range(rank))

    return {
        "rank": rank,
        "output_levels": output_levels,
        "is_real": is_real,
        "mod_m": mod_m,
        "residues": residues,
        "rb_blocks": rb_blocks,
        "b_entries": b_entries,
        "r_tail": ref,
        "b_tail": b_tail_val,
    }


def extract_dense_submatrix_rb(data, idx_list):
    """idx_list: list of (i, r) pairs. Returns dense iv matrix of size len x len."""
    L = len(idx_list)
    is_real = data["is_real"]
    zero_val = iv.mpf(0) if is_real else iv.mpc(0, 0)
    M = [[zero_val for _ in range(L)] for _ in range(L)]
    rb_blocks = data["rb_blocks"]
    for a, (i, r) in enumerate(idx_list):
        for b in range(a, L):
            j, c = idx_list[b]
            if i <= j:
                val = rb_blocks[(i, j)].get((r, c), zero_val)
            else:
                v = rb_blocks[(j, i)].get((c, r), zero_val)
                val = v if is_real else iv.mpc(v.real, -v.imag)
            M[a][b] = val
            if a != b:
                M[b][a] = val if is_real else iv.mpc(val.real, -val.imag)
    return M


def extract_dense_submatrix_b(data, r_list):
    L = len(r_list)
    is_real = data["is_real"]
    zero_val = iv.mpf(0) if is_real else iv.mpc(0, 0)
    M = [[zero_val for _ in range(L)] for _ in range(L)]
    b_entries = data["b_entries"]
    for a, r in enumerate(r_list):
        for b in range(a, L):
            c = r_list[b]
            val = b_entries.get((r, c), zero_val)
            M[a][b] = val
            if a != b:
                M[b][a] = val if is_real else iv.mpc(val.real, -val.imag)
    return M


def iv_matrix_frob_norm_upper(A, is_real: bool):
    """Rigorous upper bound on ||A||_F for an iv matrix A."""
    acc = iv.mpf(0)
    for row in A:
        for val in row:
            if is_real:
                acc += val * val
            else:
                acc += val.real * val.real + val.imag * val.imag
    return iv.sqrt(acc).b  # upper endpoint (mpf)


def exact_int_matmul(A_int, B_int, limb_bits=20):
    """Exact matrix multiplication of 2D Python-int arrays A_int (m x k) and B_int (k x p)
    using signed base-2^limb_bits decomposition and overflow-guarded numpy int64 GEMM.
    Returns a 2D list of exact Python ints."""
    m = len(A_int)
    k = len(A_int[0])
    p = len(B_int[0])
    base = 1 << limb_bits
    half = base >> 1
    mask = base - 1
    # Overflow guard: each limb has |x| <= half = 2^(limb_bits-1),
    # so max dot product <= k * half^2 < 2^62.
    if k * half * half >= (1 << 62):
        raise OverflowError("limb_bits too large for int64 safety")

    def to_limbs(M, rows, cols):
        # Copy into Python ints and extract balanced signed limbs in [-half, half]
        rem = [list(row) for row in M]
        limbs = []
        while True:
            any_nz = False
            arr = np.zeros((rows, cols), dtype=np.int64)
            for i in range(rows):
                ri = rem[i]
                for j in range(cols):
                    v = ri[j]
                    if v != 0:
                        any_nz = True
                        r = v & mask
                        if r >= half:
                            r -= base
                        arr[i, j] = r
                        ri[j] = (v - r) >> limb_bits
            if not any_nz:
                break
            limbs.append(arr)
        if not limbs:
            limbs.append(np.zeros((rows, cols), dtype=np.int64))
        return limbs

    A_limbs = to_limbs(A_int, m, k)
    B_limbs = to_limbs(B_int, k, p)

    # Accumulate by diagonal s = a_idx + b_idx in Python arbitrary-precision ints
    C = [[0] * p for _ in range(m)]
    max_s = len(A_limbs) + len(B_limbs) - 2
    for s in range(max_s + 1):
        shift = s * limb_bits
        # Sum all products for this shift using object/int64 carefully
        acc_list = []
        for a_idx in range(max(0, s - len(B_limbs) + 1), min(len(A_limbs), s + 1)):
            b_idx = s - a_idx
            prod = A_limbs[a_idx] @ B_limbs[b_idx]  # exact int64!
            acc_list.append(prod)
        if len(acc_list) == 1:
            P = acc_list[0]
            for i in range(m):
                Ci = C[i]
                Pi = P[i].tolist()
                for j in range(p):
                    if Pi[j]:
                        Ci[j] += Pi[j] << shift
        else:
            # Convert each int64 to Python int before summing to avoid any overflow
            for P in acc_list:
                for i in range(m):
                    Ci = C[i]
                    Pi = P[i].tolist()
                    for j in range(p):
                        if Pi[j]:
                            Ci[j] += Pi[j] << shift
    return C


def mpf_round_scaled_int(x_mpf, scale_bits: int) -> int:
    """Exact integer round(x_mpf * 2^scale_bits) using mpmath."""
    scaled = mp.ldexp(x_mpf, scale_bits)
    return int(mp.nint(scaled))


def polish_eigh_dd_real(M_iv):
    """Fast ~28-digit numerical Hermitian eigensolver (untrusted witness generator for Weyl
    certification!) using double-double deflated eigh + first-order Rayleigh-Schrodinger
    rotation + Newton-Schulz orthonormalization. Returns (B, D_int, Ur)."""
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import dd_bosonic as ddb

    n = len(M_iv)
    M_hi = np.zeros((n, n), dtype=np.float64)
    M_lo = np.zeros((n, n), dtype=np.float64)
    with mp.workdps(45):
        for i in range(n):
            for j in range(i, n):
                v = mp.mpf(M_iv[i][j].mid)
                hi = float(v)
                lo = float(v - mp.mpf(hi))
                M_hi[i, j] = M_hi[j, i] = hi
                M_lo[i, j] = M_lo[j, i] = lo

    _, V0 = np.linalg.eigh(M_hi)
    z0 = np.zeros_like(V0)
    # 1. Newton-Schulz orthonormalize V0
    def ns_ortho(Vh, Vl):
        Gh, Gl = ddb.dd_matmul_exact(Vh.T, Vl.T, Vh, Vl)
        Gh[np.arange(n), np.arange(n)] -= 1.0
        Gh, Gl = ddb.quick_two_sum(Gh, Gl)
        ch, cl = ddb.dd_matmul_exact(Vh, Vl, Gh, Gl)
        return ddb.dd_sub(Vh, Vl, 0.5 * ch, 0.5 * cl)

    Vh, Vl = ns_ortho(V0, z0)
    # 2. A = V^T M V + Stage-2 deflation on tiny subspace
    MVh, MVl = ddb.dd_matmul_exact(M_hi, M_lo, Vh, Vl)
    Ah, Al = ddb.dd_matmul_exact(Vh.T, Vl.T, MVh, MVl)
    Ah, Al = ddb.dd_add(Ah, Al, Ah.T, Al.T)
    Ah *= 0.5; Al *= 0.5

    tiny = np.where(np.diag(Ah) < 1e-10)[0]
    if len(tiny) > 1:
        A_sub = 0.5 * (Ah[np.ix_(tiny, tiny)] + Ah[np.ix_(tiny, tiny)].T)
        _, Vt = np.linalg.eigh(A_sub)
        zt = np.zeros_like(Vt)
        Gt_h, Gt_l = ddb.dd_matmul_exact(Vt.T, zt, Vt, zt)
        Gt_h[np.arange(len(tiny)), np.arange(len(tiny))] -= 1.0
        Gt_h, Gt_l = ddb.quick_two_sum(Gt_h, Gt_l)
        ct_h, ct_l = ddb.dd_matmul_exact(Vt, zt, Gt_h, Gt_l)
        Vt_h, Vt_l = ddb.dd_sub(Vt, zt, 0.5 * ct_h, 0.5 * ct_l)
        Vsh, Vsl = ddb.dd_matmul_exact(Vh[:, tiny], Vl[:, tiny], Vt_h, Vt_l)
        Vh[:, tiny] = Vsh; Vl[:, tiny] = Vsl
        Vh, Vl = ns_ortho(Vh, Vl)
        MVh, MVl = ddb.dd_matmul_exact(M_hi, M_lo, Vh, Vl)
        Ah, Al = ddb.dd_matmul_exact(Vh.T, Vl.T, MVh, MVl)
        Ah, Al = ddb.dd_add(Ah, Al, Ah.T, Al.T)
        Ah *= 0.5; Al *= 0.5

    # 3. Three Rayleigh-Schrodinger sweeps + exact 2x2 Jacobi on any remaining off-diagonal > 1e-24!
    for _ in range(3):
        d = np.diag(Ah)
        E = Ah.copy()
        np.fill_diagonal(E, 0.0)
        diff = d[None, :] - d[:, None]  # diff[k, l] = d_l - d_k
        scale_d = np.maximum(np.maximum(np.abs(d)[:, None], np.abs(d)[None, :]), 1e-30)
        safe = np.abs(diff) > 1e-6 * scale_d
        X = np.where(safe, E / np.where(safe, diff, 1.0), 0.0)
        X = 0.5 * (X - X.T)
        X = np.clip(X, -1e-5, 1e-5)
        np.fill_diagonal(X, 0.0)
        dVh, dVl = ddb.dd_matmul_exact(Vh, Vl, X, np.zeros_like(X))
        Vh, Vl = ddb.dd_add(Vh, Vl, dVh, dVl)
        Vh, Vl = ns_ortho(Vh, Vl)
        Vh, Vl = ns_ortho(Vh, Vl)
        MVh, MVl = ddb.dd_matmul_exact(M_hi, M_lo, Vh, Vl)
        Ah, Al = ddb.dd_matmul_exact(Vh.T, Vl.T, MVh, MVl)
        Ah, Al = ddb.dd_add(Ah, Al, Ah.T, Al.T)
        Ah *= 0.5; Al *= 0.5
        # Handle any remaining near-degenerate off-diagonal pair with exact 2x2 mpmath Givens rotation
        E_rem = np.abs(Ah)
        np.fill_diagonal(E_rem, 0.0)
        if np.max(E_rem) > 1e-24:
            pairs = np.argwhere(np.triu(E_rem > 1e-24, k=1))
            if 0 < len(pairs) <= 20:
                with mp.workdps(45):
                    for k, l in pairs:
                        akk = mp.mpf(float(Ah[k, k])) + mp.mpf(float(Al[k, k]))
                        all_ = mp.mpf(float(Ah[l, l])) + mp.mpf(float(Al[l, l]))
                        akl = mp.mpf(float(Ah[k, l])) + mp.mpf(float(Al[k, l]))
                        if abs(akl) <= mp.mpf("1e-25"):
                            continue
                        tau_j = (all_ - akk) / (2 * akl)
                        t_j = mp.sign(tau_j) / (abs(tau_j) + mp.sqrt(1 + tau_j * tau_j)) if tau_j != 0 else mp.mpf(1)
                        c_j = 1 / mp.sqrt(1 + t_j * t_j)
                        s_j = t_j * c_j
                        ch, cl = float(c_j), float(c_j - mp.mpf(float(c_j)))
                        sh, sl = float(s_j), float(s_j - mp.mpf(float(s_j)))
                        # Rotate columns k, l of V: v_k' = c v_k - s v_l, v_l' = s v_k + c v_l
                        vkh, vkl = Vh[:, k].copy(), Vl[:, k].copy()
                        vlh, vll = Vh[:, l].copy(), Vl[:, l].copy()
                        a1h, a1l = ddb.dd_mul(vkh, vkl, ch, cl)
                        a2h, a2l = ddb.dd_mul(vlh, vll, sh, sl)
                        Vh[:, k], Vl[:, k] = ddb.dd_sub(a1h, a1l, a2h, a2l)
                        b1h, b1l = ddb.dd_mul(vkh, vkl, sh, sl)
                        b2h, b2l = ddb.dd_mul(vlh, vll, ch, cl)
                        Vh[:, l], Vl[:, l] = ddb.dd_add(b1h, b1l, b2h, b2l)
                Vh, Vl = ns_ortho(Vh, Vl)
                MVh, MVl = ddb.dd_matmul_exact(M_hi, M_lo, Vh, Vl)
                Ah, Al = ddb.dd_matmul_exact(Vh.T, Vl.T, MVh, MVl)
                Ah, Al = ddb.dd_add(Ah, Al, Ah.T, Al.T)
                Ah *= 0.5; Al *= 0.5

    # Extract exact dyadic integers at scale 2^B with B = 104 (~31 digits)
    B = 104
    with mp.workdps(45):
        D_int = [mpf_round_scaled_int(mp.mpf(float(Ah[k, k])) + mp.mpf(float(Al[k, k])), B) for k in range(n)]
        Ur = [
            [mpf_round_scaled_int(mp.mpf(float(Vh[i, j])) + mp.mpf(float(Vl[i, j])), B) for j in range(n)]
            for i in range(n)
        ]
    return B, D_int, Ur


def certified_block_entropy_iv(M_iv, is_real: bool, polish_dps: int = 0, polish_dd: bool = False):
    """Rigorous interval enclosure of S_sub(M) = -sum_k lambda_k log_2 lambda_k (in bits)
    for a Hermitian PSD subnormalized block M_iv (entries in mpmath.iv), using
    Weyl's perturbation theorem with exact multi-limb integer matrix residuals.

    Returns (iv_entropy, eps_upper_float, delta_upper_float).
    """
    n = len(M_iv)
    if n == 0:
        return iv.mpf(0), 0.0, 0.0
    if n == 1:
        val = M_iv[0][0] if is_real else M_iv[0][0].real
        if not is_real and not (iv.mpf(0) in M_iv[0][0].imag):
            raise ArithmeticError("1x1 diagonal not real")
        return entropy_from_eig_intervals([val]), 0.0, 0.0

    # 1. Numerical eigen-decomposition of midpoint Hermitian matrix
    if is_real:
        M_mid = np.array([[float(M_iv[i][j].mid) for j in range(n)] for i in range(n)], dtype=np.float64)
        M_mid = 0.5 * (M_mid + M_mid.T)
    else:
        M_mid = np.array(
            [[complex(float(M_iv[i][j].real.mid), float(M_iv[i][j].imag.mid)) for j in range(n)] for i in range(n)],
            dtype=np.complex128,
        )
        M_mid = 0.5 * (M_mid + M_mid.conj().T)

    if polish_dd and is_real:
        B, D_int, Ur = polish_eigh_dd_real(M_iv)
        Ui = None
    elif polish_dps > 0:
        B = int(polish_dps * 3.322) + 16
        with mp.workdps(polish_dps + 10):
            if is_real:
                Mp = mp.matrix([[mp.mpf(M_iv[i][j].mid) for j in range(n)] for i in range(n)])
            else:
                Mp = mp.matrix([[mp.mpc(M_iv[i][j].real.mid, M_iv[i][j].imag.mid) for j in range(n)] for i in range(n)])
            E_mp, Q_mp = mp.eigh(Mp)
            D_int = [mpf_round_scaled_int(E_mp[k], B) for k in range(n)]
            if is_real:
                Ur = [[mpf_round_scaled_int(Q_mp[i, j], B) for j in range(n)] for i in range(n)]
                Ui = None
            else:
                Ur = [[mpf_round_scaled_int(Q_mp[i, j].real, B) for j in range(n)] for i in range(n)]
                Ui = [[mpf_round_scaled_int(Q_mp[i, j].imag, B) for j in range(n)] for i in range(n)]
    else:
        B = 64  # exact dyadic scale 2^-64 (~5.4e-20), finer than float64 eps (~2.2e-16)
        d_np, U_np = np.linalg.eigh(M_mid)
        with mp.workdps(max(iv.dps, 40)):
            D_int = [mpf_round_scaled_int(mp.mpf(float(x)), B) for x in d_np]
            if is_real:
                Ur = [[mpf_round_scaled_int(mp.mpf(float(U_np[i, j])), B) for j in range(n)] for i in range(n)]
                Ui = None
            else:
                Ur = [[mpf_round_scaled_int(mp.mpf(float(U_np[i, j].real)), B) for j in range(n)] for i in range(n)]
                Ui = [[mpf_round_scaled_int(mp.mpf(float(U_np[i, j].imag)), B) for j in range(n)] for i in range(n)]

    # 2. Decompose M_iv = 2^-B * M_int + E_M, bounding ||E_M||_F and ||M||_F rigorously in mpmath.iv
    scale_inv = iv.ldexp(iv.mpf(1), -B)
    e_sq = iv.mpf(0)
    m_sq = iv.mpf(0)
    with mp.workdps(max(iv.dps, 40)):
        if is_real:
            Mr = [[mpf_round_scaled_int(M_iv[i][j].mid, B) for j in range(n)] for i in range(n)]
            Mi = None
        else:
            Mr = [[mpf_round_scaled_int(M_iv[i][j].real.mid, B) for j in range(n)] for i in range(n)]
            Mi = [[mpf_round_scaled_int(M_iv[i][j].imag.mid, B) for j in range(n)] for i in range(n)]

    for i in range(n):
        for j in range(n):
            v = M_iv[i][j]
            if is_real:
                diff = v - iv.mpf(Mr[i][j]) * scale_inv
                e_sq += diff * diff
                m_sq += v * v
            else:
                dr = v.real - iv.mpf(Mr[i][j]) * scale_inv
                di = v.imag - iv.mpf(Mi[i][j]) * scale_inv
                e_sq += dr * dr + di * di
                m_sq += v.real * v.real + v.imag * v.imag

    em_frob_up = iv.mpf(iv.sqrt(e_sq).b)
    m_frob_up = iv.mpf(iv.sqrt(m_sq).b)

    # 3. Exact integer computation of delta = ||U^H U - I||_F (scaled by 2^(2B))
    one_2B = 1 << (2 * B)
    UrT = [[Ur[j][i] for j in range(n)] for i in range(n)]
    if is_real:
        G_re = exact_int_matmul(UrT, Ur)
        delta_sq_int = 0
        for i in range(n):
            for j in range(n):
                v = G_re[i][j] - (one_2B if i == j else 0)
                delta_sq_int += v * v
    else:
        UiT = [[Ui[j][i] for j in range(n)] for i in range(n)]
        # U^H U = (Ur^T - i Ui^T)(Ur + i Ui) = (Ur^T Ur + Ui^T Ui) + i (Ur^T Ui - Ui^T Ur)
        G_rr = exact_int_matmul(UrT, Ur)
        G_ii = exact_int_matmul(UiT, Ui)
        G_ri = exact_int_matmul(UrT, Ui)
        G_ir = exact_int_matmul(UiT, Ur)
        delta_sq_int = 0
        for i in range(n):
            for j in range(n):
                vr = G_rr[i][j] + G_ii[i][j] - (one_2B if i == j else 0)
                vi = G_ri[i][j] - G_ir[i][j]
                delta_sq_int += vr * vr + vi * vi

    delta_iv = iv.sqrt(iv.mpf(delta_sq_int)) * iv.ldexp(iv.mpf(1), -2 * B)
    delta_up = iv.mpf(delta_iv.b)
    if not (delta_up < iv.mpf(1)):
        raise ArithmeticError(f"approximate eigenvectors not nearly unitary: delta <= {float(delta_up.b)}")

    # 4. Exact integer computation of ||M_0 U - U D||_F (scaled by 2^(2B))
    if is_real:
        MU_re = exact_int_matmul(Mr, Ur)
        res_sq_int = 0
        for i in range(n):
            for j in range(n):
                v = MU_re[i][j] - Ur[i][j] * D_int[j]
                res_sq_int += v * v
    else:
        MU_rr = exact_int_matmul(Mr, Ur)
        MU_ii = exact_int_matmul(Mi, Ui)
        MU_ri = exact_int_matmul(Mr, Ui)
        MU_ir = exact_int_matmul(Mi, Ur)
        res_sq_int = 0
        for i in range(n):
            for j in range(n):
                vr = (MU_rr[i][j] - MU_ii[i][j]) - Ur[i][j] * D_int[j]
                vi = (MU_ri[i][j] + MU_ir[i][j]) - Ui[i][j] * D_int[j]
                res_sq_int += vr * vr + vi * vi

    res0_up = iv.mpf((iv.sqrt(iv.mpf(res_sq_int)) * iv.ldexp(iv.mpf(1), -2 * B)).b)

    # 5. Rigorous Weyl perturbation radius:
    #    ||M U - U D||_F <= res0_up + ||E_M||_F * ||U||_op
    #    ||M - V D V^H||_op <= ||M U - U D||_F * ||U||_op + ||M||_F * delta + ||U - V||_op * (||U||_op + 1) * ||D||_op
    u_op_up = iv.sqrt(iv.mpf(1) + delta_up)
    uv_up = delta_up / (iv.mpf(1) + iv.sqrt(iv.mpf(1) - delta_up))
    d_exact = [iv.mpf(x) * scale_inv for x in D_int]
    d_op_up = iv.mpf(max(abs(x).b for x in d_exact))

    res_total_up = res0_up + em_frob_up * u_op_up
    eps_iv = res_total_up * u_op_up + m_frob_up * delta_up + uv_up * (u_op_up + iv.mpf(1)) * d_op_up
    eps_up = iv.mpf(eps_iv.b)

    eig_intervals = [iv.mpf([(x - eps_up).a, (x + eps_up).b]) for x in d_exact]
    return entropy_from_eig_intervals(eig_intervals), float(eps_up.b), float(delta_up.b)


def entropy_from_eig_intervals(eig_intervals):
    """Given a list of iv.mpf intervals containing the true eigenvalues of a PSD
    subnormalized matrix (all true eigenvalues in [0, 1]), return a rigorous
    iv.mpf enclosure of -sum_k lambda_k log_2(lambda_k)."""
    ln2 = iv.log(iv.mpf(2))
    inv_e = iv.exp(iv.mpf(-1))
    peak = inv_e / ln2  # max of eta(x) on [0, 1]

    def eta_iv(x_mpf):
        # x_mpf is a non-negative point mpf
        if x_mpf <= 0:
            return iv.mpf(0)
        x = iv.mpf(x_mpf)
        return -x * iv.log(x) / ln2

    total_lo = iv.mpf(0)
    total_hi = iv.mpf(0)
    for ev in eig_intervals:
        lo = ev.a if ev.a > 0 else mp.mpf(0)
        hi = ev.b if ev.b < 1 else mp.mpf(1)
        if lo > hi:
            raise ArithmeticError(f"eigenvalue enclosure [{ev.a}, {ev.b}] misses [0, 1]")
        left = eta_iv(lo)
        right = eta_iv(hi)
        # Concave on [0, 1]: min attained at endpoints
        total_lo += iv.mpf(min(left.a, right.a))
        # Max attained at endpoints unless inv_e in [lo, hi]
        if lo > inv_e.b or hi < inv_e.a:
            total_hi += iv.mpf(max(left.b, right.b))
        else:
            total_hi += iv.mpf(peak.b)
    return iv.mpf([total_lo.a, total_hi.b])


def verify_certificate(path: Path, channel: str, dps: int, polish_dps: int, polish_dd: bool = False):
    t0 = time.time()
    iv.dps = dps
    cert = json.loads(path.read_text())
    p_num, p_den = cert["p"]
    levels = cert["output_levels"]
    if levels < 1:
        raise ValueError("output_levels must be >= 1")
    tau_frac, inv_g_frac = channel_params(channel, p_num, p_den)

    data = compute_blocks_iv(tau_frac, inv_g_frac, cert["amplitudes"], levels)
    t_build = time.time() - t0

    rank = data["rank"]
    is_real = data["is_real"]
    mod_m = data["mod_m"]
    residues = data["residues"]

    # Trace checks
    tr_rb_ret = iv.mpf(0)
    for i in range(rank):
        entries = data["rb_blocks"][(i, i)]
        for r in range(levels):
            v = entries.get((r, r), iv.mpf(0))
            tr_rb_ret += v if is_real else v.real
    tr_r_tail = sum((data["r_tail"][i][i] if is_real else data["r_tail"][i][i].real) for i in range(rank))
    tr_rb = tr_rb_ret + tr_r_tail
    if not (iv.mpf(1) in tr_rb):
        raise ArithmeticError(f"RB trace {tr_rb} does not contain 1")

    tr_b_ret = iv.mpf(0)
    for r in range(levels):
        v = data["b_entries"].get((r, r), iv.mpf(0))
        tr_b_ret += v if is_real else v.real
    tr_b = tr_b_ret + data["b_tail"]
    if not (iv.mpf(1) in tr_b):
        raise ArithmeticError(f"B trace {tr_b} does not contain 1")

    # Partition into exact independent blocks if mod_m > 1
    if mod_m > 1:
        b_groups = [[r for r in range(levels) if r % mod_m == q] for q in range(mod_m)]
        rb_groups = [
            [(i, r) for i in range(rank) for r in range(levels) if (r - residues[i]) % mod_m == q]
            for q in range(mod_m)
        ]
        # Verify zero entries outside blocks (sanity check)
        b_group_of = {r: r % mod_m for r in range(levels)}
        for (r, c), val in data["b_entries"].items():
            if b_group_of[r] != b_group_of[c]:
                raise AssertionError("non-block entry in B!")
        for (i, j), entries in data["rb_blocks"].items():
            for (r, c), val in entries.items():
                if (r - residues[i]) % mod_m != (c - residues[j]) % mod_m:
                    raise AssertionError("non-block entry in RB!")
    else:
        b_groups = [list(range(levels))]
        rb_groups = [[(i, r) for i in range(rank) for r in range(levels)]]

    max_eps = 0.0
    max_delta = 0.0

    s_b_ret = iv.mpf(0)
    for grp in b_groups:
        M_b = extract_dense_submatrix_b(data, grp)
        sb, eps, delta = certified_block_entropy_iv(M_b, is_real, polish_dps=polish_dps, polish_dd=polish_dd)
        s_b_ret += sb
        max_eps = max(max_eps, eps)
        max_delta = max(max_delta, delta)

    s_rb_ret = iv.mpf(0)
    for grp in rb_groups:
        M_rb = extract_dense_submatrix_rb(data, grp)
        srb, eps, delta = certified_block_entropy_iv(M_rb, is_real, polish_dps=polish_dps, polish_dd=polish_dd)
        s_rb_ret += srb
        max_eps = max(max_eps, eps)
        max_delta = max(max_delta, delta)

    s_b_tail = entropy_from_eig_intervals([data["b_tail"]])
    s_r_tail, eps_t, delta_t = certified_block_entropy_iv(data["r_tail"], is_real, polish_dps=polish_dps, polish_dd=polish_dd)
    max_eps = max(max_eps, eps_t)
    max_delta = max(max_delta, delta_t)

    ic = (s_b_ret + s_b_tail) - (s_rb_ret + s_r_tail)
    elapsed = time.time() - t0

    print(f"Certificate: {path}")
    print(f"Channel: {channel}, p = {p_num}/{p_den} = {p_num/p_den:.10f}, rank = {rank}, "
          f"input_levels = {len(cert['amplitudes'][0])}, output_levels = {levels}")
    print(f"Exact symmetry detected: is_real={is_real}, mod_m={mod_m}, residues={residues}")
    print(f"mpmath.iv dps = {dps}, polish_dps = {polish_dps}, build = {t_build:.2f}s, total = {elapsed:.2f}s")
    print(f"Max Weyl eps <= {max_eps:.3e}, max orthogonality delta <= {max_delta:.3e}")
    print(f"Erasure probability: [{mp.nstr(mp.mpf(data['b_tail'].a), 14)}, {mp.nstr(mp.mpf(data['b_tail'].b), 14)}]")
    print(f"I_c (bits) in [{mp.nstr(mp.mpf(ic.a), 18)}, {mp.nstr(mp.mpf(ic.b), 18)}]")
    print(f"Enclosure width: {mp.nstr(mp.mpf(ic.delta), 6)}")
    if ic.a > 0:
        print("CERTIFIED POSITIVE")
    else:
        raise ArithmeticError(f"strict positivity NOT certified: lower bound {ic.a}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--channel", choices=["twopauli", "depol"], default="twopauli")
    parser.add_argument("--dps", type=int, default=45)
    parser.add_argument("--polish-dps", type=int, default=0,
                        help="If >0, use mpmath.mp.eigh at this dps instead of float64 eigh")
    parser.add_argument("--polish-dd", action="store_true",
                        help="Use fast ~28-digit double-double eigenvector polishing for real blocks")
    args = parser.parse_args()
    verify_certificate(args.certificate, args.channel, args.dps, args.polish_dps, polish_dd=args.polish_dd)
