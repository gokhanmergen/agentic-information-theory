#!/usr/bin/env python3
"""
Verification script for the disproof of uniform bounded-letter regularization
of quantum capacity at fixed dimension (d1, d2) = (2, 2).

Channel family (qubit-to-qubit, d1 = d2 = 2):
    N_delta = Z_p o X_q,   p = 1/2 - delta,   q = c * delta^2   (c = 1/20)

Verifies:
  1. Exact repetition-code coherent information formula vs full matrix computation.
  2. Non-asymptotic lower bound Q(N_delta) >= delta^2 / 9 for all delta in (0, 1/4].
  3. Lemma 1 (SSA + Z-pinching decomposition).
  4. Lemma 2 (3-line dephasing capacity bound I_c(sigma, Z_p^{otimes k}) <= k(1-h2(p)) <= 4 k delta^2).
  5. Lemma 3 (Gram-matrix identity and block-pinching split into Terms 1, 2, 3).
  6. Lemma 4 (Quantum JS vs Jeffreys inequality and quadratic dephasing contraction + Term 3 bound).
  7. Lemma 5 (Integral 3rd-order Taylor bound for Tr(M ln M) and Term 1 bound).
  8. Explicit separation Q^{(k)}(N_{delta_k}) / k < Q(N_{delta_k}) for k = 1, 2, 3, 5, 10.
"""

import math
import numpy as np

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)


def h2(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -x * math.log2(x) - (1.0 - x) * math.log2(1.0 - x)


def vn_entropy(M: np.ndarray) -> float:
    eigs = np.linalg.eigvalsh(0.5 * (M + M.conj().T))
    eigs = eigs[eigs > 1e-16]
    return float(-np.sum(eigs * np.log2(eigs)))


def rel_entropy_nats(A: np.ndarray, B: np.ndarray) -> float:
    ea, Ua = np.linalg.eigh(0.5 * (A + A.conj().T))
    eb, Ub = np.linalg.eigh(0.5 * (B + B.conj().T))
    ea = np.maximum(ea, 0.0)
    eb = np.maximum(eb, 1e-300)
    t1 = float(np.sum(ea[ea > 1e-16] * np.log(ea[ea > 1e-16])))
    M = np.abs(Ua.conj().T @ Ub) ** 2
    t2 = float(np.sum((ea[:, None] * M) * np.log(eb[None, :])))
    return t1 - t2


def pauli_kraus_tilde(p: float, q: float):
    w = np.sqrt([(1.0 - p) * (1.0 - q), p * (1.0 - q), (1.0 - p) * q, p * q])
    return [w[0] * I2, w[1] * Z, w[2] * X, w[3] * Y]


def tensor_kraus(Ks, m: int):
    res = [np.array([[1.0 + 0j]])]
    for _ in range(m):
        res = [np.kron(a, b) for a in res for b in Ks]
    return res


def exact_ic_matrix(rho: np.ndarray, Ks) -> float:
    rhoB = sum(K @ rho @ K.conj().T for K in Ks)
    eigs, U = np.linalg.eigh(0.5 * (rho + rho.conj().T))
    eigs = np.maximum(eigs, 0.0)
    sq = U @ np.diag(np.sqrt(eigs))
    C = np.array([(K @ sq).ravel() for K in Ks])
    G = C @ C.conj().T if C.shape[0] <= C.shape[1] else C.conj().T @ C
    return vn_entropy(rhoB) - vn_entropy(G)


def rep_code_formula(m: int, p: float, q: float) -> float:
    # Exact I_c(rho_{rep, m}, (Z_p o X_q)^{otimes m}) = S(B) - m*h2(p) - h2(q_m)
    # Use log-space for large m to avoid underflow.
    SB = 0.0
    log_p = math.log(p)
    log_1mp = math.log(1.0 - p)
    log_fact = [0.0] * (m + 1)
    for i in range(1, m + 1):
        log_fact[i] = log_fact[i - 1] + math.log(i)
    for w in range(m + 1):
        log_comb = log_fact[m] - log_fact[w] - log_fact[m - w]
        a = w * log_p + (m - w) * log_1mp
        b = (m - w) * log_p + w * log_1mp
        mx = max(a, b)
        log_pb = mx + math.log(0.5 * (math.exp(a - mx) + math.exp(b - mx)))
        prob_w = math.exp(log_comb + log_pb)
        if prob_w > 0.0:
            SB -= prob_w * (log_pb / math.log(2.0))
    qm = 0.5 * (1.0 - (1.0 - 2.0 * q) ** m)
    return SB - m * h2(p) - h2(qm)


def apply_Zp_RB(M: np.ndarray, p: float, k: int) -> np.ndarray:
    D = 2 ** k
    res = M.reshape(D, D, D, D)
    xs = np.arange(D)
    dh = np.array([[bin(int(i ^ j)).count("1") for j in xs] for i in xs])
    fac = (1.0 - 2.0 * p) ** dh
    return (res * fac[None, :, None, :]).reshape(D * D, D * D)


def apply_Xq_RB(M: np.ndarray, q: float, k: int) -> np.ndarray:
    D = 2 ** k
    M4 = M.reshape(D, D, D, D)
    out = np.zeros_like(M4)
    for e in range(D):
        wt = bin(e).count("1")
        prob = (q ** wt) * ((1.0 - q) ** (k - wt))
        perm = np.arange(D) ^ e
        out += prob * M4[:, perm, :, :][:, :, :, perm]
    return out.reshape(D * D, D * D)


def apply_PZ_RB(M: np.ndarray, k: int) -> np.ndarray:
    D = 2 ** k
    M4 = M.reshape(D, D, D, D)
    out = np.zeros_like(M4)
    for x in range(D):
        out[:, x, :, x] = M4[:, x, :, x]
    return out.reshape(D * D, D * D)


def ptrace_R(M: np.ndarray, k: int) -> np.ndarray:
    D = 2 ** k
    return np.einsum("ijik->jk", M.reshape(D, D, D, D))


def hamming_kernel(delta: float, k: int) -> np.ndarray:
    D = 2 ** k
    xs = np.arange(D)
    dh = np.array([[bin(int(i ^ j)).count("1") for j in xs] for i in xs])
    return (2.0 * delta) ** dh


def check_part1_lower_bound():
    print("[1] Verifying exact repetition-code formula against full matrix calculation...")
    p, q = 0.35, 0.03
    plus = np.array([1.0, 1.0], dtype=complex) / math.sqrt(2.0)
    minus = np.array([1.0, -1.0], dtype=complex) / math.sqrt(2.0)
    for m in [1, 2, 3, 4]:
        vp, vm = plus, minus
        for _ in range(m - 1):
            vp = np.kron(vp, plus)
            vm = np.kron(vm, minus)
        rho = 0.5 * np.outer(vp, vp.conj()) + 0.5 * np.outer(vm, vm.conj())
        Ks = tensor_kraus(pauli_kraus_tilde(p, q), m)
        ic_mat = exact_ic_matrix(rho, Ks)
        ic_form = rep_code_formula(m, p, q)
        err = abs(ic_mat - ic_form)
        print(f"    m={m}: matrix={ic_mat:+.12f}, formula={ic_form:+.12f}, diff={err:.2e}")
        assert err < 1e-12, f"Mismatch at m={m}: {err}"

    print("[2] Verifying non-asymptotic lower bound Q(N_delta) >= delta^2 / 9 (c = 1/20)...")
    # Analytic constants check:
    assert math.exp(-4.0) < 0.0184
    assert h2(0.0184) < 0.133
    assert h2(0.11) < 0.500
    assert 1.0 - h2(math.exp(-4.0)) - h2(0.10 + 0.0625 / 20.0) > 1.0 / 3.0

    c = 0.05
    for delta in [0.25, 0.2, 0.1, 0.05, 0.02, 0.01]:
        m = math.ceil(2.0 / (delta * delta))
        p = 0.5 - delta
        q = c * delta * delta
        ic_m = rep_code_formula(m, p, q)
        rate = ic_m / m
        lb = (delta * delta) / 9.0
        print(f"    delta={delta:5.2f}, m={m:6d}: I_c^(m)={ic_m:.5f} (>1/3), rate/delta^2={rate/(delta**2):.5f} (>1/9={1/9:.5f})")
        assert ic_m > 1.0 / 3.0, f"Lower bound 1/3 failed at delta={delta}"
        assert rate > lb, f"Rate lower bound failed at delta={delta}"


def check_lemmas_1_to_5():
    print("[3] Verifying Lemmas 1, 2, 3, 4 (Term 3) on random & adversarial states (k=1,2)...")
    rng = np.random.default_rng(2026)
    c = 0.05
    for k in [1, 2]:
        D = 2 ** k
        max_l1_viol = -1e9
        max_l2_viol = -1e9
        max_gram_err = 0.0
        max_split_viol = -1e9
        max_t3_viol = -1e9
        for trial in range(150):
            psi = rng.normal(size=D * D) + 1j * rng.normal(size=D * D)
            if trial % 3 == 0:
                # Skewed weights near a subset
                psi = psi.reshape(D, D)
                psi[:, 0] *= 10.0 ** rng.uniform(1.0, 3.0)
                psi = psi.ravel()
            psi /= np.linalg.norm(psi)
            pure = np.outer(psi, psi.conj())
            delta = 10.0 ** rng.uniform(-3.0, -1.6)  # <= 0.025 < 1/(10*k)
            p = 0.5 - delta
            q = c * delta * delta

            mu = apply_Xq_RB(pure, q, k)
            sig = ptrace_R(mu, k)
            tw = apply_Zp_RB(mu, p, k)
            twB = ptrace_R(tw, k)
            ic_tilde = vn_entropy(twB) - vn_entropy(tw)

            pz_mu = apply_PZ_RB(mu, k)
            pz_sig = ptrace_R(pz_mu, k)
            loss = vn_entropy(pz_mu) - vn_entropy(pz_sig)

            K = hamming_kernel(delta, k)
            diag = np.maximum(np.real(np.diag(sig)), 0.0)
            sq = np.sqrt(diag)
            MB = sig * K
            ME = np.outer(sq, sq) * K
            ic_Zp_gram = vn_entropy(MB) - vn_entropy(ME)

            # Direct purification check of I_c(sig, Z_p^{\otimes k})
            evals, U = np.linalg.eigh(0.5 * (sig + sig.conj().T))
            evals = np.maximum(evals, 0.0)
            Psi = (U * np.sqrt(evals)[None, :]).T.ravel()
            w_sig = apply_Zp_RB(np.outer(Psi, Psi.conj()), p, k)
            ic_Zp_direct = vn_entropy(ptrace_R(w_sig, k)) - vn_entropy(w_sig)
            max_gram_err = max(max_gram_err, abs(ic_Zp_gram - ic_Zp_direct))

            # Lemma 1: ic_tilde <= ic_Zp_gram - loss
            max_l1_viol = max(max_l1_viol, ic_tilde - (ic_Zp_gram - loss))
            # Lemma 2: ic_Zp_gram <= k*(1 - h2(p)) <= 4*k*delta^2
            max_l2_viol = max(max_l2_viol, ic_Zp_gram - k * (1.0 - h2(p)))
            assert k * (1.0 - h2(p)) <= 4.0 * k * delta * delta + 1e-15

            # Lemma 3 & 4 for a non-trivial subset S
            S = [i for i in range(D) if rng.random() < 0.5]
            if len(S) == 0 or len(S) == D:
                S = [0]
            Sc = [i for i in range(D) if i not in S]
            w_S = float(sum(diag[i] for i in Sc))
            sigS = sig[np.ix_(S, S)] / (1.0 - w_S)
            sigSc = sig[np.ix_(Sc, Sc)] / w_S
            KS = K[np.ix_(S, S)]
            KSc = K[np.ix_(Sc, Sc)]
            sqS = np.sqrt(np.maximum(np.real(np.diag(sigS)), 0.0))
            sqSc = np.sqrt(np.maximum(np.real(np.diag(sigSc)), 0.0))
            t1 = (1.0 - w_S) * (vn_entropy(sigS * KS) - vn_entropy(np.outer(sqS, sqS) * KS))
            t2 = w_S * (vn_entropy(sigSc * KSc) - vn_entropy(np.outer(sqSc, sqSc) * KSc))
            BME = np.zeros_like(ME)
            for a in S:
                for b in S:
                    BME[a, b] = ME[a, b]
            for a in Sc:
                for b in Sc:
                    BME[a, b] = ME[a, b]
            t3 = vn_entropy(BME) - vn_entropy(ME)
            max_split_viol = max(max_split_viol, ic_Zp_gram - (t1 + t2 + t3))
            eta = (1.0 + 2.0 * delta) ** k - 1.0
            s_val = (4.0 / 3.0) * eta
            max_t3_viol = max(max_t3_viol, t3 - (s_val ** 2) * h2(w_S))

        print(f"    k={k}: L1_viol={max_l1_viol:+.2e}, L2_viol={max_l2_viol:+.2e}, "
              f"Gram_err={max_gram_err:.2e}, Split_viol={max_split_viol:+.2e}, T3_viol={max_t3_viol:+.2e}")
        assert max_l1_viol < 1e-11
        assert max_l2_viol < 1e-11
        assert max_gram_err < 1e-11
        assert max_split_viol < 1e-11
        assert max_t3_viol < 1e-11

    print("[4] Verifying Lemma 4 (JS <= (1/8)(D(A||B)+D(B||A)) and contraction D_s <= s^2 D_1)...")
    max_js_ratio = 0.0
    max_contr_ratio = 0.0
    for _ in range(300):
        d1 = int(rng.integers(1, 5))
        d2 = int(rng.integers(1, 5))
        D = d1 + d2
        U = np.diag([1.0] * d1 + [-1.0] * d2)
        A_raw = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
        B_raw = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
        A = A_raw @ A_raw.conj().T
        A = 0.99 * A / np.trace(A).real + 0.01 * np.eye(D) / D
        B = B_raw @ B_raw.conj().T
        B = 0.99 * B / np.trace(B).real + 0.01 * np.eye(D) / D
        M = 0.5 * (A + B)
        js = 0.5 * (rel_entropy_nats(A, M) + rel_entropy_nats(B, M))
        jeff = rel_entropy_nats(A, B) + rel_entropy_nats(B, A)
        if jeff > 1e-12:
            max_js_ratio = max(max_js_ratio, js / jeff)
        # Dephasing contraction on A
        BA = 0.5 * (A + U @ A @ U)
        d1_val = rel_entropy_nats(A, BA)
        if d1_val > 1e-12:
            s = float(rng.uniform(0.01, 0.95))
            DsA = 0.5 * (1.0 + s) * A + 0.5 * (1.0 - s) * (U @ A @ U)
            ds_val = rel_entropy_nats(DsA, BA)
            max_contr_ratio = max(max_contr_ratio, ds_val / (s * s * d1_val))
    print(f"    max JS/(D(A||B)+D(B||A)) = {max_js_ratio:.6f} (<= 0.125)")
    print(f"    max D(D_s(A)||B(A)) / (s^2 D(A||B(A))) = {max_contr_ratio:.6f} (<= 1.0)")
    assert max_js_ratio <= 0.125 + 1e-9
    assert max_contr_ratio <= 1.0 + 1e-9

    print("[5] Verifying Lemma 5 (3rd-order Taylor bound on Tr(M ln M))...")
    max_t5_ratio = 0.0
    for _ in range(200):
        d = int(rng.integers(2, 6))
        pvec = rng.uniform(0.2, 1.0, size=d)
        pvec /= np.sum(pvec)
        m0 = float(np.min(pvec))
        Dmat = np.diag(pvec.astype(complex))
        H = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
        H = 0.5 * (H + H.conj().T)
        np.fill_diagonal(H, 0.0)
        normH = float(np.linalg.norm(H, 2))
        scale = rng.uniform(0.01, 0.45) * m0 / max(normH, 1e-12)
        H *= scale
        normH = float(np.linalg.norm(H, 2))
        def phi(Xmat):
            ev = np.linalg.eigvalsh(0.5 * (Xmat + Xmat.conj().T))
            ev = ev[ev > 1e-16]
            return float(np.sum(ev * np.log(ev)))
        # Exact second derivative at 0:
        d2 = 0.0
        for i in range(d):
            for j in range(d):
                if i != j:
                    if abs(pvec[i] - pvec[j]) < 1e-12:
                        dd = 1.0 / pvec[i]
                    else:
                        dd = (math.log(pvec[i]) - math.log(pvec[j])) / (pvec[i] - pvec[j])
                    d2 += (abs(H[i, j]) ** 2) * dd
        rem = abs(phi(Dmat + H) - phi(Dmat) - 0.5 * d2)
        bound = (2.0 * d / (3.0 * m0 * m0)) * (normH ** 3)
        max_t5_ratio = max(max_t5_ratio, rem / bound)
    print(f"    max |Taylor remainder| / (2d/(3 m0^2) ||H||^3) = {max_t5_ratio:.6f} (<= 1.0)")
    assert max_t5_ratio <= 1.0 + 1e-9


def check_explicit_separation():
    print("[6] Verifying explicit constructive upper bound < 1/9 for k = 1, 2, 3, 5, 10...")
    c = 0.05
    ln2 = math.log(2.0)
    for k in [1, 2, 3, 5, 10]:
        # Choose eps so that Term 2 + Term 3 <= 1/20
        # Term 2 = 4*k*2^k*eps, Term 3 = 29*k^2*h2(2^k*eps)
        eps = 1.0 / (2 ** k * 10000.0 * (k ** 3))
        while 4.0 * k * (2 ** k) * eps + 29.0 * (k ** 2) * h2((2 ** k) * eps) > 0.05:
            eps *= 0.5
        t23 = 4.0 * k * (2 ** k) * eps + 29.0 * (k ** 2) * h2((2 ** k) * eps)

        # Now pick log10(1/delta) large enough that all hypotheses hold and Term 1 <= 0.05:
        # Hypotheses: 4*k*delta <= eps/2, k*c*delta^2 <= eps/4, delta <= 1/4, 2*k*delta <= 1/2
        # Term 1 / delta^2 <=
        #   32*k / (3*c*ln2*eps*log2(eps/(k*c*delta^2)))
        #   + (8*k^2*2^k*c + 8)/(ln2*eps) * delta^2
        #   + 256*2^k*k^3 / (3*ln2*eps^2) * delta
        A_log = 32.0 * k / (3.0 * c * ln2 * eps)
        req_log2_inv_d2 = A_log / 0.04 + math.log2(k * c / eps) + 10.0
        C_lin = 256.0 * (2 ** k) * (k ** 3) / (3.0 * ln2 * eps * eps)
        req_log2_inv_d = max(
            0.5 * req_log2_inv_d2,
            math.log2(C_lin / 0.005),
            math.log2(8.0 * k / eps),
            10.0,
        )
        L = math.ceil(req_log2_inv_d)
        log2_eps_over_kc_d2 = math.log2(eps / (k * c)) + 2.0 * L
        term1_d1 = A_log / log2_eps_over_kc_d2
        term1_ho_upper = 0.005 + ((8.0 * k * k * (2 ** k) * c + 8.0) / (ln2 * eps)) * (2.0 ** (-min(2 * L, 1000)))
        total_ub = t23 + term1_d1 + term1_ho_upper
        print(f"    k={k:2d}: eps={eps:.2e}, delta=2^(-{L}) -> "
              f"Q^(k)/delta^2 <= {total_ub:.5f} < 1/9 = {1/9:.5f} <= Q/delta^2")
        assert total_ub < 1.0 / 9.0, f"Bound did not separate at k={k}"


if __name__ == "__main__":
    check_part1_lower_bound()
    check_lemmas_1_to_5()
    check_explicit_separation()
    print("\nALL CHECKS PASSED WITH ZERO VIOLATIONS.")
