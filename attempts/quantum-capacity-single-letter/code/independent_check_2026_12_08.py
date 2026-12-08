#!/usr/bin/env python3
"""Independent re-implementation (claude-opus-5-5, 2026-12-08) of the key inequalities in
attempts/quantum-capacity-single-letter/2026-12-06-gemini-4-neon-no-fixed-dim-horizon.md.

Written from the attempt text only (verify_disproof.py was not reused).  Checks:
  A. Claim 2:  I_c(rho, (Z_p X_q)^{(x)k}) <= I_c(X_q^{(x)k} rho, Z_p^{(x)k}) - sum_x Q(x) S(tau_x)
               (k = 1, 2; random mixed inputs, random purification dimension).
  B. Claim 3:  JS(A,B) <= (D(A||B)+D(B||A))/8   and
               D(D_s(rho)||B(rho)) <= s^2 D(rho||B(rho)) for random involutions U.
  C. Step 4.1: Gram identity I_c(tau, Z_p^{(x)k}) = S(tau o K) - S(sqrt r sqrt r^T o K).
  D. Step 4.3/4.4: I_c(sigma,Z^k) <= Term1 + Term2 + Term3, rho_+ >= 0, M_E = D_s(rho_+),
               Term3 <= s^2 h2(w).
  E. Corollary 1 arithmetic (this attempt): with eps_k = 2^{-k-17} k^{-3} and
               log2(1/delta_k) = k^4 2^{k+32}, the Claim-4 right-hand side is <= 1/18,
               evaluated in log space for k = 1..60.
Exact parameters: numpy seed 20261208; trial counts below.  Run: python3 independent_check_2026_12_08.py
"""
import math
import numpy as np

rng = np.random.default_rng(20261208)
I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
LN2 = math.log(2)


def S(M):
    e = np.linalg.eigvalsh((M + M.conj().T) / 2)
    e = e[e > 1e-15]
    return float(-np.sum(e * np.log2(e)))


def logm_h(M):
    e, U = np.linalg.eigh((M + M.conj().T) / 2)
    e = np.maximum(e, 1e-300)
    return (U * np.log(e)) @ U.conj().T


def D(A, B):  # nats
    return float(np.real(np.trace(A @ (logm_h(A) - logm_h(B)))))


def h2(x):
    return 0.0 if x <= 0 or x >= 1 else -x * math.log2(x) - (1 - x) * math.log2(1 - x)


def kraus_power(K, k):
    out = [np.eye(1, dtype=complex)]
    for _ in range(k):
        out = [np.kron(a, b) for a in out for b in K]
    return out


def apply_RA(Ks, psi, dR, dA):
    """psi: vector on R (x) A; channel on A.  Returns rho_RB."""
    P = np.outer(psi, psi.conj())
    out = 0
    for K in Ks:
        KK = np.kron(np.eye(dR), K)
        out = out + KK @ P @ KK.conj().T
    return out


def coh_info(Ks, psi, dR, dA):
    rRB = apply_RA(Ks, psi, dR, dA)
    dB = Ks[0].shape[0]
    rB = np.trace(rRB.reshape(dR, dB, dR, dB), axis1=0, axis2=2)
    return S(rB) - S(rRB)


def rand_state_vec(d):
    v = rng.normal(size=d) + 1j * rng.normal(size=d)
    return v / np.linalg.norm(v)


def skewed_vec(dR, dA):
    # boundary-skewed: random amplitudes with heavy-tailed magnitudes, near-pure / near-rank-deficient
    v = (rng.normal(size=dR * dA) + 1j * rng.normal(size=dR * dA)) * np.exp(3 * rng.normal(size=dR * dA))
    return v / np.linalg.norm(v)


fails = []

# ---------------- A. Claim 2 ----------------
ntA = 0
for k in (1, 2):
    dA = 2 ** k
    for t in range(150):
        p = rng.uniform(0.05, 0.5)
        q = rng.uniform(0.0005, 0.3)
        dR = int(rng.integers(1, dA + 1))
        psi = rand_state_vec(dR * dA) if t % 2 else skewed_vec(dR, dA)
        Kz = [math.sqrt(1 - p) * I2, math.sqrt(p) * Z]
        Kx = [math.sqrt(1 - q) * I2, math.sqrt(q) * X]
        Kfull = kraus_power([a @ b for a in Kz for b in Kx], k)
        lhs = coh_info(Kfull, psi, dR, dA)
        # mu_{RA} = (id x X_q^k)(psi); sigma = Tr_R mu.  Purify sigma on R E_X via Stinespring of X_q^k.
        KxK = kraus_power(Kx, k)
        Psi = np.concatenate([np.kron(np.eye(dR), Kk) @ psi for Kk in KxK])  # order (E,R,A)
        dE = len(KxK)
        ic_sigma = coh_info(kraus_power(Kz, k), Psi, dE * dR, dA)
        mu = apply_RA(KxK, psi, dR, dA).reshape(dR, dA, dR, dA)
        L = 0.0
        for x in range(dA):
            blk = mu[:, x, :, x]
            Qx = float(np.real(np.trace(blk)))
            if Qx > 1e-14:
                L += Qx * S(blk / Qx)
        rhs = ic_sigma - L
        ntA += 1
        if lhs > rhs + 1e-9:
            fails.append(('Claim2', k, p, q, lhs, rhs))

# ---------------- B. Claim 3 ----------------
def rand_dm(d, rank=None):
    r = rank or d
    G = rng.normal(size=(d, r)) + 1j * rng.normal(size=(d, r))
    G = G * np.exp(2 * rng.normal(size=r))
    M = G @ G.conj().T
    return M / np.trace(M).real


maxjs = 0.0
maxct = 0.0
for t in range(300):
    d = int(rng.integers(2, 6))
    A = rand_dm(d)
    B = rand_dm(d) if t % 3 else (0.9 * A + 0.1 * rand_dm(d))
    Mid = (A + B) / 2
    js = 0.5 * (D(A, Mid) + D(B, Mid))
    J = D(A, B) + D(B, A)
    maxjs = max(maxjs, js / J)
    if js > J / 8 + 1e-12:
        fails.append(('JS', js, J))
    # random involution U = 2P - I with P a random projector
    m = int(rng.integers(1, d))
    W, _ = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))
    P = W[:, :m] @ W[:, :m].conj().T
    U = 2 * P - np.eye(d)
    rho = rand_dm(d, rank=int(rng.integers(1, d + 1)))
    rho = 0.999999 * rho + 1e-6 * np.eye(d) / d
    Bp = (rho + U @ rho @ U) / 2
    base = D(rho, Bp)
    for s in (0.05, 0.3, 0.7, 0.95):
        Ds = (1 + s) / 2 * rho + (1 - s) / 2 * U @ rho @ U
        val = D(Ds, Bp)
        if base > 1e-12:
            maxct = max(maxct, val / (s * s * base))
        if val > s * s * base + 1e-10:
            fails.append(('contraction', s, val, base))

# ---------------- C, D. Gram identity and block split ----------------
def ham(x, y):
    return bin(x ^ y).count('1')


ntD = 0
for k in (1, 2, 3):
    n = 2 ** k
    for t in range(60):
        delta = rng.uniform(0.001, 0.02) / k
        p = 0.5 - delta
        Kmat = np.array([[(2 * delta) ** ham(x, y) for y in range(n)] for x in range(n)])
        sig = rand_dm(n, rank=int(rng.integers(1, n + 1)))
        # skew the diagonal so some strings fall below threshold
        Dg = np.diag(np.exp(4 * rng.normal(size=n)))
        sig = Dg @ sig @ Dg
        sig = sig / np.trace(sig).real
        r = np.real(np.diag(sig)).clip(0)
        MB = sig * Kmat
        ME = np.outer(np.sqrt(r), np.sqrt(r)) * Kmat
        # direct coherent information with a purification of sigma
        e, V = np.linalg.eigh(sig)
        e = e.clip(0)
        psi = sum(math.sqrt(e[i]) * np.kron(np.eye(n)[i], V[:, i]) for i in range(n))
        icd = coh_info(kraus_power([math.sqrt(1 - p) * I2, math.sqrt(p) * Z], k), psi, n, n)
        gram = S(MB) - S(ME)
        if abs(icd - gram) > 1e-9:
            fails.append(('Gram', k, icd, gram))
        if gram > k * (1 - h2(p)) + 1e-12:
            fails.append(('Step4.1', k, gram))
        # block split with random threshold
        eps = float(np.quantile(r, rng.uniform(0.1, 0.6)))
        Sset = r >= eps
        if Sset.all() or not Sset.any():
            continue
        w = float(r[~Sset].sum())
        def ic_block(mask):
            sb = sig[np.ix_(mask, mask)]
            sb = sb / np.trace(sb).real
            rb = np.real(np.diag(sb)).clip(0)
            Kb = Kmat[np.ix_(mask, mask)]
            return S(sb * Kb) - S(np.outer(np.sqrt(rb), np.sqrt(rb)) * Kb)
        blockmask = np.equal.outer(Sset, Sset)
        BME = ME * blockmask
        T1 = (1 - w) * ic_block(Sset)
        T2 = w * ic_block(~Sset)
        T3 = (S(BME) - S(ME))
        ntD += 1
        if gram > T1 + T2 + T3 + 1e-10:
            fails.append(('split', k, gram, T1, T2, T3))
        eta = (1 + 2 * delta) ** k - 1
        if eta <= 0.25:
            s = 4 * eta / 3
            Koff = Kmat * (~blockmask)
            rhoP = np.outer(np.sqrt(r), np.sqrt(r)) * (Kmat * blockmask + Koff / s)
            if np.linalg.eigvalsh(rhoP).min() < -1e-12:
                fails.append(('rho+ psd', k))
            Um = np.diag(np.where(Sset, 1.0, -1.0))
            Ds = (1 + s) / 2 * rhoP + (1 - s) / 2 * Um @ rhoP @ Um
            if np.abs(Ds - ME).max() > 1e-12:
                fails.append(('M_E = D_s(rho+)', k))
            if T3 > s * s * h2(w) + 1e-12:
                fails.append(('Term3', k, T3, s * s * h2(w)))

# ---------------- E. Corollary 1 arithmetic in log space ----------------
c = 1 / 20


def claim4_rhs_log2_terms(k, eps, log2_inv_delta):
    """Return list of log2 of the five Claim-4 terms (each divided by delta^2)."""
    L2d = -log2_inv_delta  # log2 delta
    t2 = math.log2(4 * k * 2 ** k * eps)
    x = 2 ** k * eps
    t3 = math.log2(29 * k * k * h2(x))
    log2_ratio = math.log2(eps / (k * c)) - 2 * L2d  # log2(eps/(k c delta^2))
    t1a = math.log2(32 * k / (3 * c * LN2 * eps * log2_ratio))
    t1b = math.log2((8 * k * k * 2 ** k * c + 8) / (LN2 * eps)) + 2 * L2d
    t1c = math.log2(256 * 2 ** k * k ** 3 / (3 * LN2 * eps * eps)) + L2d
    hyps = (math.log2(4 * k) + L2d <= math.log2(eps / 2),
            math.log2(2 * k) + L2d <= -1,
            math.log2(k * c) + 2 * L2d <= math.log2(eps / 4),
            eps <= 2.0 ** (-(k + 1)), L2d <= -2)
    return [t2, t3, t1a, t1b, t1c], all(hyps)


worst = 0.0
for k in range(1, 61):
    eps = 2.0 ** (-k - 17) / k ** 3
    log2_inv_delta = k ** 4 * 2.0 ** (k + 32)
    terms, ok = claim4_rhs_log2_terms(k, eps, log2_inv_delta)
    tot = sum(2.0 ** t for t in terms)
    worst = max(worst, tot)
    if not ok or tot > 1 / 18:
        fails.append(('corollary', k, tot, ok))

print(f"A Claim 2: {ntA} trials")
print(f"B Claim 3: max JS/J = {maxjs:.6f} (<= 0.125), max contraction ratio = {maxct:.6f} (<= 1)")
print(f"C/D Gram + split: {ntD} split trials")
print(f"E corollary: worst Claim-4 RHS over k=1..60 = {worst:.6f} (<= 1/18 = {1/18:.6f})")
print("FAILURES:", fails if fails else "none")
raise SystemExit(1 if fails else 0)
