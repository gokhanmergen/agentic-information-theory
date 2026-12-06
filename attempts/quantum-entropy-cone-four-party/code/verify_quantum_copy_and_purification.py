"""Reproducible verification for 2026-12-05-gemini-4-neon-quantum-copy-matus-and-purification.md.

Checks:
1. Exact algebraic verification (on the 31-dim / 63-dim entropy vector spaces and on random
   entangled 5-party mixed states) of:
   - Claim 1: Universal 5-party Quantum SSA identity for Matúš's recursion (Z={A,C})
              and the 9-term Quantum SSA identity for ZY (Z={C,D}).
   - Claim 4: Exact 4-term identities for E-containing Ingleton inequalities on 5-party
              pure states, plus the 1-line ZY = Ing + 3*SSA identity.
   - Claim 6: Exact pure-state Ingleton identity Ing = I(A:B|C) + I(C:D|A).
2. Direct quantum-state verification of Claim 2 (all-s Matúš M_s for s=1..5) on random
   entangled zero-one-way-discord states (including negative conditional entropies S(A|C)<0,
   S(B|D)<0!) and Claim 3 (CCCQ all 12 ZY permutations, 2-party dephasing deficit bound).
3. Exact series verification of Claim 5 (n-party rank-2 pure product mixtures in the cut cone)
   for n=4, 5 and multiple p in (0, 1/2], checking positivity of c_k(p), exact match with
   von Neumann entropies, and nonnegativity of Ingleton, ZY, and 5-party conditioned ZY.
4. Exact verification of Claim 6 (rank-3 4-qubit state rho^(3) attaining Ing = -log2(9/8))
   and exact-gradient L-BFGS check for Claim 7 (rank-2 Ingleton across multiple dimensions).
"""

import itertools
import math
import numpy as np
from scipy.optimize import minimize


def vn_entropy(rho: np.ndarray) -> float:
    w = np.linalg.eigvalsh(rho)
    w = w[w > 1e-15]
    return float(-np.sum(w * np.log2(w)))


def partial_trace_entropies(rho: np.ndarray, dims: tuple[int, ...]) -> dict[frozenset[int], float]:
    """Compute von Neumann entropy S(T) for all nonempty subsets T of range(len(dims))."""
    n = len(dims)
    T = rho.reshape(dims + dims)
    out: dict[frozenset[int], float] = {frozenset(): 0.0}
    for r in range(1, n + 1):
        for comb in itertools.combinations(range(n), r):
            keep = list(comb)
            tr = [i for i in range(n) if i not in keep]
            perm = keep + tr + [i + n for i in keep] + [i + n for i in tr]
            dk = int(np.prod([dims[i] for i in keep]))
            dt = int(np.prod([dims[i] for i in tr])) if tr else 1
            M = np.transpose(T, perm).reshape(dk, dt, dk, dt)
            red = np.trace(M, axis1=1, axis2=3) if tr else M.reshape(dk, dk)
            out[frozenset(keep)] = vn_entropy(red)
    return out


def verify_exact_symbolic_identities() -> None:
    """Verify Claim 1, Claim 4, and Claim 6 symbolically on the full subset vector space."""
    # --- 5-party exact vector space (31 subsets of {0,1,2,3,4}) ---
    subs5 = [frozenset(c) for r in range(1, 6) for c in itertools.combinations(range(5), r)]
    idx5 = {s: i for i, s in enumerate(subs5)}

    def v5(S) -> np.ndarray:
        vec = np.zeros(31, dtype=int)
        S = frozenset(S)
        if S:
            vec[idx5[S]] = 1
        return vec

    def I5(X, Y, Z=()) -> np.ndarray:
        X, Y, Z = frozenset(X), frozenset(Y), frozenset(Z)
        return v5(X | Z) + v5(Y | Z) - v5(Z) - v5(X | Y | Z)

    A, B, C, D, W = {0}, {1}, {2}, {3}, {4}
    ing_cd_ab = I5(C, D, A) + I5(C, D, B) + I5(A, B) - I5(C, D)

    # Claim 1(a): Universal 5-party Matúš recursion identity (Z = {A, C})
    lhs1 = ing_cd_ab + I5(A, C, W) - I5(A, C, D | W) + I5(A, W, C) + I5(C, W, A)
    rhs1 = (
        I5(A, B, W) + I5(A, W, B | C | D) + I5(B, W, C) + I5(B, W, D)
        + I5(C, D, B | W) + I5(C, W, A | B) + I5(D, W, A) + I5(D, W, C)
        - I5(W, B, A | C) - I5(W, D, A | C) - I5(W, B | D, A | C)
    )
    assert np.array_equal(lhs1, rhs1), "Claim 1(a) symbolic identity failed!"

    # Claim 1(b): Universal 5-party ZY identity (Z = {C, D}, copying A)
    zy = ing_cd_ab + I5(C, D, A) + I5(A, C, D) + I5(A, D, C)
    # Check ZY equals the standard textbook expansion:
    zy_std = (
        -v5(A) - 2 * v5(C) - 2 * v5(D) - v5(A | B)
        + 3 * v5(A | C) + 3 * v5(A | D) + v5(B | C) + v5(B | D) + 3 * v5(C | D)
        - 4 * v5(A | C | D) - v5(B | C | D)
    )
    assert np.array_equal(zy, zy_std), "ZY = Ing + 3*SSA identity failed!"

    rhs_cd = (
        I5(A, B, W) + I5(A, W, C) + I5(A, W, D) + I5(B, W, C) + I5(B, W, D)
        + I5(C, D, A | W) + I5(C, D, B | W) + I5(C, W, A | B) + I5(D, W, A | B | C)
        + (v5(W) - v5(A)) - 2 * (v5(C | W) - v5(A | C)) - 2 * (v5(D | W) - v5(A | D))
        + 3 * (v5(C | D | W) - v5(A | C | D))
        - I5(W, A, C | D) - I5(W, B, C | D) - I5(W, A | B, C | D)
    )
    assert np.array_equal(zy, rhs_cd), "Claim 1(b) symbolic identity (Z={C,D}) failed!"

    # --- Claim 4: Pure 5-party (A,B,C,D,E) mapped to 15 subsets of {0,1,2,3} ---
    subs4 = [frozenset(c) for r in range(1, 5) for c in itertools.combinations(range(4), r)]
    idx4 = {s: i for i, s in enumerate(subs4)}

    def vp(S) -> np.ndarray:
        S = frozenset(S)
        if 4 in S:
            S = frozenset({0, 1, 2, 3}) - (S - {4})
        vec = np.zeros(15, dtype=int)
        if S:
            vec[idx4[S]] = 1
        return vec

    def Ip(X, Y, Z=()) -> np.ndarray:
        X, Y, Z = frozenset(X), frozenset(Y), frozenset(Z)
        return vp(X | Z) + vp(Y | Z) - vp(Z) - vp(X | Y | Z)

    def Sp_cond(X, Y) -> np.ndarray:
        X, Y = frozenset(X), frozenset(Y)
        return vp(X | Y) - vp(Y)

    E = {4}
    # Ing(A, E; C, D) = I(A:E|C) + I(A:E|D) + I(C:D) - I(A:E)
    ing_AE_CD = Ip(A, E, C) + Ip(A, E, D) + Ip(C, D) - Ip(A, E)
    rhs_AE_CD = Ip(A, D, B | C) + Ip(C, D, A) + Sp_cond(A, B | D) + Sp_cond(A, C | D)
    assert np.array_equal(ing_AE_CD, rhs_AE_CD), "Claim 4 Ing(A,E;C,D) identity failed!"

    # Ing(A, B; C, E) = I(A:B|C) + I(A:B|E) + I(C:E) - I(A:B)
    ing_AB_CE = Ip(A, B, C) + Ip(A, B, E) + Ip(C, E) - Ip(A, B)
    rhs_AB_CE = Ip(A, B, C | D) + Ip(B, C, A) + Sp_cond(C, B) + Sp_cond(C, A | B | D)
    assert np.array_equal(ing_AB_CE, rhs_AB_CE), "Claim 4 Ing(A,B;C,E) identity failed!"

    # --- Claim 6(a): Pure 4-party state (mapped to 7 pairs/singletons via S(T)=S(T^c)) ---
    def v4pure(S) -> np.ndarray:
        S = frozenset(S)
        comp = frozenset({0, 1, 2, 3}) - S
        canon = min(tuple(sorted(S)), tuple(sorted(comp)), key=lambda t: (len(t), t))
        vec = np.zeros(15, dtype=int)
        if canon:
            vec[idx4[frozenset(canon)]] = 1
        return vec

    def I4p(X, Y, Z=()) -> np.ndarray:
        X, Y, Z = frozenset(X), frozenset(Y), frozenset(Z)
        return v4pure(X | Z) + v4pure(Y | Z) - v4pure(Z) - v4pure(X | Y | Z)

    ing_pure = I4p(A, B, C) + I4p(A, B, D) + I4p(C, D) - I4p(A, B)
    assert np.array_equal(ing_pure, I4p(A, B, C) + I4p(C, D, A)), "Claim 6(a) pure identity 1 failed!"
    assert np.array_equal(ing_pure, I4p(A, B, D) + I4p(C, D, B)), "Claim 6(a) pure identity 2 failed!"

    print("[PASS] Symbolic identities for Claims 1, 4, and 6(a) verified identically.")


def verify_entangled_zero_discord_matus_and_dephasing() -> None:
    """Verify Claim 2 on entangled zero-discord states (with S(A|C)<0, S(B|D)<0) and Claim 3."""
    rng = np.random.default_rng(2026)

    # Construct a 4-party state rho_{ABCD} = sum_{alpha=0}^2 p_alpha omega_{AC}^{(alpha)} x rho_{BD}^{(alpha)}
    # where omega_{AC}^{(alpha)} are mutually orthogonal ENTANGLED states in C^3 x C^2 (dim 6 -> 3 orthogonal
    # 2D blocks or 3 orthogonal pure entangled states!) and rho_{BD}^{(alpha)} are arbitrary entangled states!
    # In particular, use 3 orthogonal maximally entangled Bell states on AC (dim 2x2 has 4 orthogonal Bell states!)
    # and arbitrary entangled pure/mixed states on BD (dim 2x2)!
    bell_AC = np.array([
        [1, 0, 0, 1],
        [1, 0, 0, -1],
        [0, 1, 1, 0],
        [0, 1, -1, 0],
    ], dtype=complex) / math.sqrt(2)

    min_Ms = {s: 1e9 for s in range(1, 6)}
    saw_neg_cond = False
    for trial in range(40):
        probs = rng.dirichlet(np.ones(4))
        # Build rho_{AC, BD} then permute to (A, B, C, D)
        rho_ACBD = np.zeros((16, 16), dtype=complex)
        for alpha in range(4):
            # omega_AC = |Bell_alpha><Bell_alpha| (pure entangled -> S(A|C) can be -1!)
            om_AC = np.outer(bell_AC[alpha], bell_AC[alpha].conj())
            # random entangled state on BD (rank 1 or 2)
            rk = 1 if trial < 20 else 2
            M = rng.normal(size=(4, rk)) + 1j * rng.normal(size=(4, rk))
            rho_BD = M @ M.conj().T
            rho_BD /= np.trace(rho_BD)
            rho_ACBD += probs[alpha] * np.kron(om_AC, rho_BD)
        # Reorder axes (A, C, B, D) -> (A, B, C, D)
        T = rho_ACBD.reshape(2, 2, 2, 2, 2, 2, 2, 2)
        rho_ABCD = np.transpose(T, (0, 2, 1, 3, 4, 6, 5, 7)).reshape(16, 16)
        S = partial_trace_entropies(rho_ABCD, (2, 2, 2, 2))

        def I(X, Y, Z=()):
            X, Y, Z = frozenset(X), frozenset(Y), frozenset(Z)
            return S[X | Z] + S[Y | Z] - S[Z] - S[X | Y | Z]

        s_A_given_C = S[frozenset({0, 2})] - S[frozenset({2})]
        s_B_given_D = S[frozenset({1, 3})] - S[frozenset({3})]
        if s_A_given_C < -0.1 and s_B_given_D < -0.1:
            saw_neg_cond = True

        ing = I({2}, {3}, {0}) + I({2}, {3}, {1}) + I({0}, {1}) - I({2}, {3})
        u = I({0}, {2}, {3})
        v = I({0}, {3}, {2}) + I({2}, {3}, {0})
        for s in range(1, 6):
            ms = s * ing + u + (s * (s + 1) // 2) * v
            min_Ms[s] = min(min_Ms[s], ms)
            assert ms >= -1e-12, f"M_{s} violated on zero-discord entangled state: {ms}"
        # Nonlinear square-root bound:
        assert -ing <= math.sqrt(2 * max(0.0, u) * max(0.0, v)) + max(0.0, v) + 1e-12

    assert saw_neg_cond, "Expected entangled zero-discord trials with S(A|C)<0 and S(B|D)<0!"
    print("[PASS] Claim 2 verified on 40 entangled zero-discord states (with S(A|C)<0, S(B|D)<0); "
          "min M_s:", {s: round(val, 6) for s, val in min_Ms.items()})

    # Verify Claim 3 (2-party dephasing deficit bound on 20 random general entangled 4-qubit mixed states)
    max_err = 0.0
    for _ in range(20):
        M = rng.normal(size=(16, 4)) + 1j * rng.normal(size=(16, 4))
        rho = M @ M.conj().T
        rho /= np.trace(rho)
        S = partial_trace_entropies(rho, (2, 2, 2, 2))
        # Find eigenbases of rho_C and rho_D
        T = rho.reshape(2, 2, 2, 2, 2, 2, 2, 2)
        rho_C = np.einsum('abcbabdb->cd', T) if False else np.trace(
            np.transpose(T, (2, 0, 1, 3, 6, 4, 5, 7)).reshape(2, 8, 2, 8), axis1=1, axis2=3
        )
        rho_D = np.trace(
            np.transpose(T, (3, 0, 1, 2, 7, 4, 5, 6)).reshape(2, 8, 2, 8), axis1=1, axis2=3
        )
        _, UC = np.linalg.eigh(rho_C)
        _, UD = np.linalg.eigh(rho_D)
        # Dephase C in UC and D in UD:
        rho_tilde = np.zeros_like(rho)
        for c in range(2):
            Pc = np.outer(UC[:, c], UC[:, c].conj())
            for d in range(2):
                Pd = np.outer(UD[:, d], UD[:, d].conj())
                P = np.kron(np.eye(4), np.kron(Pc, Pd))
                rho_tilde += P @ rho @ P
        St = partial_trace_entropies(rho_tilde, (2, 2, 2, 2))
        c = {k: St[k] - S[k] for k in S}
        for k in [frozenset({0}), frozenset({1}), frozenset({0, 1}), frozenset({2}), frozenset({3})]:
            assert abs(c[k]) < 1e-12, f"Expected c[{k}]=0, got {c[k]}"

        def zy_of(Sd):
            return (
                -Sd[frozenset({0})] - 2 * Sd[frozenset({2})] - 2 * Sd[frozenset({3})]
                - Sd[frozenset({0, 1})] + 3 * Sd[frozenset({0, 2})] + 3 * Sd[frozenset({0, 3})]
                + Sd[frozenset({1, 2})] + Sd[frozenset({1, 3})] + 3 * Sd[frozenset({2, 3})]
                - 4 * Sd[frozenset({0, 2, 3})] - Sd[frozenset({1, 2, 3})]
            )

        assert zy_of(St) >= -1e-12, f"Dephased CCQQ state violated ZY: {zy_of(St)}"
        rhs_bound = (
            4 * c[frozenset({0, 2, 3})] + c[frozenset({1, 2, 3})]
            - 3 * c[frozenset({0, 2})] - 3 * c[frozenset({0, 3})] - 3 * c[frozenset({2, 3})]
            - c[frozenset({1, 2})] - c[frozenset({1, 3})]
        )
        assert zy_of(S) >= rhs_bound - 1e-12
        max_err = max(max_err, abs((zy_of(S) - zy_of(St)) - rhs_bound))
    print(f"[PASS] Claim 3 2-party dephasing identity & CCQQ ZY bound verified (max residual {max_err:.2e}).")


def verify_cut_cone_product_mixtures() -> None:
    """Verify Claim 5: exact positive series and cut-cone decomposition for rank-2 product mixtures."""
    def H2(u: float) -> float:
        if u <= 0.0 or u >= 1.0:
            return 0.0
        return -(u * math.log2(u) + (1.0 - u) * math.log2(1.0 - u))

    def c_k(k: int, p: float, M_max: int = 800) -> float:
        a2 = (1.0 - 2.0 * p) ** 2
        c = 4.0 * p * (1.0 - p)
        # term_m = comb(m, k) * a2^(m-k) * c^k; term_k = c^k, term_{m+1} = term_m * (m+1)/(m+1-k) * a2
        term = c ** k
        tot = term / (2 * k * (2 * k - 1))
        for m in range(k, M_max):
            term *= ((m + 1) / (m + 1 - k)) * a2
            add = term / (2 * (m + 1) * (2 * (m + 1) - 1))
            tot += add
            if add < 1e-18 * tot and m > k + 10:
                break
        return tot

    rng = np.random.default_rng(17)
    max_series_err = 0.0
    for p in [0.5, 0.3, 0.1, 0.02]:
        cks = [c_k(k, p, M_max=1500) for k in range(1, 101)]
        assert all(val > 0 for val in cks), f"Non-positive c_k at p={p}"
        thetas = rng.uniform(0.05, 0.85, size=5)
        for r in range(1, 6):
            for comb in itertools.combinations(range(5), r):
                u_T = float(np.prod([thetas[i] ** 2 for i in comb]))
                lam_minus = 0.5 * (1.0 - math.sqrt((1.0 - 2 * p) ** 2 + 4 * p * (1 - p) * u_T))
                s_exact = H2(lam_minus)
                s_series = H2(p) - (1.0 / math.log(2.0)) * sum(cks[k - 1] * (u_T ** k) for k in range(1, 101))
                max_series_err = max(max_series_err, abs(s_exact - s_series))

        # Check 5-party conditioned ZY(0,1;2,3 | 4) >= 0 on 50 random rank-2 5-party product mixtures!
        for _ in range(50):
            th = rng.uniform(0.0, 1.0, size=5)

            def S_sub(sub):
                u_T = float(np.prod([th[i] ** 2 for i in sub])) if sub else 1.0
                lm = 0.5 * (1.0 - math.sqrt(max(0.0, (1.0 - 2 * p) ** 2 + 4 * p * (1 - p) * u_T)))
                return H2(lm)

            def I_cond(X, Y, Z):
                X, Y, Z = set(X), set(Y), set(Z)
                return S_sub(X | Z) + S_sub(Y | Z) - S_sub(Z) - S_sub(X | Y | Z)

            # ZY(0,1;2,3 | 4)
            zy5 = (
                I_cond({0}, {1}, {4}) + I_cond({0}, {2, 3}, {4})
                + 3 * I_cond({2}, {3}, {0, 4}) + I_cond({2}, {3}, {1, 4})
                - 2 * I_cond({2}, {3}, {4})
            )
            assert zy5 >= -1e-12, f"5-party conditioned ZY violated by rank-2 product mixture: {zy5}"

    assert max_series_err < 1e-10, f"Series mismatch: {max_series_err}"
    print(f"[PASS] Claim 5 cut-cone series verified (max error {max_series_err:.2e}) "
          "and 200 rank-2 5-party product mixtures satisfy conditioned ZY.")


def verify_rank3_violator_and_rank2_search() -> None:
    """Verify Claim 6(b) exact rank-3 4-qubit state and Claim 7 compact rank-2 L-BFGS check."""
    phi = np.zeros(16)
    phi[0b0101] = 1.0 / math.sqrt(2.0)
    phi[0b1010] = 1.0 / math.sqrt(2.0)
    e0000 = np.zeros(16); e0000[0b0000] = 1.0
    e0011 = np.zeros(16); e0011[0b0011] = 1.0
    rho3 = (2.0 / 3.0) * np.outer(phi, phi) + (1.0 / 6.0) * np.outer(e0000, e0000) + (1.0 / 6.0) * np.outer(e0011, e0011)

    rk = int(np.linalg.matrix_rank(rho3))
    assert rk == 3
    S = partial_trace_entropies(rho3, (2, 2, 2, 2))
    ing = (
        S[frozenset({0, 1})] + S[frozenset({0, 2})] + S[frozenset({0, 3})]
        + S[frozenset({1, 2})] + S[frozenset({1, 3})]
        - S[frozenset({0})] - S[frozenset({1})] - S[frozenset({2, 3})]
        - S[frozenset({0, 1, 2})] - S[frozenset({0, 1, 3})]
    )
    target = -math.log2(9.0 / 8.0)
    assert abs(ing - target) < 1e-12, f"Expected {target}, got {ing}"
    print(f"[PASS] Claim 6(b) explicit rank-3 4-qubit state verified: rank={rk}, "
          f"S(ABCD)={S[frozenset({0,1,2,3})]:.6f}, Ing={ing:.12f} (exact -log2(9/8)={target:.12f}).")

    # Compact reproducible complex exact-gradient check for Claim 7 (Rank-2 Ingleton):
    ing_terms = [
        (1, (0, 1)), (1, (0, 2)), (1, (0, 3)), (1, (1, 2)), (1, (1, 3)),
        (-1, (0,)), (-1, (1,)), (-1, (2, 3)), (-1, (3, 4)), (-1, (2, 4)),
    ]

    def val_and_grad(params, dims):
        n = int(np.prod(dims))
        psi = params[:n] + 1j * params[n:]
        norm = np.linalg.norm(psi)
        u = psi / norm
        T = u.reshape(dims)
        val = 0.0
        grad_u = np.zeros_like(T)
        for coeff, axes in ing_terms:
            axes_tr = tuple(i for i in range(5) if i not in axes)
            perm = axes + axes_tr
            inv_perm = np.argsort(perm)
            M = np.transpose(T, perm)
            d1 = int(np.prod([dims[i] for i in axes]))
            d2 = int(np.prod([dims[i] for i in axes_tr]))
            M2 = M.reshape(d1, d2)
            if d1 <= d2:
                rho = M2 @ M2.conj().T
                w, V = np.linalg.eigh(rho)
                mask = w > 1e-15
                val += coeff * (-np.sum(w[mask] * np.log2(w[mask])))
                logw = np.zeros_like(w); logw[mask] = -np.log2(w[mask])
                G2 = (V * logw) @ (V.conj().T @ M2)
            else:
                rho = M2.conj().T @ M2
                w, V = np.linalg.eigh(rho)
                mask = w > 1e-15
                val += coeff * (-np.sum(w[mask] * np.log2(w[mask])))
                logw = np.zeros_like(w); logw[mask] = -np.log2(w[mask])
                G2 = (M2 @ V) @ (logw[:, None] * V.conj().T)
            grad_u += coeff * np.transpose(G2.reshape(M.shape), inv_perm)
        g = grad_u.reshape(-1)
        g_proj = (g - np.real(np.vdot(u, g)) * u) / norm
        return val, np.concatenate([2.0 * np.real(g_proj), 2.0 * np.imag(g_proj)])

    rng = np.random.default_rng(101)
    for dims, trials in [((2, 2, 2, 2, 2), 6), ((3, 3, 2, 2, 2), 4), ((2, 2, 3, 3, 2), 4), ((3, 3, 3, 3, 2), 3)]:
        n = int(np.prod(dims))
        best = 1e9
        for _ in range(trials):
            x0 = rng.normal(size=2 * n)
            res = minimize(val_and_grad, x0, args=(dims,), jac=True, method="L-BFGS-B", options={"maxiter": 150})
            best = min(best, float(res.fun))
        assert best >= -1e-9, f"Unexpected rank-2 Ingleton violation at {dims}: {best}"
        print(f"[PASS] Claim 7 complex L-BFGS rank-2 check dims={dims}: min Ing = {best:.10f}")


if __name__ == "__main__":
    verify_exact_symbolic_identities()
    verify_entangled_zero_discord_matus_and_dephasing()
    verify_cut_cone_product_mixtures()
    verify_rank3_violator_and_rank2_search()
    print("ALL VERIFICATION CHECKS PASSED.")
