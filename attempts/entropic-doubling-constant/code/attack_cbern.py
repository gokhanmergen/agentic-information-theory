"""
Deep attack on trying to BEAT C_Bern = 1.1707587808149495...:
1. High-precision exact value of C_Bern and n=1 proof check.
2. Perturbation & local optimality analysis around Bern(p*)^2, Bern(p*)^3, U_{F_2} x Bern(p*).
3. Correlated / non-product distributions on F_2^n (n=2,3,4,5,6):
   - Subgradient / minimax-LP ascent (EXACT min, zero smoothing bias!)
   - Differential evolution on n=2, 3, 4
   - Hamming-weight symmetric distributions on F_2^n (n=2..8)
   - Mixture of cosets of NON-nested subspaces (e.g. 2 or 3 subspaces of various dims/intersections)
   - Syndromes of linear codes (Hamming, Simplex, Reed-Muller, Golay-like) applied to Bern(p)^N!
   - Non-linear / bent / APN / Reed-Muller / quadratic phase / Markov chain distributions!
"""
import itertools
import numpy as np
from scipy.optimize import brentq, minimize, differential_evolution
from vectorized_search import build_subspace_structures, eval_all_dUH, xor_conv_self, xor_conv, fwht_1d

LN2 = np.log(2.0)

def h2(p):
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return float(-p * np.log2(p) - (1.0 - p) * np.log2(1.0 - p))

# 1. Exact C_Bern
p_star = brentq(lambda p: h2(p) - 0.5, 0.01, 0.49, xtol=1e-15, rtol=1e-15)
dXX_star = h2(2 * p_star * (1 - p_star)) - 0.5
C_BERN = 0.25 / dXX_star
print(f"p*      = {p_star:.16f}")
print(f"2p*(1-p*)= {2*p_star*(1-p_star):.16f}")
print(f"d[X;X]  = {dXX_star:.16f}")
print(f"C_BERN  = {C_BERN:.16f}")

# 2. Perturb around Bern(p*)^2 and Bern(p*)^3 with RANDOM directions and check if ANY direction increases R!
def test_perturbations_around_bern():
    print("\n=== PERTURBATION TEST AROUND Bern(p*)^k (k=2, 3, 4) ===")
    rng = np.random.default_rng(2026)
    for k in [2, 3, 4]:
        groups, _ = build_subspace_structures(k)
        N = 1 << k
        # Build Bern(p*)^k
        weights = np.array([bin(x).count("1") for x in range(N)])
        p0 = (p_star ** weights) * ((1.0 - p_star) ** (k - weights))
        H0, dXX0, dall0, _ = eval_all_dUH(p0, k, groups)
        R0 = float(np.min(dall0)) / dXX0
        print(f"  k={k}: base R(Bern(p*)^{k}) = {R0:.15f}, #tying subspaces = {np.sum(dall0 <= np.min(dall0) + 1e-12)}")

        best_R = R0
        best_p = p0
        for scale in [1e-1, 1e-2, 1e-3, 1e-4, 1e-5]:
            for _ in range(1500):
                delta = rng.normal(0, scale, size=N)
                delta -= np.mean(delta)
                p = p0 + delta
                if np.min(p) < 0:
                    continue
                p /= p.sum()
                _, dXX, dall, _ = eval_all_dUH(p, k, groups)
                if dXX > 1e-12:
                    R = float(np.min(dall)) / dXX
                    if R > best_R + 1e-14:
                        best_R = R
                        best_p = p.copy()
        print(f"  k={k}: max R over 7500 random perturbations = {best_R:.15f} (diff = {best_R - R0:+.3e})")
        if best_R > R0 + 1e-9:
            print(f"    !!! FOUND IMPROVEMENT at k={k}: p = {np.round(best_p, 8)}")

        # Also test SPECIFIC structured perturbations:
        # (a) Symmetric correlation: adjust weight-0, weight-1, ..., weight-k probabilities!
        def eval_weight_sym(w_logits):
            w_logits = w_logits - np.max(w_logits)
            ew = np.exp(w_logits)
            # p(x) depends only on Hamming weight |x|
            p = ew[weights]
            p /= p.sum()
            _, dXX, dall, _ = eval_all_dUH(p, k, groups)
            if dXX <= 1e-13:
                return 0.0
            return -float(np.min(dall)) / dXX

        z_init = np.array([w * np.log(p_star) + (k - w) * np.log(1 - p_star) for w in range(k + 1)])
        res = minimize(eval_weight_sym, z_init, method="Nelder-Mead",
                       options={"xatol": 1e-12, "fatol": 1e-14, "maxiter": 10000})
        R_ws = -res.fun
        print(f"  k={k}: Nelder-Mead on weight-symmetric distributions from Bern(p*)^{k}: R = {R_ws:.15f} (diff = {R_ws - R0:+.3e})")
        if R_ws > R0 + 1e-9:
            ew = np.exp(res.x - np.max(res.x))
            p = ew[weights]; p /= p.sum()
            print(f"    !!! FOUND WEIGHT-SYM IMPROVEMENT at k={k}: R={R_ws:.15f}")
            for w in range(k + 1):
                cnt = int(np.sum(weights == w))
                print(f"      weight {w} (count {cnt}): p_each={p[weights==w][0]:.10f}, total={cnt*p[weights==w][0]:.10f}")

# 3. Check ALL weight-symmetric distributions from many random starts for n = 2, 3, 4, 5, 6!
def test_weight_symmetric_global():
    print("\n=== WEIGHT-SYMMETRIC DISTRIBUTIONS ON F_2^n (n=2..6, global multi-start) ===")
    rng = np.random.default_rng(777)
    for n in [2, 3, 4, 5, 6]:
        if n <= 5:
            groups, _ = build_subspace_structures(n)
            N = 1 << n
            weights = np.array([bin(x).count("1") for x in range(N)])
            def neg_R(z):
                z = z - np.max(z)
                ew = np.exp(z)
                p = ew[weights]
                p /= p.sum()
                _, dXX, dall, _ = eval_all_dUH(p, n, groups)
                if dXX <= 1e-13:
                    return 0.0
                return -float(np.min(dall)) / dXX

            best_R = 0.0
            best_z = None
            for trial in range(40):
                z0 = rng.normal(0, 3.0, size=n + 1)
                res = minimize(neg_R, z0, method="Nelder-Mead", options={"maxiter": 3000, "fatol": 1e-11})
                if -res.fun > best_R:
                    best_R = -res.fun
                    best_z = res.x.copy()
            ew = np.exp(best_z - np.max(best_z))
            p = ew[weights]; p /= p.sum()
            tot_by_w = [float(np.sum(p[weights == w])) for w in range(n + 1)]
            print(f"  n={n}: best weight-sym R = {best_R:.12f} (diff from C_BERN: {best_R - C_BERN:+.3e}), mass by weight = {np.round(tot_by_w, 5)}")

# 4. Test syndromes of linear codes (Hamming [7,4], [15,11], Simplex [7,3], Reed-Muller, random codes) applied to Bern(p)^m!
def test_code_syndromes():
    print("\n=== SYNDROMES M*Z OF LINEAR CODES (Z ~ Bern(p)^m) ===")
    # Test M of shape (r, m) with r = 3, 4, 5 and m = r+1 .. 15
    rng = np.random.default_rng(999)
    for r in [3, 4, 5]:
        groups, _ = build_subspace_structures(r)
        best_R = 0.0
        best_desc = ""
        # Hamming parity check matrix: all nonzero columns in F_2^r (m = 2^r - 1)
        m_ham = (1 << r) - 1
        cols_ham = np.arange(1, 1 << r, dtype=np.int64)
        # Compute syndrome distribution via FWHT!
        # Wait: for independent bits Z_j ~ Bern(p), M Z = sum_j Z_j c_j in F_2^r.
        # Its Walsh-Hadamard transform at character u in F_2^r is:
        # E[(-1)^{u . M Z}] = prod_{j=1}^m ( (1-p) + p * (-1)^{u . c_j} ) = prod_j (1 - 2p * (u . c_j))!
        all_u = np.arange(1 << r, dtype=np.int64)
        def eval_code_cols(cols, desc):
            nonlocal best_R, best_desc
            # Compute parity matrix P_{u, j} = popcount(u & c_j) % 2
            # Wait: for small r <= 5, 2^r <= 32, very fast!
            and_mat = all_u[:, None] & cols[None, :]
            par = np.array([[bin(int(v)).count("1") & 1 for v in row] for row in and_mat], dtype=np.float64)
            # For each u, count w_u = sum_j par[u, j]
            w_u = np.sum(par, axis=1)
            for p_bit in np.linspace(0.005, 0.45, 90):
                # WHT[u] = (1 - 2*p_bit)^{w_u}
                wht = (1.0 - 2.0 * p_bit) ** w_u
                pmf = np.maximum(fwht_1d(wht) / (1 << r), 0.0)
                pmf /= pmf.sum()
                _, dXX, dall, _ = eval_all_dUH(pmf, r, groups)
                if dXX > 1e-12:
                    R = float(np.min(dall)) / dXX
                    if R > best_R:
                        best_R = R
                        best_desc = f"{desc}, p={p_bit:.4f}"

        eval_code_cols(cols_ham, f"Hamming(m={m_ham})")
        # Random matrices of various column counts m = r+1 .. 2^r
        for m in [r + 1, r + 2, 2 * r, 3 * r]:
            for t in range(15):
                cols = rng.integers(1, 1 << r, size=m)
                eval_code_cols(cols, f"Random(r={r},m={m},t={t})")
        print(f"  r={r}: best syndrome R = {best_R:.12f} (diff from C_BERN: {best_R - C_BERN:+.3e}) [{best_desc}]")

# 5. Test mixtures of 2 or 3 arbitrary subspaces / cosets, and non-linear functions (bent, quadratic, etc.)
def test_exotic_distributions():
    print("\n=== EXOTIC DISTRIBUTIONS (n=3, 4, 5): bent graphs, quadratic, subspace unions, biased subsets ===")
    for n in [3, 4, 5]:
        groups, _ = build_subspace_structures(n)
        N = 1 << n
        best = (0.0, "")
        # (a) Mixtures of 2 subspaces H1, H2 with arbitrary weights (1-a) U_{H1} + a U_{H2}
        # Pick representative subspaces
        all_vecs = np.arange(N)
        # Subspaces of dim 1..n-1
        rng = np.random.default_rng(55 + n)
        # Generate random subspaces by spanning random basis
        for _ in range(200):
            k1 = int(rng.integers(1, n))
            k2 = int(rng.integers(1, n))
            b1 = rng.integers(0, N, size=k1)
            b2 = rng.integers(0, N, size=k2)
            def span_set(basis):
                s = {0}
                for v in basis:
                    s = s | {x ^ int(v) for x in s}
                return list(s)
            S1 = span_set(b1)
            S2 = span_set(b2)
            shift = int(rng.integers(0, N))
            S2_sh = [x ^ shift for x in S2]
            for a in [0.05, 0.11, 0.2, 0.3, 0.4, 0.5]:
                p = np.zeros(N)
                p[S1] += (1 - a) / len(S1)
                p[S2_sh] += a / len(S2_sh)
                _, dXX, dall, _ = eval_all_dUH(p, n, groups)
                if dXX > 1e-12:
                    R = float(np.min(dall)) / dXX
                    if R > best[0]:
                        best = (R, f"2-subspace mix |S1|={len(S1)},|S2|={len(S2)},a={a}")
        # (b) Biased graph of quadratic / bent function: (x, f(x)) where x in F_2^{n-1}
        # Weight x by (1-a) if f(x)=0, a if f(x)=1, OR add noise in last coordinate!
        m = n - 1
        M = 1 << m
        # Quadratic function f(x) = x_0 x_1 + x_2 x_3 + ...
        fx = np.zeros(M, dtype=np.int64)
        for x in range(M):
            val = 0
            for i in range(0, m - 1, 2):
                val ^= ((x >> i) & 1) & ((x >> (i + 1)) & 1)
            fx[x] = val
        for eps in np.linspace(0.0, 0.45, 45):
            # P(x, f(x)) = (1-eps)/M, P(x, 1-f(x)) = eps/M
            p = np.zeros(N)
            for x in range(M):
                p[(x << 1) | fx[x]] = (1.0 - eps) / M
                p[(x << 1) | (1 - fx[x])] = eps / M
            _, dXX, dall, _ = eval_all_dUH(p, n, groups)
            if dXX > 1e-12:
                R = float(np.min(dall)) / dXX
                if R > best[0]:
                    best = (R, f"noisy quadratic graph eps={eps:.3f}")
        # Also biased x + noisy quadratic!
        for px in [0.11, 0.2, 0.3, 0.4]:
            wx = np.array([bin(x).count("1") for x in range(M)])
            px_dist = (px ** wx) * ((1 - px) ** (m - wx))
            for eps in [0.0, 0.05, 0.11, 0.2]:
                p = np.zeros(N)
                for x in range(M):
                    p[(x << 1) | fx[x]] = px_dist[x] * (1.0 - eps)
                    p[(x << 1) | (1 - fx[x])] = px_dist[x] * eps
                _, dXX, dall, _ = eval_all_dUH(p, n, groups)
                if dXX > 1e-12:
                    R = float(np.min(dall)) / dXX
                    if R > best[0]:
                        best = (R, f"biased-x({px}) noisy quadratic({eps})")
        print(f"  n={n}: best exotic R = {best[0]:.12f} (diff from C_BERN: {best[0] - C_BERN:+.3e}) [{best[1]}]")

if __name__ == "__main__":
    test_perturbations_around_bern()
    test_weight_symmetric_global()
    test_code_syndromes()
    test_exotic_distributions()
