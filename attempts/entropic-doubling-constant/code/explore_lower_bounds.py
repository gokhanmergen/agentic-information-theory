"""
Exploratory optimization of the entropic PFR ratio:
    R(X) = min_{H <= F_2^n} d[X; U_H] / d[X; X]
over probability distributions X on F_2^n for n = 1, 2, 3, 4, 5.
"""
import itertools
import numpy as np
from scipy.optimize import minimize

def fwht(a):
    """In-place-like fast Walsh-Hadamard transform (unnormalized)."""
    h = np.array(a, dtype=np.float64, copy=True)
    n = len(h)
    step = 1
    while step < n:
        h = h.reshape(-1, 2 * step)
        u = h[:, :step].copy()
        v = h[:, step:].copy()
        h[:, :step] = u + v
        h[:, step:] = u - v
        h = h.reshape(-1)
        step *= 2
    return h

def xor_conv_self(p):
    """Compute pmf of X + X' for independent X, X' ~ p on F_2^n."""
    f = fwht(p)
    conv = fwht(f * f) / len(p)
    return np.maximum(conv, 0.0)

def entropy_bits(p):
    p_pos = p[p > 1e-300]
    return float(-np.sum(p_pos * np.log2(p_pos)))

def enumerate_subspaces(n):
    """
    Enumerate all linear subspaces H <= F_2^n as lists of coset partition arrays.
    Returns list of (dim, coset_ids) where coset_ids has length 2^n and values in 0..2^{n-dim}-1.
    """
    # Represent subspaces by RREF basis matrices (k x n over F_2)
    subspaces = []
    N = 1 << n
    all_vecs = np.arange(N, dtype=np.int64)
    # Build bit matrix (N, n)
    bits = ((all_vecs[:, None] >> np.arange(n)) & 1).astype(np.int64)

    # Enumerate subspaces via RREF of parity check matrix M ((n-k) x n)
    for r in range(n + 1):  # r = n - k = codimension
        k = n - r
        for pivots in itertools.combinations(range(n), r):
            free_cols = [c for c in range(n) if c not in pivots]
            # For each pivot row i (pivot column pivots[i]), entries in free_cols > pivots[i] can be 0 or 1
            free_positions = []
            for i, pcol in enumerate(pivots):
                for fcol in free_cols:
                    if fcol > pcol:
                        free_positions.append((i, fcol))
            for vals in itertools.product((0, 1), repeat=len(free_positions)):
                M = np.zeros((r, n), dtype=np.int64)
                for i, pcol in enumerate(pivots):
                    M[i, pcol] = 1
                for (i, fcol), val in zip(free_positions, vals):
                    M[i, fcol] = val
                # Compute syndrome = bits @ M.T mod 2 -> integer in 0..2^r - 1
                if r == 0:
                    coset_ids = np.zeros(N, dtype=np.int64)
                else:
                    synd = (bits @ M.T) & 1
                    weights = (1 << np.arange(r))
                    coset_ids = synd @ weights
                subspaces.append((k, r, coset_ids))
    return subspaces

def ratio_R(p, subspaces):
    p = np.asarray(p, dtype=np.float64)
    p = np.maximum(p, 0.0)
    s = p.sum()
    if s <= 0:
        return 0.0, 0.0, 0.0, -1
    p = p / s
    H_X = entropy_bits(p)
    p_conv = xor_conv_self(p)
    H_XX = entropy_bits(p_conv)
    d_XX = H_XX - H_X
    if d_XX <= 1e-13:
        return 0.0, 0.0, d_XX, -1

    best_d = float("inf")
    best_idx = -1
    for idx, (k, r, coset_ids) in enumerate(subspaces):
        if r == 0:
            H_pi = 0.0
        elif k == 0:
            H_pi = H_X
        else:
            q = np.bincount(coset_ids, weights=p, minlength=(1 << r))
            H_pi = entropy_bits(q)
        d_UH = 0.5 * k + H_pi - 0.5 * H_X
        if d_UH < best_d:
            best_d = d_UH
            best_idx = idx
    return best_d / d_XX, best_d, d_XX, best_idx

def optimize_n(n, n_restarts=80, seed=42):
    rng = np.random.default_rng(seed)
    subspaces = enumerate_subspaces(n)
    N = 1 << n
    print(f"\n=== n = {n} (N = {N}, {len(subspaces)} subspaces) ===")

    best_R = -1.0
    best_p = None
    best_info = None

    # 1. Test structured / sparse / uniform-on-subset / Dirichlet random starts
    candidates = []
    # Random Dirichlet with various concentrations
    for alpha in [0.1, 0.3, 1.0, 3.0]:
        for _ in range(n_restarts):
            candidates.append(rng.dirichlet(np.full(N, alpha)))
    # Uniform on random subsets of various sizes
    for m in range(2, min(N, 20)):
        for _ in range(20):
            idx = rng.choice(N, size=m, replace=False)
            p = np.zeros(N)
            p[idx] = 1.0 / m
            candidates.append(p)
    # Perturbations of subspaces and sparse supports
    for k in range(1, n):
        # subspace of dim k: 0..2^k-1
        for eps in [0.01, 0.05, 0.1, 0.2, 0.3, 0.5]:
            p = np.zeros(N)
            p[:1 << k] = (1 - eps) / (1 << k)
            # add mass to one point outside
            p[1 << k] = eps
            candidates.append(p)
            # add mass to uniform on another subspace or coset
            p2 = np.zeros(N)
            p2[:1 << k] = (1 - eps) / (1 << k)
            p2[1 << k : 2 << k] = eps / (1 << k)
            candidates.append(p2)

    # Evaluate all candidates
    scored = []
    for p in candidates:
        R, dUH, dXX, idx = ratio_R(p, subspaces)
        scored.append((R, p, dUH, dXX, idx))
        if R > best_R:
            best_R, best_p, best_info = R, p.copy(), (dUH, dXX, idx)

    print(f"  Initial best from {len(candidates)} samples: R = {best_R:.8f} (d_UH={best_info[0]:.6f}, d_XX={best_info[1]:.6f}, dim H={subspaces[best_info[2]][0]})")

    # Sort top candidates and run Powell / Nelder-Mead on logits
    scored.sort(key=lambda x: x[0], reverse=True)
    top_starts = [x[1] for x in scored[:min(25, len(scored))]]
    # Also add random perturbed starts around uniform and sparse
    for _ in range(15):
        top_starts.append(rng.dirichlet(np.full(N, 0.5)))

    def neg_R_from_logits(z):
        z = z - np.max(z)
        e = np.exp(z)
        p = e / np.sum(e)
        R, _, _, _ = ratio_R(p, subspaces)
        return -R

    for s_idx, p0 in enumerate(top_starts):
        z0 = np.log(np.maximum(p0, 1e-8))
        z0 = z0 - z0[0]
        res = minimize(
            neg_R_from_logits,
            z0,
            method="Powell",
            options={"maxiter": 600, "ftol": 1e-10, "xtol": 1e-8},
        )
        z = res.x - np.max(res.x)
        p = np.exp(z)
        p /= p.sum()
        # Also refine with Nelder-Mead if N <= 16
        if N <= 16:
            res2 = minimize(
                neg_R_from_logits,
                res.x,
                method="Nelder-Mead",
                options={"maxiter": 4000, "xatol": 1e-9, "fatol": 1e-11},
            )
            z2 = res2.x - np.max(res2.x)
            p2 = np.exp(z2)
            p2 /= p2.sum()
            if -res2.fun > -res.fun:
                p = p2
        R, dUH, dXX, idx = ratio_R(p, subspaces)
        if R > best_R:
            best_R, best_p, best_info = R, p.copy(), (dUH, dXX, idx)

    # Print best distribution and tying subspaces
    H_X = entropy_bits(best_p)
    print(f"  Optimized best: R = {best_R:.10f}, H(X) = {H_X:.8f}, d_UH = {best_info[0]:.8f}, d_XX = {best_info[1]:.8f}")
    # Print near-optimal subspaces
    ties = []
    for idx, (k, r, coset_ids) in enumerate(subspaces):
        if r == 0:
            H_pi = 0.0
        elif k == 0:
            H_pi = H_X
        else:
            q = np.bincount(coset_ids, weights=best_p, minlength=(1 << r))
            H_pi = entropy_bits(q)
        d_UH = 0.5 * k + H_pi - 0.5 * H_X
        if d_UH <= best_info[0] + 1e-4:
            ties.append((k, d_UH))
    print(f"  Near-optimal subspaces (dim, d_UH): {ties[:10]} (total {len(ties)})")
    nz = np.sort(best_p[best_p > 1e-5])[::-1]
    print(f"  Sorted nonzero weights ({len(nz)}): {np.round(nz, 6)}")
    return best_R, best_p

if __name__ == "__main__":
    for n in [1, 2, 3, 4]:
        optimize_n(n, n_restarts=100 if n <= 3 else 50)
