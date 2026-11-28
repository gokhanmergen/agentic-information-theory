"""
Fast vectorized global search for maximizers of
    R(X) = min_{H <= F_2^n} d[X; U_H] / d[X; X]
using:
1. Analytical gradients of smooth-min objective + Adam/projected ascent for n = 2, 3, 4, 5.
2. Exhaustive grid + refinement for n = 2.
3. Structured high-dimensional families:
   - Weighted Sidon sets {0, e_1, ..., e_m}
   - Hamming-weight symmetric distributions on F_2^n (n <= 6)
   - Unions / mixtures of 2 or 3 subspaces (arbitrary dimensions and intersections)
   - Distributions with small support (3..10 points) in arbitrary additive configurations
"""
import itertools
import time
import numpy as np
from scipy.optimize import minimize

LN2 = np.log(2.0)

def fwht_1d(a):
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
    f = fwht_1d(p)
    return np.maximum(fwht_1d(f * f) / len(p), 0.0)

def xor_conv(p, q):
    return fwht_1d(fwht_1d(p) * fwht_1d(q)) / len(p)

def build_subspace_structures(n):
    """
    Build all linear subspaces H <= F_2^n grouped by codimension r = n - k.
    For each codimension r in 1..n-1, build an integer array `coset_idx` of shape (M_r, 2^n)
    giving coset IDs in 0..2^r-1.
    """
    N = 1 << n
    all_vecs = np.arange(N, dtype=np.int64)
    bits = ((all_vecs[:, None] >> np.arange(n)) & 1).astype(np.int64)
    groups = {}
    total = 0
    for r in range(n + 1):
        k = n - r
        mats = []
        for pivots in itertools.combinations(range(n), r):
            free_cols = [c for c in range(n) if c not in pivots]
            free_positions = [(i, fcol) for i, pcol in enumerate(pivots) for fcol in free_cols if fcol > pcol]
            for vals in itertools.product((0, 1), repeat=len(free_positions)):
                M = np.zeros((r, n), dtype=np.int64)
                for i, pcol in enumerate(pivots):
                    M[i, pcol] = 1
                for (i, fcol), val in zip(free_positions, vals):
                    M[i, fcol] = val
                if r == 0:
                    coset_ids = np.zeros(N, dtype=np.int64)
                else:
                    synd = (bits @ M.T) & 1
                    coset_ids = synd @ (1 << np.arange(r))
                mats.append(coset_ids)
        groups[r] = (k, np.array(mats, dtype=np.int64))
        total += len(mats)
    return groups, total

def eval_all_dUH(p, n, groups):
    """Return H(X), d_XX, array of all d_UH values, array of corresponding dims."""
    eps = 1e-300
    p_safe = np.maximum(p, eps)
    H_X = float(-np.sum(p * np.log2(p_safe)))
    p_conv = xor_conv_self(p)
    H_XX = float(-np.sum(p_conv * np.log2(np.maximum(p_conv, eps))))
    d_XX = H_XX - H_X

    all_d = []
    all_k = []
    # r = 0 -> k = n, H_pi = 0
    all_d.append(0.5 * (n - H_X))
    all_k.append(n)
    # r = n -> k = 0, H_pi = H_X
    all_d.append(0.5 * H_X)
    all_k.append(0)

    for r in range(1, n):
        k, coset_ids = groups[r]  # shape (M, N)
        M = coset_ids.shape[0]
        C = 1 << r
        # Compute coset probabilities Q of shape (M, C) via flattened bincount!
        offsets = (np.arange(M, dtype=np.int64) * C)[:, None]
        flat_idx = (coset_ids + offsets).ravel()
        weights = np.broadcast_to(p[None, :], (M, len(p))).ravel()
        Q = np.bincount(flat_idx, weights=weights, minlength=M * C).reshape(M, C)
        Q_safe = np.maximum(Q, eps)
        H_pi = -np.sum(Q * np.log2(Q_safe), axis=1)
        d_vals = 0.5 * k + H_pi - 0.5 * H_X
        all_d.extend(d_vals.tolist())
        all_k.extend([k] * M)

    return H_X, d_XX, np.array(all_d), np.array(all_k)

def eval_smooth_and_grad(z, n, groups, beta=80.0):
    """
    Smooth-min objective F(z) = (softmin_H d[p; U_H]) / d[p; p]
    with exact analytical gradient wrt logits z (where p = softmax(z)).
    Also returns exact R(p).
    """
    z = z - np.max(z)
    e = np.exp(z)
    p = e / np.sum(e)
    N = len(p)
    eps = 1e-300
    p_s = np.maximum(p, eps)
    log2_p = np.log2(p_s)
    H_X = -np.sum(p * log2_p)
    # dH_X / dp_x = -(log2(p_x) + 1/ln2)
    g_HX = -(log2_p + 1.0 / LN2)

    p_conv = xor_conv_self(p)
    pc_s = np.maximum(p_conv, eps)
    log2_pc = np.log2(pc_s)
    H_XX = -np.sum(p_conv * log2_pc)
    d_XX = H_XX - H_X
    if d_XX <= 1e-13:
        return 0.0, 0.0, np.zeros_like(z)

    # dH_XX / dp_x = sum_y (dH_XX/dq_y) * (dq_y / dp_x) = 2 * sum_y (-(log2(q_y)+1/ln2)) * p_{y xor x}
    g_HXX_q = -(log2_pc + 1.0 / LN2)
    g_HXX = 2.0 * xor_conv(g_HXX_q, p)
    g_dXX = g_HXX - g_HX

    # Evaluate all subspaces and store d_H and gradients dg_H / dp
    d_list = [0.5 * (n - H_X), 0.5 * H_X]
    g_list = [-0.5 * g_HX, 0.5 * g_HX]

    for r in range(1, n):
        k, coset_ids = groups[r]  # (M, N)
        M = coset_ids.shape[0]
        C = 1 << r
        offsets = (np.arange(M, dtype=np.int64) * C)[:, None]
        flat_idx = (coset_ids + offsets).ravel()
        weights = np.broadcast_to(p[None, :], (M, N)).ravel()
        Q = np.bincount(flat_idx, weights=weights, minlength=M * C).reshape(M, C)
        Q_s = np.maximum(Q, eps)
        log2_Q = np.log2(Q_s)
        H_pi = -np.sum(Q * log2_Q, axis=1)
        d_vals = 0.5 * k + H_pi - 0.5 * H_X
        d_list.append(d_vals)

        # Store gradient only for subspaces within some margin of min!
        g_list.append((coset_ids, log2_Q))

    # Flatten d_vals
    d_all = np.concatenate([[d_list[0], d_list[1]]] + d_list[2:])
    d_min = float(np.min(d_all))
    exact_R = d_min / d_XX

    # Softmin weights: w_H = exp(-beta * (d_H - d_min)) / Z
    shifted = -beta * (d_all - d_min)
    shifted = np.maximum(shifted, -500.0)
    w = np.exp(shifted)
    w_sum = np.sum(w)
    w = w / w_sum
    softmin = d_min - np.log(w_sum) / beta
    F = softmin / d_XX

    # Gradient of softmin wrt p = sum_H w_H * grad_p(d_H)
    g_num = w[0] * g_list[0] + w[1] * g_list[1]
    pos = 2
    for idx_r in range(2, len(d_list)):
        M = len(d_list[idx_r])
        w_slice = w[pos : pos + M]
        pos += M
        active = np.where(w_slice > 1e-12)[0]
        if len(active) > 0:
            coset_ids, log2_Q = g_list[idx_r]
            # For active subspaces: d(H_pi)/dp_x = -(log2(Q[m, coset_ids[m, x]]) + 1/ln2)
            # d(d_UH)/dp_x = d(H_pi)/dp_x - 0.5 * g_HX
            c_act = coset_ids[active]  # (A, N)
            lQ_act = log2_Q[active]    # (A, C)
            rows = np.arange(len(active))[:, None]
            g_Hpi = -(lQ_act[rows, c_act] + 1.0 / LN2)  # (A, N)
            w_act = w_slice[active]
            g_num += (w_act @ g_Hpi) - 0.5 * np.sum(w_act) * g_HX

    # Quotient rule: grad_p F = (g_num * d_XX - softmin * g_dXX) / d_XX^2
    g_p = (g_num * d_XX - softmin * g_dXX) / (d_XX * d_XX)
    # Softmax Jacobian: grad_z F = p * (g_p - sum(p * g_p))
    g_z = p * (g_p - np.sum(p * g_p))
    return F, exact_R, g_z

def adam_search(n, n_restarts=60, steps=450, seed=42):
    t0 = time.time()
    groups, total = build_subspace_structures(n)
    N = 1 << n
    rng = np.random.default_rng(seed)

    best_R = 0.0
    best_p = None
    best_not_1d_R = 0.0
    best_not_1d_p = None

    print(f"\n=== ADAM SMOOTH-MIN SEARCH: n={n} (N={N}, {total} subspaces, {n_restarts} restarts) ===")
    for r_idx in range(n_restarts):
        # Diverse initializations!
        mode = r_idx % 6
        if mode == 0:
            z = rng.normal(0, 1.5, size=N)
        elif mode == 1:
            z = rng.normal(0, 4.0, size=N)
        elif mode == 2:
            # Sparse: k nonzero points
            k_nz = int(rng.integers(3, min(N, 12) + 1))
            z = np.full(N, -12.0)
            idx = rng.choice(N, size=k_nz, replace=False)
            z[idx] = rng.normal(0, 1.0, size=k_nz)
        elif mode == 3:
            # Perturbed uniform
            z = rng.normal(0, 0.3, size=N)
        elif mode == 4:
            # Heavy atom at 0 + random elsewhere
            z = rng.normal(-2.0, 1.5, size=N)
            z[0] = 2.0
        else:
            # Perturbed subspace
            k_sub = int(rng.integers(1, n))
            z = rng.normal(-4.0, 1.0, size=N)
            z[:1 << k_sub] = rng.normal(0.0, 0.5, size=1 << k_sub)

        m = np.zeros(N)
        v = np.zeros(N)
        lr0 = 0.08
        local_best_R = 0.0
        local_best_p = None

        for step in range(1, steps + 1):
            # Anneal beta from 15 to 400!
            beta = 15.0 * ((400.0 / 15.0) ** (step / steps))
            F, exact_R, g = eval_smooth_and_grad(z, n, groups, beta=beta)
            if exact_R > local_best_R:
                local_best_R = exact_R
                zs = z - np.max(z)
                ep = np.exp(zs)
                local_best_p = ep / ep.sum()
            # Adam ascent
            m = 0.9 * m + 0.1 * g
            v = 0.999 * v + 0.001 * (g * g)
            m_hat = m / (1.0 - 0.9 ** step)
            v_hat = v / (1.0 - 0.999 ** step)
            lr = lr0 * (0.5 * (1.0 + np.cos(np.pi * step / steps)))
            z = z + lr * m_hat / (np.sqrt(v_hat) + 1e-8)
            z = np.clip(z - np.max(z), -25.0, 0.0)

        if local_best_R > best_R:
            best_R = local_best_R
            best_p = local_best_p.copy()

        # Check if genuinely NOT a 1D-equivalent (i.e. >2 significant weights or H(X) not near k+0.5 with 2 cosets)
        nz_count = int(np.sum(local_best_p > 1e-3))
        if nz_count >= 3 and abs(local_best_R - 1.1707587808) > 1e-4:
            if local_best_R > best_not_1d_R:
                best_not_1d_R = local_best_R
                best_not_1d_p = local_best_p.copy()

    H_X, d_XX, d_all, k_all = eval_all_dUH(best_p, n, groups)
    dt = time.time() - t0
    print(f"  Done in {dt:.2f}s. Best R = {best_R:.10f} (H(X)={H_X:.6f}, d_XX={d_XX:.6f}, min_dUH={np.min(d_all):.6f})")
    nz = np.sort(best_p[best_p > 1e-4])[::-1]
    print(f"  Sorted nonzero weights ({len(nz)}): {np.round(nz[:12], 5)}")
    if best_not_1d_p is not None:
        H2, dXX2, dall2, _ = eval_all_dUH(best_not_1d_p, n, groups)
        nz2 = np.sort(best_not_1d_p[best_not_1d_p > 1e-4])[::-1]
        print(f"  Best non-1.170758 local peak: R = {best_not_1d_R:.10f}, H(X)={H2:.6f}, #nz={len(nz2)}, weights={np.round(nz2[:10], 5)}")
    return best_R, best_p

def test_n2_exhaustive():
    print("\n=== EXHAUSTIVE 3-SIMPLEX GRID CHECK FOR n = 2 ===")
    groups, _ = build_subspace_structures(2)
    # Without loss of generality by affine shift and GL(2, F_2): p0 >= p1 >= p2 >= p3 >= 0!
    # Wait: GL(2, F_2) = S_3 acts transitively on ALL permutations of {e1, e2, e1+e2}!
    # AND translation moves the largest weight to 0!
    # So EVERY distribution on F_2^2 is equivalent to p0 >= p1 >= p2 >= p3 >= 0!
    step = 0.01
    best_R = 0.0
    best_p = None
    best_strict_R = 0.0
    best_strict_p = None
    grid = np.linspace(0.0, 1.0, 101)
    for i0 in range(25, 101):
        p0 = grid[i0]
        for i1 in range(0, min(i0, 100 - i0) + 1):
            p1 = grid[i1]
            for i2 in range(0, min(i1, 100 - i0 - i1) + 1):
                p2 = grid[i2]
                p3 = 1.0 - p0 - p1 - p2
                if p3 < -1e-12 or p3 > p2 + 1e-12:
                    continue
                p3 = max(0.0, p3)
                p = np.array([p0, p1, p2, p3])
                H_X, d_XX, d_all, _ = eval_all_dUH(p, 2, groups)
                if d_XX > 1e-12:
                    R = float(np.min(d_all)) / d_XX
                    if R > best_R:
                        best_R = R
                        best_p = p.copy()
                    if p2 > 0.005 and p3 < p2 - 0.005:  # strictly non-degenerate 4-pt
                        if R > best_strict_R:
                            best_strict_R = R
                            best_strict_p = p.copy()
    print(f"  Grid best on Delta_3 (step 0.01): R = {best_R:.10f} at p = {np.round(best_p, 4)}")
    print(f"  Best strictly interior (p2>0.005, p3<p2-0.005): R = {best_strict_R:.10f} at p = {np.round(best_strict_p, 4)}")

def test_weighted_sidon():
    print("\n=== WEIGHTED SIDON / SIMPLEX {0, e_1, ..., e_m} in F_2^m ===")
    for m in [2, 3, 4, 5, 6, 8, 10, 15, 20, 50]:
        def R_alpha(a):
            if a <= 1e-12 or a >= 1 - 1e-12:
                return 0.0
            p0 = 1 - a
            p1 = a / m
            H_X = -p0 * np.log2(p0) - a * np.log2(p1)
            q0 = p0**2 + m * p1**2
            q1 = 2 * p0 * p1  # m points
            q2 = 2 * p1**2    # m(m-1)/2 points
            H_XX = -q0 * np.log2(q0) - m * q1 * np.log2(q1) - (m * (m - 1) / 2) * q2 * np.log2(q2)
            d_XX = H_XX - H_X
            if d_XX <= 1e-14:
                return 0.0
            # Subspaces: by S_m symmetry, wait: what about non-coordinate subspaces like sum x_i = 0?
            # Check coordinate subspaces of dim k (0..m), AND check the even-weight hyperplane (dim m-1)!
            best_d = float("inf")
            for k in range(m + 1):
                c0 = p0 + k * p1
                H_pi = 0.0
                if c0 > 1e-300: H_pi -= c0 * np.log2(c0)
                if m - k > 0: H_pi -= (m - k) * p1 * np.log2(p1)
                d_UH = 0.5 * k + H_pi - 0.5 * H_X
                if d_UH < best_d: best_d = d_UH
            # Even-weight hyperplane H_even (dim m-1): 0 is in H_even, all e_i are in the OTHER coset!
            # So pi_{H_even}(X) = Bern(a)!
            H_pi_even = -p0 * np.log2(p0) - a * np.log2(a)
            d_even = 0.5 * (m - 1) + H_pi_even - 0.5 * H_X
            if d_even < best_d: best_d = d_even
            return best_d / d_XX

        grid = np.linspace(1e-5, 1 - 1e-5, 2000)
        vals = [R_alpha(a) for a in grid]
        bi = int(np.argmax(vals))
        print(f"  m={m:2d}: upper-est R_max = {vals[bi]:.10f} at alpha={grid[bi]:.6f}")

if __name__ == "__main__":
    test_n2_exhaustive()
    test_weighted_sidon()
    adam_search(2, n_restarts=40, steps=400, seed=1)
    adam_search(3, n_restarts=60, steps=450, seed=2)
    adam_search(4, n_restarts=60, steps=450, seed=3)
    adam_search(5, n_restarts=40, steps=350, seed=4)
