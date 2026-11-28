"""
Systematic search over structured families and symmetric distributions on F_2^n
to find the largest possible ratio R(X) = min_H d[X; U_H] / d[X; X].
"""
import numpy as np
from scipy.optimize import minimize_scalar, minimize

def h2(p):
    p = np.clip(p, 0.0, 1.0)
    res = np.zeros_like(p, dtype=np.float64)
    m = (p > 0) & (p < 1)
    pm = p[m]
    res[m] = -pm * np.log2(pm) - (1 - pm) * np.log2(1 - pm)
    return float(res) if np.ndim(p) == 0 else res

def H_vec(p):
    p = np.asarray(p, dtype=np.float64)
    p = p[p > 1e-300]
    return float(-np.sum(p * np.log2(p)))

# ============================================================
# FAMILY 1: GL(n, F_2)-invariant distributions
# P(0) = 1 - alpha, P(x) = alpha / (2^n - 1) for x != 0.
# Every k-dimensional subspace H has the SAME d[X; U_H]!
# ============================================================
def test_gl_invariant():
    print("=== FAMILY 1: GL(n, F_2)-invariant: P(0)=1-a, P(x!=0)=a/(2^n-1) ===")
    best_overall = (0.0, 0, 0.0)
    for n in [1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 50, 100]:
        N = 2.0 ** n
        def R_alpha(alpha):
            if alpha <= 1e-12 or alpha >= 1.0 - 1e-12:
                return 0.0
            # H(X)
            # P(0) = 1 - alpha, each of N-1 nonzero has alpha/(N-1)
            H_X = h2(alpha) + alpha * np.log2(N - 1)
            # P_{X+X'}(0) = (1-a)^2 + (N-1)*(a/(N-1))^2 = (1-a)^2 + a^2/(N-1)
            p0 = (1 - alpha) ** 2 + (alpha ** 2) / (N - 1)
            beta = 1.0 - p0  # total mass on nonzero elements, uniform on N-1 elements
            H_XX = h2(beta) + beta * np.log2(N - 1)
            d_XX = H_XX - H_X
            if d_XX <= 1e-15:
                return 0.0
            # For any subspace H of dim k (0 <= k <= n):
            # H has 2^k - 1 nonzero elements, so prob(X in H) = (1-a) + a*(2^k - 1)/(N - 1)
            # The other 2^{n-k} - 1 cosets each have 2^k nonzero elements -> mass a*2^k/(N-1) each!
            best_d = float("inf")
            for k in range(n + 1):
                if k == n:
                    H_pi = 0.0
                elif k == 0:
                    H_pi = H_X
                else:
                    # total mass outside H:
                    q_out = alpha * (N - (2.0 ** k)) / (N - 1.0)
                    H_pi = h2(q_out) + q_out * np.log2((2.0 ** (n - k)) - 1.0)
                d_UH = 0.5 * k + H_pi - 0.5 * H_X
                if d_UH < best_d:
                    best_d = d_UH
            return best_d / d_XX

        # Dense grid search + local refinement around peaks
        grid = np.linspace(1e-6, 1 - 1e-6, 4000)
        vals = [R_alpha(a) for a in grid]
        best_i = int(np.argmax(vals))
        lo = grid[max(0, best_i - 5)]
        hi = grid[min(len(grid) - 1, best_i + 5)]
        res = minimize_scalar(lambda a: -R_alpha(a), bounds=(lo, hi), method="bounded")
        R_max = -res.fun
        a_opt = res.x
        # Also check all local maxima on grid
        for i in range(1, len(vals) - 1):
            if vals[i] >= vals[i-1] and vals[i] >= vals[i+1] and vals[i] > R_max - 0.05:
                r2 = minimize_scalar(lambda a: -R_alpha(a), bounds=(grid[i-1], grid[i+1]), method="bounded")
                if -r2.fun > R_max:
                    R_max = -r2.fun
                    a_opt = r2.x
        # Find tying dims
        H_X = h2(a_opt) + a_opt * np.log2(N - 1)
        ds = []
        for k in range(n + 1):
            if k == n:
                H_pi = 0.0
            elif k == 0:
                H_pi = H_X
            else:
                q_out = a_opt * (N - (2.0 ** k)) / (N - 1.0)
                H_pi = h2(q_out) + q_out * np.log2((2.0 ** (n - k)) - 1.0)
            ds.append((k, 0.5 * k + H_pi - 0.5 * H_X))
        min_d = min(d for _, d in ds)
        ties = [k for k, d in ds if d <= min_d + 1e-6]
        print(f"  n={n:3d}: R_max = {R_max:.10f} at alpha = {a_opt:.8f}, H(X)={H_X:.6f}, tying dims={ties}")
        if R_max > best_overall[0]:
            best_overall = (R_max, n, a_opt)
    print(f"  >>> Best GL(n)-invariant overall: R = {best_overall[0]:.10f} at n={best_overall[1]}, alpha={best_overall[2]:.8f}")

# ============================================================
# FAMILY 2: Two-parameter GL(n) x GL(m) or subspace + complement
# X = w0 * delta_0 + w1 * U_{H0 \ {0}} + w2 * U_{F_2^n \ H0}
# ============================================================
def test_three_level_nested():
    print("\n=== FAMILY 2: 3-level nested (dim 0, dim k, dim n) for small finite (k, n) ===")
    for (k, n) in [(1, 2), (1, 3), (2, 3), (1, 4), (2, 4), (3, 4), (2, 5), (3, 6)]:
        N = 1 << n
        K = 1 << k
        # Just test a fine grid on (w0, w1, w2)
        # Wait: subspaces can intersect H0 in dim j <= min(k, d).
        # Let's compute exact d[X; U_H] over all possible (d = dim H, j = dim(H cap H0))!
        # Valid (d, j): 0 <= j <= k, 0 <= d - j <= n - k.
        valid_dj = [(d, j) for d in range(n + 1) for j in range(max(0, d - (n - k)), min(k, d) + 1)]

        def eval_w(w1, w2):
            w0 = 1.0 - w1 - w2
            if w0 < 0 or w1 < 0 or w2 < 0:
                return 0.0
            # pmf: p0 = w0 on {0}, p1 = w1/(K-1) on H0\{0}, p2 = w2/(N-K) on F_2^n\H0
            p0 = w0
            p1 = w1 / (K - 1) if K > 1 else 0.0
            p2 = w2 / (N - K)
            # H(X)
            H_X = 0.0
            if p0 > 1e-300: H_X -= p0 * np.log2(p0)
            if p1 > 1e-300: H_X -= (K - 1) * p1 * np.log2(p1)
            if p2 > 1e-300: H_X -= (N - K) * p2 * np.log2(p2)
            # X + X':
            # On 0: p0^2 + (K-1)*p1^2 + (N-K)*p2^2
            q0 = p0**2 + (K - 1) * (p1**2) + (N - K) * (p2**2)
            # On each x in H0 \ {0}: 2*p0*p1 + (K-2)*p1^2 + (N-K)*p2^2
            q1 = 2 * p0 * p1 + (K - 2) * (p1**2) + (N - K) * (p2**2)
            # On each x in F_2^n \ H0: 2*p0*p2 + 2*(K-1)*p1*p2 + (N-2K)*p2^2
            q2 = 2 * p0 * p2 + 2 * (K - 1) * p1 * p2 + (N - 2 * K) * (p2**2)
            H_XX = 0.0
            if q0 > 1e-300: H_XX -= q0 * np.log2(q0)
            if q1 > 1e-300: H_XX -= (K - 1) * q1 * np.log2(q1)
            if q2 > 1e-300: H_XX -= (N - K) * q2 * np.log2(q2)
            d_XX = H_XX - H_X
            if d_XX <= 1e-13:
                return 0.0

            best_d = float("inf")
            for (d, j) in valid_dj:
                # Cosets of H in F_2^n: total 2^{n-d}.
                # Cosets intersecting H0: there are 2^{k-j} such cosets.
                # - The zero coset H has 1 point at 0, (2^j - 1) points in H0\{0}, and (2^d - 2^j) points in F_2^n\H0.
                # - Each of the (2^{k-j} - 1) other cosets in H0 + H has 2^j points in H0\{0}, and (2^d - 2^j) points in F_2^n\H0.
                # - Each of the (2^{n-d} - 2^{k-j}) cosets outside H0 + H has 2^d points in F_2^n\H0.
                c0 = p0 + ((1 << j) - 1) * p1 + ((1 << d) - (1 << j)) * p2
                n1 = (1 << (k - j)) - 1
                c1 = (1 << j) * p1 + ((1 << d) - (1 << j)) * p2
                n2 = (1 << (n - d)) - (1 << (k - j))
                c2 = (1 << d) * p2
                H_pi = 0.0
                if c0 > 1e-300: H_pi -= c0 * np.log2(c0)
                if n1 > 0 and c1 > 1e-300: H_pi -= n1 * c1 * np.log2(c1)
                if n2 > 0 and c2 > 1e-300: H_pi -= n2 * c2 * np.log2(c2)
                d_UH = 0.5 * d + H_pi - 0.5 * H_X
                if d_UH < best_d:
                    best_d = d_UH
            return best_d / d_XX

        # Grid + Nelder-Mead
        best_R = 0.0
        best_pt = None
        for w1 in np.linspace(0.0, 1.0, 81):
            for w2 in np.linspace(0.0, 1.0 - w1, 81):
                r = eval_w(w1, w2)
                if r > best_R:
                    best_R = r
                    best_pt = (w1, w2)
        res = minimize(lambda x: -eval_w(x[0], x[1]), best_pt, method="Nelder-Mead",
                       options={"xatol": 1e-10, "fatol": 1e-12, "maxiter": 5000})
        if -res.fun > best_R:
            best_R = -res.fun
            best_pt = tuple(res.x)
        w1, w2 = best_pt
        w0 = 1 - w1 - w2
        print(f"  (k={k}, n={n}): R_max = {best_R:.10f} at (w0,w1,w2)=({w0:.6f}, {w1:.6f}, {w2:.6f})")

# ============================================================
# FAMILY 3: Uniform distributions on subsets A <= F_2^n
# ============================================================
def test_subsets_and_codes():
    print("\n=== FAMILY 3: Uniform distributions on structured subsets A <= F_2^n ===")
    from explore_lower_bounds import enumerate_subspaces, ratio_R
    for n in [2, 3, 4, 5]:
        subs = enumerate_subspaces(n)
        N = 1 << n
        best = (0.0, "")
        # Hamming balls of radius r
        weights = np.array([bin(x).count("1") for x in range(N)])
        for r in range(n + 1):
            p = (weights <= r).astype(float)
            p /= p.sum()
            R, dUH, dXX, idx = ratio_R(p, subs)
            if R > best[0]: best = (R, f"Hamming ball r={r} (|A|={int((weights<=r).sum())})")
        # Hamming spheres of weight w
        for w in range(1, n):
            p = (weights == w).astype(float)
            p /= p.sum()
            R, dUH, dXX, idx = ratio_R(p, subs)
            if R > best[0]: best = (R, f"Hamming sphere w={w} (|A|={int((weights==w).sum())})")
        # Subspace + t extra points (t = 1, 2, 3, ...)
        for k in range(1, n):
            K = 1 << k
            for t in range(1, min(K, N - K) + 1):
                p = np.zeros(N)
                p[:K + t] = 1.0
                p /= p.sum()
                R, dUH, dXX, idx = ratio_R(p, subs)
                if R > best[0]: best = (R, f"Subspace dim {k} + {t} pts (|A|={K+t})")
            # Subspace minus t points
            for t in range(1, min(K - 1, 8)):
                p = np.zeros(N)
                p[:K - t] = 1.0
                p /= p.sum()
                R, dUH, dXX, idx = ratio_R(p, subs)
                if R > best[0]: best = (R, f"Subspace dim {k} - {t} pts (|A|={K-t})")
        # Random subsets of every size
        rng = np.random.default_rng(123 + n)
        for m in range(3, min(N, 25)):
            for _ in range(150):
                idx_s = rng.choice(N, size=m, replace=False)
                p = np.zeros(N)
                p[idx_s] = 1.0 / m
                R, dUH, dXX, idx = ratio_R(p, subs)
                if R > best[0]: best = (R, f"Random subset |A|={m}")
        print(f"  n={n}: best uniform-on-subset R = {best[0]:.10f} ({best[1]})")

if __name__ == "__main__":
    test_gl_invariant()
    test_three_level_nested()
    test_subsets_and_codes()
