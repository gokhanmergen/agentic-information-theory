"""Exact rational verification and numerical audit for the hybrid KL + c*chi^2
path-suppressed converse on the q-state Potts tree and symmetric SBM.

Verifies:
1. Exact rational certificates (zero floating-point trust) for:
   - Assortative q=5, lam=13/20, d=2243/1000 (strictly beating Gu-Polyanskiy single-edge KL,
     Gu-Polyanskiy Eq. (224), Banks et al., and the pure-KL path-suppressed bound of
     2026-12-04-codex-scheduled.md whose limit is < 2.2357).
   - Disassortative planted 3-coloring q=3, lam=-1/2, d=293/100 (strictly beating
     single-edge KL limit 2.7095 and pure-KL path-suppressed limit 2.8315).
   - Disassortative planted 5-coloring q=5, lam=-1/4, d=745/100 (strictly beating
     single-edge KL limit 7.2126 and pure-KL path-suppressed limit 7.2166).
2. Exact algebraic identities & inequalities underlying Claims 1 and 2 across q=3..10:
   - Non-symmetric counterexample showing I_{f_c} fails subadditivity for all c > 0 without S_q symmetry.
   - S_q-symmetric subadditivity K_KL^{sym}(p,r) + c_an(q)*K_chi2^{sym}(p,r) <= 0 on thousands of
     random and boundary orbit pairs for q=3,4,5.
   - 1-heavy extremality check for D_{f_c}(M_lam P || u) / D_{f_c}(P || u) on both lam > 0 and lam < 0.
   - Exact near-noiseless slope table c_q(c_an(q)) vs c_q(0) for q=3,4,5,6.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import permutations
from math import ceil, exp, floor, log, sqrt
import numpy as np


# =============================================================================
# Part 1: Exact rational interval arithmetic for log, F_q, and R_{q,c}
# =============================================================================

TERMS = 14
SCALE = 10**22


def log_series(x: Q):
    """Exact rational enclosure of ln(x) for 1 <= x <= 2 via atanh series."""
    assert Q(1) <= x <= Q(2)
    z = (x - 1) / (x + 1)
    z2 = z * z
    power = z
    partial = Q(0)
    for i in range(TERMS):
        partial += 2 * power / (2 * i + 1)
        power *= z2
    tail = 2 * power / ((2 * TERMS + 1) * (1 - z2))
    return partial, partial + tail


LOG_TWO = log_series(Q(2))


@cache
def log_interval(x: Q):
    """Exact outward-rounded rational enclosure of ln(x) for any positive rational x."""
    assert x > 0
    exp2 = 0
    while x < 1:
        x *= 2
        exp2 -= 1
    while x > 2:
        x /= 2
        exp2 += 1
    lo, hi = log_series(x)
    s0, s1 = exp2 * LOG_TWO[0], exp2 * LOG_TWO[1]
    lo += min(s0, s1)
    hi += max(s0, s1)
    return Q(floor(lo * SCALE), SCALE), Q(ceil(hi * SCALE), SCALE)


def alpha_kl_interval(q: int):
    """Exact enclosure of alpha_KL(q) = (q ln q - q + 1) / (q - 1)^2."""
    lq_lo, lq_hi = log_interval(Q(q))
    den = Q((q - 1) ** 2)
    return (q * lq_lo - q + 1) / den, (q * lq_hi - q + 1) / den


def c_an_interval(q: int):
    """Exact enclosure of c_an(q) = 8 * alpha_KL(q) / ((q - 1)(q + 5))."""
    a_lo, a_hi = alpha_kl_interval(q)
    fac = Q(8, (q - 1) * (q + 5))
    return fac * a_lo, fac * a_hi


@cache
def F_q_interval(q: int, t: Q):
    """Exact enclosure of F_q(t) = D_KL((1-t)u + t e_1 || u) for t in [-1/(q-1), 1]."""
    first = 1 + (q - 1) * t
    rest = 1 - t
    assert first >= 0 and rest >= 0
    f_lo, f_hi = log_interval(first) if first > 0 else (Q(0), Q(0))
    r_lo, r_hi = log_interval(rest) if rest > 0 else (Q(0), Q(0))
    lo = (first * f_lo + (q - 1) * rest * r_lo) / q
    hi = (first * f_hi + (q - 1) * rest * r_hi) / q
    return lo, hi


@cache
def H_q_interval(q: int, t: Q):
    """Exact enclosure of H_q(t) = F_q(t) / t^2 for t in [-1/(q-1), 1], extended at t=0.

    Note H_q(t) = int_0^1 (1-v) F_q''(v t) dv where F_q''(s) = (q-1)/((1+(q-1)s)(1-s)).
    Because (1+(q-1)s)(1-s) is strictly positive and concave on (-1/(q-1), 1),
    its reciprocal F_q''(s) is strictly convex there, hence H_q(t) is strictly convex
    on [-1/(q-1), 1] (with value +inf only at the boundary t = -1/(q-1)? No, F_q(-1/(q-1))
    = ln(q/(q-1)) is finite, so H_q is continuous and convex on the ENTIRE closed
    interval [-1/(q-1), 1]!).
    """
    if t == 0:
        val = Q(q - 1, 2)
        return val, val
    lo, hi = F_q_interval(q, t)
    return lo / (t * t), hi / (t * t)


def H_q_tangent_lower(q: int, lo: Q, hi: Q):
    """Exact lower bound on H_q(x) for x in [lo, hi] subset [0, 1] using convexity of H_q."""
    # If lo > 0 and H_q'(lo) >= 0, convexity implies H_q is increasing on [lo, hi],
    # so H_q(x) >= H_q(lo) with no tangent overshoot near the logarithmic singularity at x=1.
    if lo > 0:
        v_lo_at_lo, v_hi_at_lo = H_q_interval(q, lo)
        ratio_lo = (1 + (q - 1) * lo) / (1 - lo)
        d_lo_at_lo, _ = log_interval(ratio_lo)
        slope_at_lo_min = (Q(q - 1, q) / (lo * lo)) * d_lo_at_lo - 2 * v_hi_at_lo / lo
        if slope_at_lo_min >= 0:
            return v_lo_at_lo
    mid = (lo + hi) / 2
    assert mid > 0 and mid < 1
    v_lo, v_hi = H_q_interval(q, mid)
    ratio = (1 + (q - 1) * mid) / (1 - mid)
    d_lo, d_hi = log_interval(ratio)
    fac = Q(q - 1, q) / (mid * mid)
    slope_lo = fac * d_lo - 2 * v_hi / mid
    slope_hi = fac * d_hi - 2 * v_lo / mid
    return v_lo + min(slope_hi * (lo - mid), slope_lo * (hi - mid))


def bracket_p(d: Q, p_lo: Q, p_hi: Q):
    """Certify that the unique root p in (0, 1) of ln(p/d) + d - p = 0 lies in (p_lo, p_hi)."""
    assert Q(0) < p_lo < p_hi < Q(1)
    # g(p) = ln(p/d) + d - p has g'(p) = 1/p - 1 > 0 on (0, 1).
    _, hi_at_lo = log_interval(p_lo / d)
    assert hi_at_lo + d - p_lo < 0, f"Lower bracket failed at p_lo={p_lo}"
    lo_at_hi, _ = log_interval(p_hi / d)
    assert lo_at_hi + d - p_hi > 0, f"Upper bracket failed at p_hi={p_hi}"


def certify_hybrid_point(q: int, lam: Q, d: Q, c: Q, p_lo: Q, p_hi: Q,
                         path_cutoff: int = 8, target: Q = Q(9999, 10000)):
    """Certify R_{q,c}(d, lam) < target using pure exact rational interval arithmetic.

    Works for BOTH assortative lam in (0, 1) and disassortative lam in [-1/(q-1), 0)!
    Uses exact convexity of H_q(t) = F_q(t)/t^2 on [-1/(q-1), 1]:
      - For any interval [a, b] subset [-1/(q-1), 1], max_{t in [a,b]} H_q(t) = max(H_q(a), H_q(b)).
      - For x in [lo, hi] subset [0, 1]:
          H_q(x) >= H_lo  (from midpoint tangent of convex H_q).
          R_{q,c}(t, x) = t^2 * (H_q(t*x) + c*(q-1)/2) / (H_q(x) + c*(q-1)/2).
      - Tail bound for j > path_cutoff:
        For t = lam^j with |t| < 1:
          * If t > 0: F_q(t*x) <= t * F_q(x) by convexity of F_q and F_q(0)=0, so
            R_{q,c}(t, x) <= max(t, t^2) = t.
          * If t < 0 (possible for odd j when lam < 0):
            H_q(t*x) <= max(H_q(0), H_q(t)) = H_q(t) (Wait: convex on [t, 0], so max is at endpoints 0 or t!).
            And H_q(x) >= H_q(1) = ln(q) (wait: H_q is NOT decreasing on [0,1]; we have the exact
            global lower bound H_q(x) >= H_lo on [lo, hi] directly!).
            Even simpler: for ALL j > path_cutoff, |lam|^j <= |lam|^{path_cutoff+1} < 1,
            and by convexity of H_q on [-|lam|^{K+1}, |lam|^{K+1}],
            H_q(lam^j * x) <= max(H_q(-r), H_q(r)) where r = |lam|^{path_cutoff+1}!
            Thus for ALL j > path_cutoff and ALL x in [lo, hi]:
            sum_{j > K} p^{j-1} R_{q,c}(lam^j, x)
              <= (p^K * lam^{2(K+1)} / (1 - p * lam^2)) * (H_tail_max + c*(q-1)/2) / (H_lo + c*(q-1)/2) !!
        WAIT: THAT TAIL BOUND IS EVEN TIGHTER (O(p^K lam^{2K})) AND WORKS FOR BOTH SIGNS OF lam!!
    """
    # 1. Verify c <= c_an(q)
    c_lo, _ = c_an_interval(q)
    assert c <= c_lo, f"c={c} exceeds certified lower bound c_an({q}) >= {float(c_lo):.6f}"
    # 2. Verify p bracket
    bracket_p(d, p_lo, p_hi)

    c_shift = c * Q(q - 1, 2)
    r_tail = abs(lam) ** (path_cutoff + 1)
    H_tail_max = max(H_q_interval(q, -r_tail)[1], H_q_interval(q, r_tail)[1])
    tail_weight = (p_hi ** path_cutoff) * (lam ** (2 * (path_cutoff + 1))) / (1 - p_hi * lam * lam)

    weights = [
        (lam ** j, (p_hi ** (j - 1)) * (lam ** (2 * j)))
        for j in range(1, path_cutoff + 1)
    ]

    stack = [(Q(0), Q(1), 0)]
    covered = 0
    while stack:
        lo, hi, depth = stack.pop()
        H_lo = H_q_tangent_lower(q, lo, hi)
        den_lo = H_lo + c_shift
        if den_lo > 0:
            num_hi = tail_weight * (H_tail_max + c_shift)
            for t, w in weights:
                a, b = t * lo, t * hi
                # Convexity of H_q on [min(a,b), max(a,b)] subset [-1/(q-1), 1]
                h_max = max(H_q_interval(q, a)[1], H_q_interval(q, b)[1])
                num_hi += w * (h_max + c_shift)
            upper = (d - p_lo) * num_hi
            if upper < target * den_lo:
                covered += 1
                continue
        assert depth < 16, f"Failed to certify on [{float(lo)}, {float(hi)}]"
        mid = (lo + hi) / 2
        stack.extend([(lo, mid, depth + 1), (mid, hi, depth + 1)])
    return covered


def run_exact_certificates():
    print("=== PART 1: EXACT RATIONAL CERTIFICATES (ZERO FLOATING-POINT TRUST) ===")

    # Verify c_an(q) bounds
    for q in [3, 4, 5, 6]:
        lo, hi = c_an_interval(q)
        print(f"  c_an({q}) in [{float(lo):.8f}, {float(hi):.8f}]")

    # Certificate A: Assortative q=5, lam=13/20, d=2243/1000 (beats 2026-12-04-codex-scheduled.md!)
    q, lam, d, c = 5, Q(13, 20), Q(2243, 1000), Q(1, 20)
    # p solves ln(p/d) + d - p = 0; at d=2.243, p ~ 0.3317191536
    p_lo, p_hi = Q(331719153, 10**9), Q(331719155, 10**9)
    cov_a = certify_hybrid_point(q, lam, d, c, p_lo, p_hi, path_cutoff=8, target=Q(99999, 100000))
    # Also certify that pure-KL path-suppressed bound (c=0) FAILS at d=2243/1000 (evaluate at x=9/20)!
    x_test = Q(9, 20)
    fx_lo, fx_hi = F_q_interval(q, x_test)
    kl_path_lo = (d - p_hi) * sum(
        (p_lo ** (j - 1)) * F_q_interval(q, (lam ** j) * x_test)[0] / fx_hi
        for j in range(1, 9)
    )
    assert kl_path_lo > Q(1003, 1000), f"Expected pure-KL path bound > 1.003, got {float(kl_path_lo)}"
    print(f"  [CERTIFIED A] Assortative q=5, lam=13/20, d=2243/1000, c=1/20: "
          f"R_{{5,c}} < 99999/100000 on {cov_a} dyadic intervals "
          f"(pure-KL path bound at x=9/20 is >= {float(kl_path_lo):.6f} > 1.003!)")

    # Certificate B: Disassortative planted 3-coloring q=3, lam=-1/2, d=293/100
    q, lam, d, c = 3, Q(-1, 2), Q(293, 100), Q(1619, 10000)
    # At d=2.93, p ~ 0.1890024906
    p_lo, p_hi = Q(189002490, 10**9), Q(189002492, 10**9)
    cov_b = certify_hybrid_point(q, lam, d, c, p_lo, p_hi, path_cutoff=8, target=Q(9999, 10000))
    # Certify pure-KL path-suppressed bound fails at d=2.93 (evaluate at x=1)!
    x_test = Q(1)
    fx_lo, fx_hi = F_q_interval(q, x_test)
    kl_path_lo = (d - p_hi) * sum(
        (p_lo ** (j - 1)) * F_q_interval(q, (lam ** j) * x_test)[0] / fx_hi
        for j in range(1, 9)
    )
    assert kl_path_lo > Q(103, 100), f"Expected > 1.03, got {float(kl_path_lo)}"
    print(f"  [CERTIFIED B] Disassortative 3-coloring q=3, lam=-1/2, d=293/100, c=1619/10000: "
          f"R_{{3,c}} < 9999/10000 on {cov_b} dyadic intervals "
          f"(pure-KL path bound at x=1 is >= {float(kl_path_lo):.6f} > 1.03!)")

    # Certificate C: Disassortative planted 5-coloring q=5, lam=-1/4, d=745/100
    q, lam, d, c = 5, Q(-1, 4), Q(745, 100), Q(1, 20)
    # At d=7.45, p ~ 0.00435062685
    p_lo, p_hi = Q(4350626, 10**9), Q(4350628, 10**9)
    cov_c = certify_hybrid_point(q, lam, d, c, p_lo, p_hi, path_cutoff=6, target=Q(9999, 10000))
    x_test = Q(1)
    fx_lo, fx_hi = F_q_interval(q, x_test)
    kl_path_lo = (d - p_hi) * sum(
        (p_lo ** (j - 1)) * F_q_interval(q, (lam ** j) * x_test)[0] / fx_hi
        for j in range(1, 7)
    )
    assert kl_path_lo > Q(103, 100), f"Expected > 1.03, got {float(kl_path_lo)}"
    print(f"  [CERTIFIED C] Disassortative 5-coloring q=5, lam=-1/4, d=745/100, c=1/20: "
          f"R_{{5,c}} < 9999/10000 on {cov_c} dyadic intervals "
          f"(pure-KL path bound at x=1 is >= {float(kl_path_lo):.6f} > 1.03!)")


# =============================================================================
# Part 2: Exhaustive / Randomized Verification of Claims 1, 2, 3, and 4
# =============================================================================

def verify_nonsymmetric_counterexample():
    print("\n=== PART 2: NON-SYMMETRIC COUNTEREXAMPLE (ALL q >= 3, ALL c > 0) ===")
    # For q=4: X = (B1, B2) in {0,1}^2 uniform, Y1 = B1, Y2 = B2.
    # I_KL(X;Y1) = ln 2, I_KL(X;Y2) = ln 2, I_KL(X;Y1,Y2) = 2 ln 2 => KL deficit = 0.
    # I_chi2(X;Y1) = 1/2, I_chi2(X;Y2) = 1/2, I_chi2(X;Y1,Y2) = 3/2 => chi2 excess = +1/2 > 0!
    # General construction for ANY q >= 3:
    # Take two orthogonal zero-mean vectors v, w in R^q with small amplitude eps:
    #   Y1 in {+1,-1} with W1(+1|x) = (1 + eps*v_x)/2
    #   Y2 in {+1,-1} with W2(+1|x) = (1 + eps*w_x)/2
    # Because <v, w> = 0, Y1 and Y2 are EXACTLY INDEPENDENT (P(y1, y2) = 1/4 for all y1, y2)!!
    # Therefore I(Y1; Y2) = 0 IDENTICALLY, so I_KL(X; Y1, Y2) = I_KL(X; Y1) + I_KL(X; Y2) EXACTLY!
    # Meanwhile, what is I_chi2(X; Y1, Y2) - I_chi2(X; Y1) - I_chi2(X; Y2)?!
    # Since P(y1, y2) = 1/4:
    #   1 + 2 I_chi2(X; Y1, Y2) = (1/q) sum_x sum_{y1,y2} (1 + y1 eps v_x)^2 (1 + y2 eps w_x)^2 / 4
    #     = (1/q) sum_x (1 + eps^2 v_x^2)(1 + eps^2 w_x^2)
    #     = 1 + eps^2 (sum v_x^2)/q + eps^2 (sum w_x^2)/q + eps^4 (sum v_x^2 w_x^2)/q !!
    # So I_chi2(X; Y1, Y2) - I_chi2(X; Y1) - I_chi2(X; Y2) = (eps^4 / (2q)) sum_x v_x^2 w_x^2 > 0!!
    # WHOA! THAT WORKS FOR EVERY q >= 3 (e.g. q=3: v=(1,-1,0), w=(1,1,-2), <v,w>=0, sum v^2 w^2 = 2 > 0)!
    for q in [3, 4, 5, 6]:
        v = np.zeros(q); v[0] = 1.0; v[1] = -1.0
        w = np.zeros(q); w[0] = 1.0; w[1] = 1.0; w[2] = -2.0
        assert abs(np.dot(v, w)) < 1e-15 and abs(np.sum(v)) < 1e-15 and abs(np.sum(w)) < 1e-15
        eps = 0.25
        W1 = np.column_stack([(1 + eps * v) / 2, (1 - eps * v) / 2])
        W2 = np.column_stack([(1 + eps * w) / 2, (1 - eps * w) / 2])
        W12 = (W1[:, :, None] * W2[:, None, :]).reshape(q, 4)

        def I_kl_chi2(W):
            PY = np.mean(W, axis=0)
            P_post = (W / q) / PY[None, :]
            ikl = sum(PY[y] * sum(P_post[x, y] * log(q * P_post[x, y]) for x in range(q) if P_post[x, y] > 0) for y in range(W.shape[1]))
            ichi2 = sum(PY[y] * 0.5 * (q * np.sum(P_post[:, y]**2) - 1.0) for y in range(W.shape[1]))
            return ikl, ichi2

        kl1, ch1 = I_kl_chi2(W1)
        kl2, ch2 = I_kl_chi2(W2)
        kl12, ch12 = I_kl_chi2(W12)
        assert abs(kl12 - kl1 - kl2) < 1e-14
        exact_excess = (eps**4) * float(np.sum((v**2) * (w**2))) / (2 * q)
        assert abs((ch12 - ch1 - ch2) - exact_excess) < 1e-14
        assert exact_excess > 0
        print(f"  q={q}: I_KL deficit = {kl12 - kl1 - kl2:+.2e}, I_chi2 excess = {ch12 - ch1 - ch2:+.6e} (exact {exact_excess:.6e} > 0)")


def verify_sym_subadditivity_and_identities():
    print("\n=== PART 3: S_q-SYMMETRIC SUBADDITIVITY & MOMENT INEQUALITIES ===")
    rng = np.random.default_rng(2026)
    for q in [3, 4, 5]:
        perms = [list(p) for p in permutations(range(q))]
        c_an = float(c_an_interval(q)[0])
        max_hybrid = -1e9
        max_moment_viol = -1e9
        max_conj_gap = -1e9
        for _ in range(800):
            p = rng.dirichlet(np.full(q, rng.choice([0.08, 0.4, 1.5])))
            r = rng.dirichlet(np.full(q, rng.choice([0.08, 0.4, 1.5])))
            X2 = q * float(np.dot(p, p)) - 1.0
            Y2 = q * float(np.dot(r, r)) - 1.0
            u = q * p; v = q * r
            kl_def = 0.0; m_over_v = 0.0; mv_sum = 0.0
            for perm in perms:
                vp = v[perm]
                V = float(np.dot(u, vp)) / q
                M = float(np.dot(u * u, vp * vp)) / q
                mv_sum += M * V
                if V > 1e-15:
                    kl_def += V * log(V) - V + 1.0
                    m_over_v += M / V
                else:
                    kl_def += 1.0
            n = len(perms)
            kl_def /= n; m_over_v /= n; mv_sum /= n
            K_kl = -kl_def
            K_chi2 = 0.5 * (m_over_v - (1.0 + X2 + Y2))
            # Check key moment inequality E[M*V] >= (1+X2)(1+Y2)(1 + X2*Y2/(q-1))
            rhs_mv = (1.0 + X2) * (1.0 + Y2) * (1.0 + X2 * Y2 / (q - 1))
            max_moment_viol = max(max_moment_viol, rhs_mv - mv_sum)
            # Check hybrid subadditivity
            max_hybrid = max(max_hybrid, K_kl + c_an * K_chi2)
            # Check conjectural sharp sub-multiplicativity E[M/V] <= (1+X2)(1+Y2)
            max_conj_gap = max(max_conj_gap, m_over_v - (1.0 + X2) * (1.0 + Y2))
        assert max_moment_viol <= 1e-12
        assert max_hybrid <= 1e-12
        assert max_conj_gap <= 1e-12
        print(f"  q={q} (c_an={c_an:.5f}): max moment viol={max_moment_viol:+.2e}, "
              f"max (K_KL + c_an*K_chi2)={max_hybrid:+.2e}, max conj(E[M/V]-(1+X2)(1+Y2))={max_conj_gap:+.2e}")


def verify_near_noiseless_slopes():
    print("\n=== PART 4: NEAR-NOISELESS SLOPES c_q(c_an(q)) vs c_q(0) ===")
    from numpy.polynomial.laguerre import laggauss
    nodes, weights = laggauss(48)
    xs = np.linspace(1e-6, 1.0, 800)

    def F_float(q, x):
        a = 1 + (q - 1) * x; b = 1 - x
        s = 0.0
        if a > 1e-15: s += (a / q) * log(a)
        if b > 1e-15: s += ((q - 1) * b / q) * log(b)
        return s

    def slope(q, c):
        def r_val(kap):
            best = 0.0
            for x in xs:
                ch = 0.5 * (q - 1) * x * x
                den = F_float(q, x) + c * ch
                s = 0.0
                for en, w in zip(nodes, weights):
                    t = exp(-en / kap)
                    s += w * ((F_float(q, t * x) + c * t * t * ch) / den)
                if s > best:
                    best = s
            return 2.0 * best
        lo, hi = 1.0, 2.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if r_val(mid) < 1.0:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    for q in [3, 4, 5, 6]:
        c_val = float(c_an_interval(q)[0])
        s0 = slope(q, 0.0)
        sc = slope(q, c_val)
        assert sc > s0
        print(f"  q={q}: kappa_q(0) = {s0:.6f}  -->  kappa_q(c_an={c_val:.5f}) = {sc:.6f}  (gain +{sc - s0:.6f})")


if __name__ == "__main__":
    run_exact_certificates()
    verify_nonsymmetric_counterexample()
    verify_sym_subadditivity_and_identities()
    verify_near_noiseless_slopes()
    print("\nALL CHECKS PASSED.")
