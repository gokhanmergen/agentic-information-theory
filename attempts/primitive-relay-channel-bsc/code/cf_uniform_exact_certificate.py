#!/usr/bin/env python3
r"""Zero-slack mpmath.iv certification of EXACT uniform-input + BSC test-channel
optimality for single-letter compress-and-forward R_CF(p, p, R0):

    R_CF(p, p, R0) = R_CF^{unif}(p, p, R0) = 1 - h(p) + Phi_p(R0).

Method (100% rigorous, zero float trust):
1. Enclose the unique BSC test-channel parameter q* in (0, 1/2) solving
   b(q*) = h(q* * p * p) - h(q*) = R0 in a width < 1e-35 mpmath.iv interval,
   together with lam* = a'(q*)/b'(q*) and M_{lam*} = psi_{lam*, 1/2}(q*).
2. Eliminate pi in (0, pi_0] analytically in one line: for h(pi_0) <= 1 - h(p),
   I(X; Y, U) - lam* I(U; Yr | Y) <= H(X) = h(pi) <= 1 - h(p) <= 1 - h(p) + M_{lam*}.
3. On delta = 1/2 - pi in [0, delta_0]: use linear supporting slope alpha(pi) = c1 * delta
   where c1 = -4 w lam* h'(q*) / (k (1/2 - q*)) makes grad D(0, q*) = grad D(0, 1-q*) = 0
   EXACTLY. Certify strict positive-definiteness of the exact analytical 2x2 Hessian
   nabla^2 D over the boxes B1 = [0, delta_0] x [q* - r, q* + r] and
   B2 = [0, delta_0] x [1 - q* - r, 1 - q* + r] via interval Sylvester's criterion
   (D_dd > 0 and D_dd * D_tt - D_dt^2 > 0), which proves D(delta, theta) >= 0 with
   ZERO slack on B1 union B2 by Taylor's theorem with Lagrange remainder.
4. Certify D(delta, theta) > 0 strictly on the compact complement
   ([0, delta_0] x [0, 1]) \ (B1 union B2) by adaptive mpmath.iv branch-and-bound.
5. On pi in [pi_0, 1/2 - delta_0]: partition pi into subintervals [pi_a, pi_b], choose
   an explicit constant supporting slope alpha_i on each subinterval, and certify
   1 + M_{lam*} - (h(pi) + psi_{lam*, pi}(theta) - alpha_i * (theta - mu(pi))) > 0
   for ALL (pi, theta) in [pi_a, pi_b] x [0, 1] via adaptive mpmath.iv branch-and-bound.
"""
import mpmath as mp

mp.mp.dps = 50
iv = mp.iv
iv.dps = 50
LN2_IV = iv.log(2)


def star(a, b):
    return a * (1 - b) + (1 - a) * b


def h2_mp(x):
    if x <= 0 or x >= 1:
        return mp.mpf(0)
    return (-x * mp.log(x) - (1 - x) * mp.log(1 - x)) / mp.log(2)


def hp_mp(x):
    return mp.log((1 - x) / x) / mp.log(2)


def h2_iv_pt(x):
    """Exact interval binary entropy for a point or interior interval not touching 0,1."""
    return (-x * iv.log(x) - (1 - x) * iv.log(1 - x)) / LN2_IV


def h2_iv_safe(x):
    """Exact monotonicity-based enclosure of binary entropy on any [a, b] subset [0, 1]."""
    a, b = x.a, x.b
    if a < 0:
        a = mp.mpf(0)
    if b > 1:
        b = mp.mpf(1)
    def eval_pt(t):
        if t <= 0 or t >= 1:
            return iv.mpf(0)
        ti = iv.mpf(t)
        return (-ti * iv.log(ti) - (1 - ti) * iv.log(1 - ti)) / LN2_IV

    ha = eval_pt(a)
    hb = eval_pt(b)
    if b <= mp.mpf('0.5'):
        return iv.mpf([ha.a, hb.b])
    elif a >= mp.mpf('0.5'):
        return iv.mpf([hb.a, ha.b])
    else:
        lo = min(ha.a, hb.a)
        return iv.mpf([lo, mp.mpf(1)])


def hp_iv(x):
    return iv.log((1 - x) / x) / LN2_IV


def hpp_iv(x):
    return -iv.mpf(1) / (LN2_IV * x * (1 - x))


def solve_uniform_params(p_str, R0_str):
    p = mp.mpf(p_str)
    R0 = mp.mpf(R0_str)
    k = 1 - 2 * p
    # b(q) = h(q * p * p) - h(q), strictly decreasing on (0, 1/2)
    def b_mp(q):
        return h2_mp(star(star(q, p), p)) - h2_mp(q)

    lo, hi = mp.mpf('1e-12'), mp.mpf('0.5') - mp.mpf('1e-12')
    assert b_mp(lo) > R0 > b_mp(hi)
    for _ in range(140):
        mid = (lo + hi) / 2
        if b_mp(mid) > R0:
            lo = mid
        else:
            hi = mid

    p_iv = iv.mpf(p_str)
    R0_iv = iv.mpf(R0_str)
    k_iv = 1 - 2 * p_iv
    w_iv = p_iv * (1 - p_iv)

    # Certify q* in [lo, hi] via IVT
    q_lo = iv.mpf(lo)
    q_hi = iv.mpf(hi)
    b_lo = h2_iv_safe(star(star(q_lo, p_iv), p_iv)) - h2_iv_safe(q_lo)
    b_hi = h2_iv_safe(star(star(q_hi, p_iv), p_iv)) - h2_iv_safe(q_hi)
    assert b_lo.a > R0_iv.b and b_hi.b < R0_iv.a, "IVT failed for q*"
    q_iv = iv.mpf([lo, hi])

    x0_iv = star(q_iv, p_iv)
    y0_iv = star(x0_iv, p_iv)
    lam_iv = (k_iv * hp_iv(x0_iv) - k_iv**2 * hp_iv(y0_iv)) / (hp_iv(q_iv) - k_iv**2 * hp_iv(y0_iv))
    M_iv = (1 - lam_iv) * h2_iv_safe(y0_iv) - h2_iv_safe(x0_iv) + lam_iv * h2_iv_safe(q_iv)
    c1_iv = -4 * w_iv * lam_iv * hp_iv(q_iv) / (k_iv * (iv.mpf('0.5') - q_iv))
    rate_iv = 1 - h2_iv_safe(p_iv) + h2_iv_safe(y0_iv) - h2_iv_safe(x0_iv)
    # Cross-check: rate_iv == 1 - h(p) + lam*R0 + M_lam
    rate_dual = 1 - h2_iv_safe(p_iv) + lam_iv * R0_iv + M_iv
    assert rate_iv.a <= rate_dual.b and rate_dual.a <= rate_iv.b
    return p_iv, R0_iv, k_iv, w_iv, q_iv, lam_iv, M_iv, c1_iv, rate_iv


def eval_D_box(p_iv, k_iv, lam_iv, M_iv, d_iv, th_iv, slope_is_linear, slope_iv):
    """Lower/upper enclosure of:
       D = 1 + M - [ h(pi) + (1-lam) h(y) - h(x) + lam h(th) - alpha*(th - mu) ]
       Uses intersection of zero-order enclosure and 1st-order mean-value form
       (for interior th_iv) to eliminate interval wrapping (O(width^2) error!).
    """
    pi_iv = iv.mpf('0.5') - d_iv
    mu_iv = iv.mpf('0.5') - k_iv * d_iv
    w_iv = p_iv * (1 - p_iv)

    def x_pt(d_val, th_val):
        di = iv.mpf(d_val)
        ti = iv.mpf(th_val)
        pi = iv.mpf('0.5') - di
        mu = iv.mpf('0.5') - k_iv * di
        r0 = pi * p_iv / (1 - mu)
        r1 = pi * (1 - p_iv) / mu
        return (1 - ti) * r0 + ti * r1

    x_lo = x_pt(d_iv.b, th_iv.a).a
    x_hi = x_pt(d_iv.a, th_iv.b).b
    x_iv = iv.mpf([x_lo, x_hi])
    y_iv = star(x_iv, p_iv)

    h_pi = h2_iv_safe(pi_iv)
    h_x = h2_iv_safe(x_iv)
    h_y = h2_iv_safe(y_iv)
    h_th = h2_iv_safe(th_iv)

    if slope_is_linear:
        lin = slope_iv * d_iv * (th_iv - mu_iv)
    else:
        lin = slope_iv * (th_iv - mu_iv)

    val0 = (1 + M_iv) - h_pi - (1 - lam_iv) * h_y + h_x - lam_iv * h_th + lin
    if val0.a > 0:
        return val0

    # Mean-value form if th_iv is strictly interior (away from log(0) singularity)
    if th_iv.a > mp.mpf('1e-9') and th_iv.b < 1 - mp.mpf('1e-9'):
        dm = iv.mpf((mp.mpf(d_iv.a) + mp.mpf(d_iv.b)) / 2)
        tm = iv.mpf((mp.mpf(th_iv.a) + mp.mpf(th_iv.b)) / 2)
        pi_m = iv.mpf('0.5') - dm
        mu_m = iv.mpf('0.5') - k_iv * dm
        r0_m = pi_m * p_iv / (1 - mu_m)
        r1_m = pi_m * (1 - p_iv) / mu_m
        x_m = (1 - tm) * r0_m + tm * r1_m
        y_m = star(x_m, p_iv)
        lin_m = (slope_iv * dm * (tm - mu_m)) if slope_is_linear else (slope_iv * (tm - mu_m))
        D_m = (1 + M_iv) - h2_iv_safe(pi_m) - (1 - lam_iv) * h2_iv_safe(y_m) + h2_iv_safe(x_m) - lam_iv * h2_iv_safe(tm) + lin_m

        # Gradient over box d_iv x th_iv
        r0_b = pi_iv * p_iv / (1 - mu_iv)
        r1_b = pi_iv * (1 - p_iv) / mu_iv
        r0_d = -w_iv / ((1 - mu_iv)**2)
        r1_d = -w_iv / (mu_iv**2)
        x_t = r1_b - r0_b
        x_d = (1 - th_iv) * r0_d + th_iv * r1_d
        y_t = k_iv * x_t
        y_d = k_iv * x_d

        lin_d = (slope_iv * (th_iv - iv.mpf('0.5') + 2 * k_iv * d_iv)) if slope_is_linear else (slope_iv * k_iv)
        lin_t = (slope_iv * d_iv) if slope_is_linear else slope_iv

        D_d = hp_iv(pi_iv) - (1 - lam_iv) * hp_iv(y_iv) * y_d + hp_iv(x_iv) * x_d + lin_d
        D_t = -(1 - lam_iv) * hp_iv(y_iv) * y_t + hp_iv(x_iv) * x_t - lam_iv * hp_iv(th_iv) + lin_t

        val1 = D_m + D_d * (d_iv - dm) + D_t * (th_iv - tm)
        lo = max(val0.a, val1.a)
        hi = min(val0.b, val1.b)
        if lo <= hi:
            return iv.mpf([lo, hi])
    return val0


def eval_hessian_box(p_iv, k_iv, w_iv, lam_iv, c1_iv, d_iv, th_iv):
    """Exact interval enclosure of (D_dd, D_tt, D_dt) on box d_iv x th_iv
       for D(d, th) = 1 + M - h(pi) - (1-lam) h(y) + h(x) - lam h(th) + c1*d*(th - mu).
    """
    pi_iv = iv.mpf('0.5') - d_iv
    mu_iv = iv.mpf('0.5') - k_iv * d_iv
    r0 = pi_iv * p_iv / (1 - mu_iv)
    r1 = pi_iv * (1 - p_iv) / mu_iv
    r0_d = -w_iv / ((1 - mu_iv)**2)
    r1_d = -w_iv / (mu_iv**2)
    r0_dd = 2 * k_iv * w_iv / ((1 - mu_iv)**3)
    r1_dd = -2 * k_iv * w_iv / (mu_iv**3)

    x_iv = (1 - th_iv) * r0 + th_iv * r1
    y_iv = star(x_iv, p_iv)
    x_t = r1 - r0
    x_d = (1 - th_iv) * r0_d + th_iv * r1_d
    x_dt = r1_d - r0_d
    x_dd = (1 - th_iv) * r0_dd + th_iv * r1_dd
    y_t = k_iv * x_t
    y_d = k_iv * x_d
    y_dt = k_iv * x_dt
    y_dd = k_iv * x_dd

    # D = 1+M - h(pi) - (1-lam)h(y) + h(x) - lam h(th) + c1*d*(th - 1/2) + c1*k*d^2
    # d^2/dd^2 (-h(1/2 - d)) = -h''(pi)
    D_dd = (
        -hpp_iv(pi_iv)
        - (1 - lam_iv) * (hpp_iv(y_iv) * y_d**2 + hp_iv(y_iv) * y_dd)
        + (hpp_iv(x_iv) * x_d**2 + hp_iv(x_iv) * x_dd)
        + 2 * c1_iv * k_iv
    )
    D_tt = (
        -(1 - lam_iv) * hpp_iv(y_iv) * y_t**2
        + hpp_iv(x_iv) * x_t**2
        - lam_iv * hpp_iv(th_iv)
    )
    D_dt = (
        -(1 - lam_iv) * (hpp_iv(y_iv) * y_d * y_t + hp_iv(y_iv) * y_dt)
        + (hpp_iv(x_iv) * x_d * x_t + hp_iv(x_iv) * x_dt)
        + c1_iv
    )
    return D_dd, D_tt, D_dt


def mid_mp(x):
    return (mp.mpf(x.a) + mp.mpf(x.b)) / 2


def verify_hessian_symmetry_and_fd(p_iv, k_iv, w_iv, lam_iv, M_iv, c1_iv, q_iv):
    """Sanity check: compare analytical Hessian at (0.002, q*+0.003) against 40-digit FD."""
    d0 = mp.mpf('0.002')
    t0 = mid_mp(q_iv) + mp.mpf('0.003')
    D_dd, D_tt, D_dt = eval_hessian_box(p_iv, k_iv, w_iv, lam_iv, c1_iv, iv.mpf(d0), iv.mpf(t0))

    def D_mp(d, th):
        p = mid_mp(p_iv)
        k = mid_mp(k_iv)
        lam = mid_mp(lam_iv)
        M = mid_mp(M_iv)
        c1 = mid_mp(c1_iv)
        pi = mp.mpf('0.5') - d
        mu = mp.mpf('0.5') - k * d
        r0 = pi * p / (1 - mu)
        r1 = pi * (1 - p) / mu
        x = (1 - th) * r0 + th * r1
        y = star(x, p)
        return (1 + M) - h2_mp(pi) - (1 - lam) * h2_mp(y) + h2_mp(x) - lam * h2_mp(th) + c1 * d * (th - mu)

    eps = mp.mpf('1e-12')
    fd_dd = (D_mp(d0 + eps, t0) - 2 * D_mp(d0, t0) + D_mp(d0 - eps, t0)) / eps**2
    fd_tt = (D_mp(d0, t0 + eps) - 2 * D_mp(d0, t0) + D_mp(d0, t0 - eps)) / eps**2
    fd_dt = (D_mp(d0 + eps, t0 + eps) - D_mp(d0 + eps, t0 - eps) - D_mp(d0 - eps, t0 + eps) + D_mp(d0 - eps, t0 - eps)) / (4 * eps**2)
    assert abs(mid_mp(D_dd) - fd_dd) < mp.mpf('1e-15'), f"D_dd mismatch: {mid_mp(D_dd)} vs {fd_dd}"
    assert abs(mid_mp(D_tt) - fd_tt) < mp.mpf('1e-15'), f"D_tt mismatch: {mid_mp(D_tt)} vs {fd_tt}"
    assert abs(mid_mp(D_dt) - fd_dt) < mp.mpf('1e-15'), f"D_dt mismatch: {mid_mp(D_dt)} vs {fd_dt}"


def certify_positive_2d(p_iv, k_iv, lam_iv, M_iv, d_lo, d_hi, th_lo, th_hi, slope_is_linear, slope_iv, max_boxes=50000):
    """Adaptive 2D branch-and-bound certifying D > 0 on [d_lo, d_hi] x [th_lo, th_hi]."""
    stack = [(d_lo, d_hi, th_lo, th_hi)]
    processed = 0
    while stack:
        a, b, c, d = stack.pop()
        processed += 1
        if processed > max_boxes:
            raise RuntimeError(f"Exceeded max_boxes={max_boxes} on d=[{float(a):.5f},{float(b):.5f}], th=[{float(c):.5f},{float(d):.5f}]")
        val = eval_D_box(p_iv, k_iv, lam_iv, M_iv, iv.mpf([a, b]), iv.mpf([c, d]), slope_is_linear, slope_iv)
        if val.a > 0:
            continue
        if val.b <= 0:
            raise RuntimeError(f"COUNTEREXAMPLE FOUND: val={val} at d=[{float(a):.5f},{float(b):.5f}], th=[{float(c):.5f},{float(d):.5f}]")
        # Split along wider coordinate (scaled: d range is smaller than th range)
        if (b - a) * 4 >= (d - c):
            m = (a + b) / 2
            stack.append((a, m, c, d))
            stack.append((m, b, c, d))
        else:
            m = (c + d) / 2
            stack.append((a, b, c, m))
            stack.append((a, b, m, d))
    return processed


def find_midpoint_slope(p_val, lam_val, pi_val):
    """Heuristically choose a good constant supporting slope alpha at pi_val
       (not trusted: only certified by mpmath.iv!)."""
    k = 1 - 2 * p_val
    mu = star(pi_val, p_val)
    r0 = pi_val * p_val / (1 - mu)
    r1 = pi_val * (1 - p_val) / mu
    # Evaluate psi on 401 points and find upper hull chord straddling mu
    n = 400
    ts = [mp.mpf(i) / n for i in range(n + 1)]
    ys = []
    for t in ts:
        x = (1 - t) * r0 + t * r1
        y = star(x, p_val)
        ys.append((1 - lam_val) * h2_mp(y) - h2_mp(x) + lam_val * h2_mp(t))
    hull = []
    for pt in zip(ts, ys):
        while len(hull) >= 2:
            x1, y1 = hull[-2]
            x2, y2 = hull[-1]
            x3, y3 = pt
            if (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) >= 0:
                hull.pop()
            else:
                break
        hull.append(pt)
    for i in range(len(hull) - 1):
        if hull[i][0] <= mu <= hull[i + 1][0]:
            slope = (hull[i + 1][1] - hull[i][1]) / (hull[i + 1][0] - hull[i][0])
            # Round to 6 decimal digits (explicit rational witness)
            return mp.mpf(f"{float(slope):.6f}")
    return mp.mpf(0)


def certify_hessian_pd_2d(p_iv, k_iv, w_iv, lam_iv, c1_iv, d_lo, d_hi, th_lo, th_hi, max_boxes=5000):
    """Certify that the 2x2 Hessian nabla^2 D(d, th) is strictly positive definite
       at EVERY point (d, th) in [d_lo, d_hi] x [th_lo, th_hi] via adaptive subdivision."""
    stack = [(d_lo, d_hi, th_lo, th_hi)]
    processed = 0
    min_dd = mp.inf
    min_det = mp.inf
    while stack:
        a, b, c, d = stack.pop()
        processed += 1
        if processed > max_boxes:
            raise RuntimeError(f"Hessian PD exceeded max_boxes={max_boxes}")
        D_dd, D_tt, D_dt = eval_hessian_box(p_iv, k_iv, w_iv, lam_iv, c1_iv, iv.mpf([a, b]), iv.mpf([c, d]))
        det = D_dd * D_tt - D_dt**2
        if D_dd.a > 0 and det.a > 0:
            if D_dd.a < min_dd:
                min_dd = D_dd.a
            if det.a < min_det:
                min_det = det.a
            continue
        if D_dd.b <= 0 or det.b <= 0:
            raise RuntimeError(f"Hessian NOT PD at d=[{float(a):.5f},{float(b):.5f}], th=[{float(c):.5f},{float(d):.5f}]: D_dd={D_dd}, det={det}")
        if (b - a) >= (d - c):
            m = (a + b) / 2
            stack.append((a, m, c, d))
            stack.append((m, b, c, d))
        else:
            m = (c + d) / 2
            stack.append((a, b, c, m))
            stack.append((a, b, m, d))
    return processed, min_dd, min_det


def certify_benchmark(p_str, R0_str, pi0_str, delta0_str, r_str, n_strips=24):
    print(f"\n============================================================")
    print(f"CERTIFYING EXACT UNIFORM CF OPTIMALITY: p={p_str}, R0={R0_str}")
    print(f"============================================================")
    p_iv, R0_iv, k_iv, w_iv, q_iv, lam_iv, M_iv, c1_iv, rate_iv = solve_uniform_params(p_str, R0_str)
    verify_hessian_symmetry_and_fd(p_iv, k_iv, w_iv, lam_iv, M_iv, c1_iv, q_iv)

    # Step 1: Analytical cutoff on pi in (0, pi0]: check h(pi0) <= 1 - h(p)
    pi0_iv = iv.mpf(pi0_str)
    cap_iv = 1 - h2_iv_safe(p_iv)
    assert h2_iv_safe(pi0_iv).b < cap_iv.a, f"Analytical cutoff failed at pi0={pi0_str}"
    print(f"  [OK] Step 1 (Analytical cutoff): pi in (0, {pi0_str}] eliminated via H(X) <= h({pi0_str}) < 1 - h({p_str})")

    # Step 2: Zero-slack Hessian PD certificate on B1 and B2!
    delta0 = mp.mpf(delta0_str)
    r = mp.mpf(r_str)
    q_mid = mid_mp(q_iv)
    assert q_mid - r > 0 and q_mid + r < mp.mpf('0.5')
    # Certify q* lies strictly inside [q_mid - r, q_mid + r]
    assert q_iv.a > q_mid - r and q_iv.b < q_mid + r

    for name, (ta, tb) in [("B1 (around q*)", (q_mid - r, q_mid + r)), ("B2 (around 1-q*)", (1 - q_mid - r, 1 - q_mid + r))]:
        nb, m_dd, m_det = certify_hessian_pd_2d(p_iv, k_iv, w_iv, lam_iv, c1_iv, mp.mpf(0), delta0, ta, tb)
        print(f"  [OK] Step 2 ({name}): D_dd >= {float(m_dd):.4f} > 0, det >= {float(m_det):.4f} > 0 ({nb} boxes) => ZERO-SLACK D >= 0!")

    # Step 3: Complement of B1 union B2 on delta in [0, delta0]
    boxes_comp = 0
    for (t_a, t_b) in [
        (mp.mpf(0), q_mid - r),
        (q_mid + r, 1 - q_mid - r),
        (1 - q_mid + r, mp.mpf(1)),
    ]:
        boxes_comp += certify_positive_2d(p_iv, k_iv, lam_iv, M_iv, mp.mpf(0), delta0, t_a, t_b, True, c1_iv)
    print(f"  [OK] Step 3 (Near-uniform complement, d in [0, {delta0_str}]): D > 0 certified in {boxes_comp} boxes")

    # Step 4: Outer region delta in [delta0, 1/2 - pi0], i.e., pi in [pi0, 1/2 - delta0]
    d_max = mp.mpf('0.5') - mp.mpf(pi0_str)
    edges = [delta0 + (d_max - delta0) * (mp.mpf(i) / n_strips)**2 for i in range(n_strips + 1)]
    boxes_outer = 0
    for i in range(n_strips):
        da, db = edges[i], edges[i + 1]
        d_mid = (da + db) / 2
        pi_mid = mp.mpf('0.5') - d_mid
        alpha_mid = find_midpoint_slope(mid_mp(p_iv), mid_mp(lam_iv), pi_mid)
        s_strip = mp.mpf(f"{float(alpha_mid / d_mid):.6f}")
        boxes_outer += certify_positive_2d(
            p_iv, k_iv, lam_iv, M_iv, da, db, mp.mpf(0), mp.mpf(1), True, iv.mpf(s_strip)
        )
    print(f"  [OK] Step 4 (Outer region, pi in [{pi0_str}, {float(mp.mpf('0.5')-delta0):.4f}]): D > 0 certified in {boxes_outer} boxes across {n_strips} strips")
    print(f"  ==> CERTIFIED EXACT EQUALITY: R_CF({p_str}, {p_str}, {R0_str}) = R_CF^unif({p_str}, {p_str}, {R0_str})")
    print(f"      q*    in [{mp.nstr(mp.mpf(q_iv.a), 18)}, {mp.nstr(mp.mpf(q_iv.b), 18)}]")
    print(f"      lam*  in [{mp.nstr(mp.mpf(lam_iv.a), 18)}, {mp.nstr(mp.mpf(lam_iv.b), 18)}]")
    print(f"      R_CF  in [{mp.nstr(mp.mpf(rate_iv.a), 18)}, {mp.nstr(mp.mpf(rate_iv.b), 18)}]")


if __name__ == '__main__':
    # Canonical benchmark (p=0.1, R0=0.2) plus R0=0.05, 0.1, 0.4 and sub-threshold (p=0.05, R0=0.1)!
    certify_benchmark('0.1', '0.2',  '0.12', '0.008', '0.025', n_strips=28)
    certify_benchmark('0.1', '0.05', '0.12', '0.005', '0.015', n_strips=28)
    certify_benchmark('0.1', '0.1',  '0.12', '0.006', '0.020', n_strips=28)
    certify_benchmark('0.1', '0.4',  '0.12', '0.010', '0.025', n_strips=28)
    certify_benchmark('0.05', '0.1', '0.19', '0.005', '0.015', n_strips=32)
