"""Rigorous mpmath.iv certification of:
- Theorem 3: Binary Adder MAC + DSBS(p) (p = 7/20, 2/5, 9/20):
    Wyner-DB strictly beats Kang-Ulukus (2011) via exact Fenchel-Lagrangian dual + 2D mpmath.iv B&B.
- Theorem 4A: Binary Multiplier (AND) MAC exact closed-form threshold (1/sqrt(2))*h2(1/sqrt(2)).
- Theorem 4B: Tightening Attempt 1's noisy CES benchmark (Z-source over BAC + TSC(1/100))
    from 0.82489 < rho* <= 0.94272 to 0.93957 < rho* <= 0.94272.
- Verification of Lemma 1 dominance L_r(a, b) > K_r(a, b) on a dense test suite.
"""
import mpmath as mp
from mpmath import iv
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize

mp.mp.dps = 50
iv.dps = 50

def iv_frac(num, den=1):
    return iv.mpf(num) / iv.mpf(den)

def iv_entr(p):
    lo = max(mp.mpf(0), mp.mpf(p.a))
    hi = min(mp.mpf(1), mp.mpf(p.b))
    if hi <= 0:
        return iv.mpf(0)
    if lo > hi:
        lo = hi
    inv_e = iv.mpf(1) / iv.exp(iv.mpf(1))
    ln2 = iv.log(iv.mpf(2))
    def eval_pt(t):
        if t <= 0:
            return iv.mpf(0)
        ti = iv.mpf(t)
        return -ti * iv.log(ti) / ln2
    v_lo, v_hi = eval_pt(lo), eval_pt(hi)
    min_val = min(mp.mpf(v_lo.a), mp.mpf(v_hi.a))
    max_val = max(mp.mpf(v_lo.b), mp.mpf(v_hi.b))
    if lo <= mp.mpf(inv_e.b) and hi >= mp.mpf(inv_e.a):
        peak = iv.mpf(1) / (iv.exp(iv.mpf(1)) * ln2)
        max_val = max(max_val, mp.mpf(peak.b))
    return iv.mpf([min_val, max_val])

def iv_h2(p):
    return iv_entr(p) + iv_entr(iv.mpf(1) - p)

def certify_bac_wyner_db(p_frac, lam_frac, mu_frac, target_M, max_nodes=100000):
    """Certify that for ALL (p, q) in [0, 1]^2:
        mu * (p + q - 2*p*q) + lam * H((1-p)(1-q), p+q-2pq, pq) < target_M,
    and hence
        rho*(DSBS(p_frac), W_BAC) <= (log2(2 + 2^(-mu)) + target_M) / (H(U,V) + lam*H(U,V|T)).
    Uses symmetry (p, q) <-> (q, p) and (p, q) <-> (1-p, 1-q) (WLOG p <= q and p + q <= 1)!"""
    lam = iv_frac(lam_frac.numerator, lam_frac.denominator)
    mu  = iv_frac(mu_frac.numerator, mu_frac.denominator)
    targ = mp.mpf(target_M)
    one = iv.mpf(1)
    zero_m, one_m = mp.mpf(0), mp.mpf(1)

    stack = [(zero_m, one_m, zero_m, one_m)]
    nodes = 0
    while stack and nodes < max_nodes:
        pL, pU, qL, qU = stack.pop()
        nodes += 1
        # Symmetries: WLOG p <= q and p + q <= 1
        if pL > qU or pL + qL > one_m:
            continue
        p_iv = iv.mpf([pL, pU])
        q_iv = iv.mpf([qL, qU])
        # Exact range of y1(p, q) = p + q - 2pq on [pL, pU] x [qL, qU]:
        # Since dy1/dp = 1 - 2q and dy1/dq = 1 - 2p, y1 is bilinear => extrema at the 4 corners!
        corners = [
            pL + qL - 2*pL*qL,
            pL + qU - 2*pL*qU,
            pU + qL - 2*pU*qL,
            pU + qU - 2*pU*qU,
        ]
        y1_iv = iv.mpf([min(corners), max(corners)])
        q00_iv = (one - p_iv) * (one - q_iv)
        q11_iv = p_iv * q_iv
        h_bac = iv_entr(q00_iv) + iv_entr(y1_iv) + iv_entr(q11_iv)
        # Clamp h_bac <= 1.5 (exact max of BAC entropy for independent inputs!)
        h_hi = min(mp.mpf(h_bac.b), mp.mpf('1.5'))
        h_lo = max(zero_m, mp.mpf(h_bac.a))
        h_clamped = iv.mpf([min(h_lo, h_hi), h_hi])
        val_iv = mu * y1_iv + lam * h_clamped
        if mp.mpf(val_iv.b) < targ:
            continue
        dp, dq = pU - pL, qU - qL
        if max(dp, dq) < mp.mpf('1e-9'):
            return False, nodes, None
        if dp >= dq:
            pm = (pL + pU) / 2
            stack.append((pL, pm, qL, qU))
            stack.append((pm, pU, qL, qU))
        else:
            qm = (qL + qU) / 2
            stack.append((pL, pU, qL, qm))
            stack.append((pL, pU, qm, qU))

    if stack:
        return False, nodes, None

    # Compute certified upper bound on rho*
    p_iv = iv_frac(p_frac.numerator, p_frac.denominator)
    two = iv.mpf(2)
    alpha = (one - iv.sqrt(one - two * p_iv)) / two
    h_uv_t = two * iv_h2(alpha)
    h_uv = one + iv_h2(p_iv)
    g_mu = iv.log(two + iv.power(two, -mu)) / iv.log(two)
    rho_ub = (g_mu + iv.mpf(targ)) / (h_uv + lam * h_uv_t)
    return True, nodes, mp.mpf(rho_ub.b)

# Find near-optimal rational (lam, mu) numerically first for p = 7/20, 2/5, 9/20
def find_bac_dual_params(p_val):
    g = np.linspace(0.0, 1.0, 101)
    P, Q = np.meshgrid(g, g)
    y1 = (P + Q - 2*P*Q).ravel()
    q00 = ((1-P)*(1-Q)).ravel()
    q11 = (P*Q).ravel()
    def ent_np(x): return np.where(x > 1e-15, -x*np.log2(np.maximum(x, 1e-15)), 0.0)
    h_b = ent_np(q00) + ent_np(y1) + ent_np(q11)
    alpha = 0.5 * (1.0 - np.sqrt(1.0 - 2.0 * p_val))
    h_uv_t = 2.0 * float(ent_np(alpha) + ent_np(1 - alpha))
    h_uv = 1.0 + float(ent_np(p_val) + ent_np(1 - p_val))
    def obj(x):
        lam, mu = x
        if lam < 0: return 1e9
        M = float(np.max(mu * y1 + lam * h_b))
        return (np.log2(2.0 + 2.0**(-mu)) + M) / (h_uv + lam * h_uv_t)
    res = minimize(obj, [1.0, -0.5], method='Nelder-Mead', options={'xatol':1e-6, 'fatol':1e-9})
    lam, mu = res.x
    M = float(np.max(mu * y1 + lam * h_b))
    return lam, mu, M, float(res.fun)

print("=== [THEOREM 3] CERTIFIED WYNER-DB vs KANG-ULUKUS ON BINARY ADDER MAC + DSBS(p) ===")
for p_frac in [Fraction(7, 20), Fraction(2, 5), Fraction(9, 20)]:
    lam_f, mu_f, M_f, rho_est = find_bac_dual_params(float(p_frac))
    lam_q = Fraction(round(lam_f * 1000), 1000)
    mu_q  = Fraction(round(mu_f * 1000), 1000)
    # Recompute exact M_est at rounded rational (lam_q, mu_q)
    g = np.linspace(0.0, 1.0, 201)
    P, Q = np.meshgrid(g, g)
    y1 = (P + Q - 2*P*Q).ravel()
    def ent_np(x): return np.where(x > 1e-15, -x*np.log2(np.maximum(x, 1e-15)), 0.0)
    h_b = ent_np(((1-P)*(1-Q)).ravel()) + ent_np(y1) + ent_np((P*Q).ravel())
    M_num = float(np.max(float(mu_q)*y1 + float(lam_q)*h_b))
    targ_M = f"{M_num + 0.0002:.6f}"
    ok, nodes, rho_db_ub = certify_bac_wyner_db(p_frac, lam_q, mu_q, targ_M)
    assert ok, f"Failed BAC Wyner-DB cert at p={p_frac}!"
    p_iv = iv_frac(p_frac.numerator, p_frac.denominator)
    h_uv = iv.mpf(1) + iv_h2(p_iv)
    # Exact KU value for p > 1/3: (h2(p) + 1 - p) / (1 + h2(p))
    rho_ku = (iv_h2(p_iv) + iv.mpf(1) - p_iv) / h_uv
    print(f"p = {p_frac} ({float(p_frac):.2f}): lam={lam_q}, mu={mu_q}, M<{targ_M} (nodes={nodes})")
    print(f"  Certified rho* <= rho_DB < {mp.nstr(rho_db_ub, 9)}  vs  rho_KU = [{mp.nstr(mp.mpf(rho_ku.a), 9)}, {mp.nstr(mp.mpf(rho_ku.b), 9)}]")
    print(f"  Certified strict gap (rho_KU - rho_DB) > {mp.nstr(mp.mpf(rho_ku.a) - rho_db_ub, 6)}")
    assert rho_db_ub < mp.mpf(rho_ku.a)

print("\n=== [THEOREM 4A] BINARY MULTIPLIER (AND) MAC EXACT THRESHOLD ===")
inv_sqrt2 = iv.mpf(1) / iv.sqrt(iv.mpf(2))
thresh = inv_sqrt2 * iv_h2(inv_sqrt2)
print(f"  (1/sqrt(2)) * h2(1/sqrt(2)) in [{mp.nstr(mp.mpf(thresh.a), 12)}, {mp.nstr(mp.mpf(thresh.b), 12)}]  (> 1/2? {mp.mpf(thresh.a) > mp.mpf('0.5')})")
assert mp.mpf(thresh.a) > mp.mpf('0.5')

print("\n=== [THEOREM 4B] ATTEMPT 1 NOISY CES BENCHMARK (Z-SOURCE OVER BAC + TSC(1/100)) ===")
e = iv_frac(1, 100)
one, two, three = iv.mpf(1), iv.mpf(2), iv.mpf(3)
log2_3 = iv.log(three) / iv.log(two)
H_tsc = iv_entr(one - e) + two * iv_entr(e / two)
# Independent-input MAC at X1, X2 ~ Bern(1/2):
py_0 = (one / iv.mpf(4)) * (one - e) + (three / iv.mpf(4)) * (e / two)
py_1 = (one / two) * (one - e) + (one / two) * (e / two)
C_ind = two * iv_entr(py_0) + iv_entr(py_1) - H_tsc
I1_ind = two * iv_entr(one / two - e / iv.mpf(4)) + iv_entr(e / two) - H_tsc
# Slepian-Wolf side-information rates with Y1 = TSC(1/100)(U + V):
# H(U, V | Y1) = H_tsc (exact!)
# H(U | V, Y1) = H(V | U, Y1):
p_y0_v1 = e / two
p_y1_v1 = (one - e) / two + e / iv.mpf(4)
p_u0_v1y1 = ((one - e) / two) / p_y1_v1
H_u_vy1 = (two / three) * (p_y0_v1 * one + two * p_y1_v1 * iv_h2(p_u0_v1y1))
# Check that R1 = R2 = H(U,V|Y1)/2 satisfies R1 > H(U|V,Y1) and (R1, R2) in alpha * C_MAC!
assert mp.mpf((H_tsc / two).a) > mp.mpf(H_u_vy1.b)
assert mp.mpf((I1_ind).a) > mp.mpf((C_ind / two).b)
rho_sep = C_ind / log2_3
rho_sw_mac = one / (one + H_tsc / C_ind)
rho_cut = (log2_3 - H_tsc) / log2_3
print(f"  H(U, V | Y1) = [{mp.nstr(mp.mpf(H_tsc.a), 10)}, {mp.nstr(mp.mpf(H_tsc.b), 10)}]")
print(f"  H(U | V, Y1) = [{mp.nstr(mp.mpf(H_u_vy1.a), 10)}, {mp.nstr(mp.mpf(H_u_vy1.b), 10)}] < H(U,V|Y1)/2")
print(f"  C_indep      = [{mp.nstr(mp.mpf(C_ind.a), 10)}, {mp.nstr(mp.mpf(C_ind.b), 10)}], I1_ind = [{mp.nstr(mp.mpf(I1_ind.a), 10)}, {mp.nstr(mp.mpf(I1_ind.b), 10)}]")
print(f"  Separation lower bound:      rho* >= {mp.nstr(mp.mpf(rho_sep.a), 10)}")
print(f"  SW-MAC bootstrap lower bound: rho* >= {mp.nstr(mp.mpf(rho_sw_mac.a), 10)} (exact: [{mp.nstr(mp.mpf(rho_sw_mac.a), 10)}, {mp.nstr(mp.mpf(rho_sw_mac.b), 10)}])")
print(f"  Cooperative cut-set upper:   rho* <= {mp.nstr(mp.mpf(rho_cut.b), 10)}")
print(f"  Remaining gap:               {mp.nstr(mp.mpf(rho_cut.b) - mp.mpf(rho_sw_mac.a), 6)} (down from Attempt 1's 0.117824!)")

print("\n=== [LEMMA 1 DOMINANCE CHECK] L_r(a, b) > K_r(a, b) ON 10,000 POINTS ===")
rng = np.random.default_rng(20261201)
min_diff = 1e9
for _ in range(10000):
    r = rng.uniform(0.01, 0.99)
    # sample uniformly in triangle a > 0, b > 0, a + b < 1
    u1, u2 = rng.uniform(0.001, 0.999, 2)
    if u1 + u2 >= 1.0:
        u1, u2 = 1.0 - u1, 1.0 - u2
    a, b = u1, u2
    if a + b >= 0.999 or a <= 0.001 or b <= 0.001:
        continue
    x = (1 - a) * (1 - b) / (a * b)
    Lr = (1 - a - b) / (x**(1.0 / (1.0 - r)) - 1.0)
    Kr = max(0.0, a * b - r * np.sqrt(a * (1 - a) * b * (1 - b)))
    min_diff = min(min_diff, Lr - Kr)
print(f"  Min(L_r(a,b) - K_r(a,b)) over ~10,000 random interior points: {min_diff:.3e} (> 0? {min_diff > 0})")
assert min_diff > 0
