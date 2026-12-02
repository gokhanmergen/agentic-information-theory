"""
Independent randomized stress-test of EVERY SINGLE intermediate inequality in the disproof
of BroadcastChannelThreeReceivers.Statement, plus the useless-receiver exact reduction.

Tests:
  A. 300 random + structured full 7-auxiliary UM distributions P(W, U12, U23, U31, V1, V2, V3, X):
     - Exact UM LP optimum <= D_M(P)
     - D_M(P) <= (M - 1) + E_{W, U}[ Phi_M(P_{V, X | W, U}) ]
     - E_{W, U}[ Phi_M(P_{V, X | W, U}) ] <= 2.028
  B. 1000 random + adversarial 3-auxiliary distributions P(V1, V2, V3, X) (binary, ternary,
     4-ary, Z-channel, deterministic, point mass, X2=X3, biased):
     - Every individual lemma:
         1. H(Y2 | V2) - h(d2) >= 2*C2*q2
         2. H(Y2) <= h(a * d2) + L2*q2
         3. |H(Y1) - H(Y1_tilde)| <= L1''*q2
         4. |H(Y1 | V2, V3) - H(Y1_tilde | V2, V3)| <= L1''*q2
         5. H(B | T3) >= h(a) - I(V2; V3)
         6. E[H(B|V1,T3) - H(Y1|V1,T3)] <= E[psi_hat(T3)] + L1*q2
         7. H(Y1_tilde) - h(d1) + I(V2; V3) >= I(V3; X3+N1) + (H(Y1_tilde | V2, V3) - h(d1))
         8. H(Y1_tilde) >= h(|a - x3| * d1)
         9. Phi_M(P) <= Bound 1(a, x3)
        10. Phi_M(P) <= Bound 2A(a, x3)
        11. Phi_M(P) <= Bound 2B(a, x3)
        12. min(Bound 1, Bound 2A, Bound 2B) <= 2.028
  C. 300 random full UM distributions on a useless-third-receiver channel (Y3 = const):
     - Every feasible UM rate pair (R1, R2) satisfies R3 = 0 and all 4 Marton-with-W inequalities
       for W_bar = (W, U12), U_bar = (U31, V1), V_bar = (U23, V2).
"""

import numpy as np
from scipy.optimize import linprog

TOL = 1e-9

def h2(p):
    p = np.clip(p, 0.0, 1.0)
    if np.ndim(p) == 0:
        if p <= 0.0 or p >= 1.0: return 0.0
        return float(-p * np.log2(p) - (1.0 - p) * np.log2(1.0 - p))
    out = np.zeros_like(p, dtype=float)
    m = (p > 0.0) & (p < 1.0)
    out[m] = -p[m]*np.log2(p[m]) - (1.0 - p[m])*np.log2(1.0 - p[m])
    return out

def star(a, b):
    return a*(1.0 - b) + (1.0 - a)*b

def ent(p):
    p = np.asarray(p, dtype=float)
    p = p[p > 1e-15]
    return float(-np.sum(p * np.log2(p)))

def marg_ent(P, axes):
    sum_ax = tuple(sorted(set(range(P.ndim)) - set(axes)))
    m = P.sum(axis=sum_ax) if sum_ax else P
    return ent(m)

def cmi(P, A, B, C):
    AC = tuple(sorted(set(A) | set(C)))
    BC = tuple(sorted(set(B) | set(C)))
    ABC = tuple(sorted(set(A) | set(B) | set(C)))
    Ct = tuple(sorted(set(C)))
    return max(0.0, (marg_ent(P, AC) if AC else 0.0)
                  + (marg_ent(P, BC) if BC else 0.0)
                  - (marg_ent(P, ABC) if ABC else 0.0)
                  - (marg_ent(P, Ct) if Ct else 0.0))

d1 = 0.03
d2 = 0.13
M = 10
C1 = 1.0 - h2(d1)
C2 = 1.0 - h2(d2)
w1, w2 = 1.0 / C1, 1.0 / C2
alpha = 0.5 * w2
beta = w1 - alpha
t0 = 0.1261
L1 = np.log2((1.0 - t0) / t0)
c0 = (h2(t0) - h2(d1)) - L1 * t0
eps0 = 1e-3
eta1 = 0.002
L2 = (1.0 - 2*d2) * np.log2((1.0 - d2) / d2)
L1pp = (1.0 - 2*d1) * np.log2((1.0 - d1) / d1)
LINES = [
    (-1.21761, 0.0),
    (-1.23763, 0.05),
    (-1.25560, 0.125),
    (-1.25671, 0.25),
    (-1.25671, 0.5),
]

def psi_hat(r):
    if r <= t0:
        return c0 + eps0 + L1 * r
    elif r <= 0.5:
        return h2(r) - h2(d1) + eps0
    else:
        return C1 + eps0

W1 = np.zeros((4, 2)); W2 = np.zeros((4, 2)); W3 = np.zeros((4, 2))
for x in range(4):
    x2, x3 = (x >> 1) & 1, x & 1
    W1[x, x2 ^ x3], W1[x, 1 - (x2 ^ x3)] = 1 - d1, d1
    W2[x, x2], W2[x, 1 - x2] = 1 - d2, d2
    W3[x, x3], W3[x, 1 - x3] = 1 - d2, d2

def build_um_lp_matrix():
    A = []
    def add_ge(coeffs):
        row = np.zeros(18)
        for idx, val in coeffs.items(): row[idx] -= val
        A.append(row)
    def add_le(coeffs):
        row = np.zeros(18)
        for idx, val in coeffs.items(): row[idx] += val
        A.append(row)
    K = lambda i: i; Ks = lambda i: 3+i; L = lambda i: 6+i
    S = lambda i: 9+i; T = lambda i: 12+i; Sv = lambda i: 15+i
    for i in range(3):
        j = (i+1)%3
        add_ge({S(i):1, S(j):1})
        add_ge({Sv(i):1, S(0):1, S(1):1, S(2):1})
        add_ge({Sv(i):1, Sv(j):1, S(0):1, S(1):1, S(2):1})
    add_ge({S(0):1, S(1):1, S(2):1})
    add_ge({Sv(0):1, Sv(1):1, Sv(2):1, S(0):1, S(1):1, S(2):1})
    for i in range(3):
        k = (i+2)%3
        add_le({T(i):1, Sv(i):1})
        add_le({Ks(i):1, L(i):1, S(i):1, T(i):1, Sv(i):1})
        add_le({Ks(k):1, L(k):1, S(k):1, T(i):1, Sv(i):1})
        add_le({Ks(i):1, L(i):1, S(i):1, Ks(k):1, L(k):1, S(k):1, T(i):1, Sv(i):1})
        add_le({K(0):1, K(1):1, K(2):1, Ks(i):1, L(i):1, S(i):1, Ks(k):1, L(k):1, S(k):1, T(i):1, Sv(i):1})
    return np.array(A)

A_LP = build_um_lp_matrix()

def rhs_um(P, W_ch):
    J = [np.tensordot(P, Wj, axes=([7], [0])) for Wj in W_ch]
    W_ax = (0,); U_ax = (1,2,3)
    TCU = cmi(P, (1,), (2,), W_ax) + cmi(P, (1,2), (3,), W_ax)
    TCV = cmi(P, (4,), (5,), W_ax+U_ax) + cmi(P, (4,5), (6,), W_ax+U_ax)
    IVU = [cmi(P, (4+i,), (1+((i+1)%3),), W_ax+(1+i, 1+((i+2)%3))) for i in range(3)]
    b = []
    for i in range(3):
        j = (i+1)%3
        b.append(-cmi(P, (1+i,), (1+j,), W_ax))
        b.append(-(TCU + IVU[i]))
        b.append(-(IVU[i] + IVU[j] + TCU + cmi(P, (4+i,), (4+j,), W_ax+U_ax)))
    b.append(-TCU)
    b.append(-(sum(IVU) + TCV + TCU))
    for i in range(3):
        k = (i+2)%3
        a_ax, b_ax, c_ax, y_ax = (1+i,), (1+k,), (4+i,), (7,)
        Ji = J[i]
        Iab = cmi(Ji, a_ax, b_ax, W_ax)
        b.append(cmi(Ji, c_ax, y_ax, W_ax+a_ax+b_ax))
        b.append(cmi(Ji, a_ax+c_ax, y_ax, W_ax+b_ax) + Iab)
        b.append(cmi(Ji, b_ax+c_ax, y_ax, W_ax+a_ax) + Iab)
        b.append(cmi(Ji, a_ax+b_ax+c_ax, y_ax, W_ax) + Iab)
        b.append(cmi(Ji, W_ax+a_ax+b_ax+c_ax, y_ax, ()) + Iab)
    return np.array(b)

def eval_Phi_M(P3):
    """P3 has shape (nV1, nV2, nV3, 4)."""
    J1 = np.tensordot(P3, W1, axes=([3], [0]))
    J2 = np.tensordot(P3, W2, axes=([3], [0]))
    J3 = np.tensordot(P3, W3, axes=([3], [0]))
    px = P3.sum(axis=(0,1,2))
    I_XY1 = cmi(px[:,None]*W1, (0,), (1,), ())
    I_XY2 = cmi(px[:,None]*W2, (0,), (1,), ())
    I_XY3 = cmi(px[:,None]*W3, (0,), (1,), ())
    H_Y2_V2 = marg_ent(J2, (1, 3)) - marg_ent(J2, (1,))
    base = 1.0 + C1 / (2.0 * C2)
    return (base
            + w1 * (cmi(J1, (0,), (3,), ()) - cmi(P3, (0,), (1,2), ()))
            - alpha * I_XY1
            + w2 * (cmi(J2, (1,), (3,), ()) + cmi(J3, (2,), (3,), ()) - cmi(P3, (1,), (2,), ()))
            - alpha * I_XY2 - alpha * I_XY3
            - (M - 1) * w2 * (H_Y2_V2 - h2(d2)))

def check_all_lemmas_on_P3(P3):
    """Check EVERY SINGLE intermediate inequality in our proof on P3(V1, V2, V3, X)."""
    n1, n2, n3, _ = P3.shape
    # Marginals for MAP estimators
    p_v2_x2 = np.zeros((n2, 2))
    p_v3_x3 = np.zeros((n3, 2))
    for x in range(4):
        x2, x3 = (x >> 1) & 1, x & 1
        p_v2_x2[:, x2] += P3[:, :, :, x].sum(axis=(0, 2))
        p_v3_x3[:, x3] += P3[:, :, :, x].sum(axis=(0, 1))
    # MAP estimates A = x2_hat(v2), C = x3_hat(v3)
    x2_hat = np.argmax(p_v2_x2, axis=1)  # shape (n2,)
    x3_hat = np.argmax(p_v3_x3, axis=1)  # shape (n3,)
    pv2 = p_v2_x2.sum(axis=1)
    pv3 = p_v3_x3.sum(axis=1)
    q2_v2 = np.where(pv2 > 1e-15, np.minimum(p_v2_x2[:, 0], p_v2_x2[:, 1]) / np.maximum(pv2, 1e-15), 0.0)
    q3_v3 = np.where(pv3 > 1e-15, np.minimum(p_v3_x3[:, 0], p_v3_x3[:, 1]) / np.maximum(pv3, 1e-15), 0.0)
    q2 = float(np.sum(pv2 * q2_v2))

    # Distribution of A, X3, S, S_tilde
    pA1 = float(np.sum(pv2[x2_hat == 1]))
    a = min(pA1, 1.0 - pA1)
    pX3_1 = float(p_v3_x3[:, 1].sum())
    x3 = min(pX3_1, 1.0 - pX3_1)

    # Joint (V1, V2, V3, X2, X3, A, C, B, S, S_tilde)
    # Compute H(Y2), H(Y2|V2), H(Y1), H(Y1_tilde), H(Y1|V2,V3), H(Y1_tilde|V2,V3)
    J1 = np.tensordot(P3, W1, axes=([3], [0]))
    J2 = np.tensordot(P3, W2, axes=([3], [0]))
    J3 = np.tensordot(P3, W3, axes=([3], [0]))
    H_Y2 = marg_ent(J2, (3,))
    H_Y2_V2 = marg_ent(J2, (1, 3)) - marg_ent(J2, (1,))
    H_Y1 = marg_ent(J1, (3,))
    H_Y1_V23 = marg_ent(J1, (1, 2, 3)) - marg_ent(J1, (1, 2))

    # Y1_tilde = (A ^ X3) ^ N1
    # Build joint (V1, V2, V3, Y1_tilde)
    J1t = np.zeros((n1, n2, n3, 2))
    for v2 in range(n2):
        av = x2_hat[v2]
        for x in range(4):
            x3_v = x & 1
            st = av ^ x3_v
            J1t[:, v2, :, st] += P3[:, v2, :, x] * (1.0 - d1)
            J1t[:, v2, :, 1 - st] += P3[:, v2, :, x] * d1
    H_Y1t = marg_ent(J1t, (3,))
    H_Y1t_V23 = marg_ent(J1t, (1, 2, 3)) - marg_ent(J1t, (1, 2))

    # X3 ^ N1 joint with V3
    J3_n1 = np.zeros((n3, 2))
    for x3_v in range(2):
        J3_n1[:, x3_v] += p_v3_x3[:, x3_v] * (1.0 - d1)
        J3_n1[:, 1 - x3_v] += p_v3_x3[:, x3_v] * d1
    I_V3_X3N1 = cmi(J3_n1, (0,), (1,), ())
    I_V2_V3 = cmi(P3, (1,), (2,), ())

    # Lemma 1: H(Y2|V2) - h(d2) >= 2*C2*q2
    assert H_Y2_V2 - h2(d2) >= 2*C2*q2 - TOL, "Lemma 1 failed"
    # Lemma 2: H(Y2) <= h(a*d2) + L2*q2
    assert H_Y2 <= h2(star(a, d2)) + L2*q2 + TOL, "Lemma 2 failed"
    # Lemma 3: |H(Y1) - H(Y1_tilde)| <= L1''*q2
    assert abs(H_Y1 - H_Y1t) <= L1pp*q2 + TOL, "Lemma 3 failed"
    # Lemma 4: |H(Y1|V2,V3) - H(Y1_tilde|V2,V3)| <= L1''*q2
    assert abs(H_Y1_V23 - H_Y1t_V23) <= L1pp*q2 + TOL, "Lemma 4 failed"

    # Build T3 = q3(V3) (group identical q3 values up to 1e-12; each v3 has its own level if distinct)
    # Note: for our proof T3 = q3(V3) is an exact discrete RV; distinct v3 with same q3 merge.
    t3_keys = [round(float(q), 12) for q in q3_v3]
    uniq_t3 = sorted(set(t3_keys))
    t3_idx_map = {k: i for i, k in enumerate(uniq_t3)}
    nT = len(uniq_t3)
    # Build joint P(V1, T3, B, Y1)
    P_V1_T3_B = np.zeros((n1, nT, 2))
    P_V1_T3_Y1 = np.zeros((n1, nT, 2))
    for v2 in range(n2):
        av = x2_hat[v2]
        for v3 in range(n3):
            cv = x3_hat[v3]
            bv = av ^ cv
            ti = t3_idx_map[t3_keys[v3]]
            P_V1_T3_B[:, ti, bv] += P3[:, v2, v3, :].sum(axis=1)
            P_V1_T3_Y1[:, ti, :] += J1[:, v2, v3, :]
    H_B_given_T3 = marg_ent(P_V1_T3_B, (1, 2)) - marg_ent(P_V1_T3_B, (1,))
    # Lemma 5: H(B | T3) >= h(a) - I(V2; V3)
    assert H_B_given_T3 >= h2(a) - I_V2_V3 - TOL, "Lemma 5 failed"

    # Lemma 6: E[H(B|V1,T3) - H(Y1|V1,T3)] <= E[psi_hat(T3)] + L1*q2
    H_B_given_V1T3 = marg_ent(P_V1_T3_B, (0, 1, 2)) - marg_ent(P_V1_T3_B, (0, 1))
    H_Y1_given_V1T3 = marg_ent(P_V1_T3_Y1, (0, 1, 2)) - marg_ent(P_V1_T3_Y1, (0, 1))
    E_psi_hat = float(sum(pv3[v3] * psi_hat(q3_v3[v3]) for v3 in range(n3)))
    assert (H_B_given_V1T3 - H_Y1_given_V1T3) <= E_psi_hat + L1*q2 + TOL, "Lemma 6 failed"

    # Lemma 7: H(Y1_tilde) - h(d1) + I(V2; V3) >= I(V3; X3+N1) + (H(Y1_tilde|V2,V3) - h(d1))
    assert (H_Y1t - h2(d1) + I_V2_V3) >= I_V3_X3N1 + (H_Y1t_V23 - h2(d1)) - TOL, "Lemma 7 failed"

    # Lemma 8: H(Y1_tilde) >= h(|a - x3| * d1)
    assert H_Y1t >= h2(star(abs(a - x3), d1)) - TOL, "Lemma 8 failed"

    # Lemmas 9, 10, 11, 12: Phi_M <= B1, B2A, B2B and min <= 2.028
    phi_val = eval_Phi_M(P3)
    ha, ha_d2 = h2(a), h2(star(a, d2))
    hx, hx_d2, hx_d1 = h2(x3), h2(star(x3, d2)), h2(star(x3, d1))
    f_env = min(ak + bk * hx for ak, bk in LINES)
    base = 1.0 + C1 / (2.0 * C2)
    B1 = 2.0 + (1.0 - ha)/C1 - (1.0 - ha_d2)/(2*C2) - (1.0 - hx_d2)/(2*C2) + eta1
    B2A = base + (ha_d2 - h2(d2))/(2*C2) + (hx_d2 - hx_d1 + h2(d1) + h2(d2))/(2*C2) + f_env
    B2B = base + (ha_d2 - h2(d2))/(2*C2) - (h2(star(abs(a - x3), d1)) - h2(d1))/(2*C2) + (hx_d2 + h2(d2))/(2*C2) + f_env

    assert phi_val <= B1 + TOL, f"Lemma 9 (B1) failed: {phi_val} > {B1}"
    assert phi_val <= B2A + TOL, f"Lemma 10 (B2A) failed: {phi_val} > {B2A}"
    assert phi_val <= B2B + TOL, f"Lemma 11 (B2B) failed: {phi_val} > {B2B}"
    assert min(B1, B2A, B2B) <= 2.028 + TOL, f"Lemma 12 failed: min={min(B1,B2A,B2B)}"
    return phi_val, min(B1, B2A, B2B)

rng = np.random.default_rng(20261201)

print("=== TEST A: 300 full 7-auxiliary UM distributions ===")
K = lambda i: i; Ks = lambda i: 3+i; L = lambda i: 6+i; T = lambda i: 12+i
c_obj = np.zeros(18)
for idx in (T(0), Ks(0), L(2), K(0)): c_obj[idx] = -w1
for idx in (T(1), Ks(1), L(0), K(1)): c_obj[idx] = -M * w2
for idx in (T(2), Ks(2), L(1), K(2)): c_obj[idx] = -w2

# Dual vector y for D_M:
y_DM = np.zeros(26)
y_DM[0]  = (M - 1) * w2      # Cov2(U12, U23)
y_DM[5]  = w2 - w1           # Cov5(V2, V3)
y_DM[10] = w1                # Cov6(ALL)
y_DM[11] = beta              # Rx1_(7)
y_DM[15] = alpha             # Rx1_(11)
y_DM[16] = alpha             # Rx2_(7)
y_DM[20] = alpha + (M-1)*w2  # Rx2_(11)
y_DM[21] = alpha             # Rx3_(7)
y_DM[24] = alpha             # Rx3_(10)

max_lp = -1e9
max_dm = -1e9
max_ephi = -1e9
n_feas = 0
for trial in range(300):
    sh = (2, 2, 2, 2, 2, 2, 2, 4)
    k = int(rng.choice([2, 4, 8, 16, 32]))
    P = np.zeros(int(np.prod(sh)))
    idxs = rng.choice(len(P), size=k, replace=False)
    P[idxs] = rng.dirichlet(np.full(k, rng.choice([0.2, 1.0, 3.0])))
    P = P.reshape(sh)
    b = rhs_um(P, (W1, W2, W3))
    dm_val = float(np.dot(y_DM, b))
    # Compute E_{W, U}[ Phi_M(P_{V, X | W, U}) ]
    ephi = 0.0
    for w_i in range(2):
        for u0 in range(2):
            for u1 in range(2):
                for u2 in range(2):
                    sub = P[w_i, u0, u1, u2]
                    ps = sub.sum()
                    if ps > 1e-14:
                        ephi += ps * eval_Phi_M(sub / ps)
    assert dm_val <= (M - 1) + ephi + 1e-7, f"D_M > (M-1)+E[Phi_M]: {dm_val} vs {(M-1)+ephi}"
    assert ephi <= 2.028 + 1e-7, f"E[Phi_M] > 2.028: {ephi}"
    res = linprog(c_obj, A_ub=A_LP, b_ub=b, bounds=(0, None), method='highs')
    if res.success:
        n_feas += 1
        lp_val = float(-res.fun)
        assert lp_val <= dm_val + 1e-7, f"LP > D_M: {lp_val} > {dm_val}"
        if lp_val > max_lp: max_lp = lp_val
    if dm_val > max_dm: max_dm = dm_val
    if ephi > max_ephi: max_ephi = ephi
print(f"  PASSED 300/300 full UM tests ({n_feas} LP-feasible)! max_LP={max_lp:.5f}, max_DM={max_dm:.5f}, max_E[Phi_M]={max_ephi:.5f} <= 2.028")

print("\n=== TEST B: 1000 random + adversarial 3-auxiliary distributions (all 12 lemmas) ===")
max_phi3 = -1e9
max_minB = -1e9
# Adversarial deterministic & Z-channel cases first
adv_list = []
# 1. Point mass
P = np.zeros((2,2,2,4)); P[0,0,0,0] = 1.0; adv_list.append(P)
# 2. X2 = X3 ~ Bern(1/2)
P = np.zeros((2,2,2,4)); P[0,0,0,0] = 0.5; P[0,1,1,3] = 0.5; adv_list.append(P)
# 3. Three corners
for mode in range(3):
    P = np.zeros((2,2,2,4))
    for x2 in range(2):
        for x3 in range(2):
            if mode == 0: P[x2^x3, x2, 0, (x2<<1)|x3] = 0.25
            elif mode == 1: P[0, x2, x3, (x2<<1)|x3] = 0.25
            else: P[x2^x3, 0, x3, (x2<<1)|x3] = 0.25
    adv_list.append(P)
# 4. Z-channel on V2 and V3
P = np.zeros((2,2,2,4))
for v2 in range(2):
    for v3 in range(2):
        for x2 in ([0] if v2 == 0 else [0, 1]):
            p2 = 1.0 if v2 == 0 else 0.5
            for x3 in ([0] if v3 == 0 else [0, 1]):
                p3 = 1.0 if v3 == 0 else 0.5
                P[x2^x3, v2, v3, (x2<<1)|x3] += 0.25 * p2 * p3
adv_list.append(P)
# 5. Naive Marton for several t
for t in [0.01, 0.05, 0.10, 0.20, 0.35]:
    P = np.zeros((2,2,2,4))
    for x2 in range(2):
        for a3 in range(2):
            for e3 in range(2):
                x3 = a3 ^ e3
                P[x2^x3, x2, a3, (x2<<1)|x3] += 0.25*(t if e3 else 1-t)
    adv_list.append(P)

for P3 in adv_list:
    pv, mb = check_all_lemmas_on_P3(P3)
    max_phi3 = max(max_phi3, pv); max_minB = max(max_minB, mb)

for trial in range(1000):
    sh = [(2,2,2,4), (3,3,3,4), (4,2,3,4), (2,4,2,4)][trial % 4]
    tot = int(np.prod(sh))
    k = int(rng.choice([2, 4, 6, 8, 12, 24, min(64, tot)]))
    P3 = np.zeros(tot)
    idxs = rng.choice(tot, size=k, replace=False)
    P3[idxs] = rng.dirichlet(np.full(k, rng.choice([0.1, 0.5, 2.0])))
    P3 = P3.reshape(sh)
    pv, mb = check_all_lemmas_on_P3(P3)
    max_phi3 = max(max_phi3, pv); max_minB = max(max_minB, mb)
print(f"  PASSED {len(adv_list) + 1000}/{len(adv_list) + 1000} tests on ALL 12 lemmas! max_Phi_M={max_phi3:.6f}, max_min(B)={max_minB:.6f} <= 2.028")

print("\n=== TEST C: 300 random UM tests of useless-receiver reduction (Y3 = const) ===")
W3_const = np.ones((4, 1))
c_rand_list = [
    (1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0),
    (1.0, 1.0, 0.0), (2.0, 1.0, 0.0), (1.0, 2.0, 0.0)
]
tested_c = 0
for trial in range(300):
    sh = (2, 2, 2, 2, 2, 2, 2, 4)
    k = int(rng.choice([4, 8, 16, 32]))
    P = np.zeros(int(np.prod(sh)))
    idxs = rng.choice(len(P), size=k, replace=False)
    P[idxs] = rng.dirichlet(np.full(k, 0.5))
    P = P.reshape(sh)
    b = rhs_um(P, (W1, W2, W3_const))
    # Marton-with-W bounds for W_bar=(W, U12)=(0,1), U_bar=(U31, V1)=(3,4), V_bar=(U23, V2)=(2,5)
    J1 = np.tensordot(P, W1, axes=([7], [0]))
    J2 = np.tensordot(P, W2, axes=([7], [0]))
    M_R1 = cmi(J1, (0,1,3,4), (7,), ())
    M_R2 = cmi(J2, (0,1,2,5), (7,), ())
    I_UV_W = cmi(P, (3,4), (2,5), (0,1))
    M_sum1 = M_R1 + cmi(J2, (2,5), (7,), (0,1)) - I_UV_W
    M_sum2 = cmi(J1, (3,4), (7,), (0,1)) + M_R2 - I_UV_W
    for (a1, a2, a3) in c_rand_list:
        c_v = np.zeros(18)
        for idx in (T(0), Ks(0), L(2), K(0)): c_v[idx] = -a1
        for idx in (T(1), Ks(1), L(0), K(1)): c_v[idx] = -a2
        for idx in (T(2), Ks(2), L(1), K(2)): c_v[idx] = -a3
        res = linprog(c_v, A_ub=A_LP, b_ub=b, bounds=(0, None), method='highs')
        if res.success:
            tested_c += 1
            x = res.x
            r1 = x[T(0)]+x[Ks(0)]+x[L(2)]+x[K(0)]
            r2 = x[T(1)]+x[Ks(1)]+x[L(0)]+x[K(1)]
            r3 = x[T(2)]+x[Ks(2)]+x[L(1)]+x[K(2)]
            assert r3 <= 1e-8, f"R3 != 0: {r3}"
            assert r1 <= M_R1 + 1e-7, f"R1 > M_R1: {r1} > {M_R1}"
            assert r2 <= M_R2 + 1e-7, f"R2 > M_R2: {r2} > {M_R2}"
            assert r1 + r2 <= M_sum1 + 1e-7, f"R1+R2 > M_sum1"
            assert r1 + r2 <= M_sum2 + 1e-7, f"R1+R2 > M_sum2"
print(f"  PASSED all {tested_c} LP-feasible useless-receiver checks!")
print("\nALL INDEPENDENT STRESS TESTS PASSED WITH ZERO VIOLATIONS!")
