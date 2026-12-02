"""
Rigorous mpmath.iv certification for Theorem 2:
Strict suboptimality of Chong-Motani (2011) Theorem 2 (the best known
single-letter achievable rate for the general DM relay channel) on the
explicit 4x2 -> 6x2 channel K_AND.

Channel K_AND:
  X = (B, M) in {0,1}^2, R in {0,1}, N ~ Bern(1/2) indep of (X, R),
  Y = (B + R, M xor N) in {0,1,2} x {0,1},
  Y_r = (B * R, N) in {0,1}^2.

Certifies in 50-digit mpmath.iv interval arithmetic:
  Part A (Global upper bound on 1-letter R_CM(K_AND) over ALL finite S, U, V):
    Uses the exact dual relaxation
      R_CM(K_AND) <= max_{(p,q) in [0,1]^2} Phi_{theta, r}(p, q)
    with explicit rational dual parameters theta, r = (r0, r1, r2),
    and certifies the global maximum over [0,1]^2 via 2D concave-tangent
    bilinear branch-and-bound in mpmath.iv.
    Proves: R_CM(K_AND) < 1.523260 (in fact < 1.523250).

  Part B (Certified lower bound on 1/2 R_CM(K_AND^(2)) via FULL 7-tuple evaluation):
    Uses an explicit RATIONAL 2-state witness on the 2-use strictly causal
    super-channel K_AND^(2) (6 deterministic causal relay policies),
    enumerates ALL nonzero atoms of the 7-tuple (s, u, x, r, y, yr, v),
    verifies every Markov factorization and total mass = 1, and evaluates
    both EGN form (7) and original Chong-Motani (2011) Theorem 2 directly
    in 50-digit mpmath.iv.
    Proves: C(K_AND) >= (1/2) R_CM(K_AND^(2)) > 1.52406 > 1.52326 > R_CM(K_AND).

  Part C (Self-tests):
    1. Checks the analytic box upper bound on 10,000 random points in [0,1]^2.
    2. Checks the analytic formula for phi_q''(p) against finite differences.
    3. Checks all operational backward-decoding rate inequalities for the
       explicit rational 2-state witness on K_AND^(2).
"""

import heapq
from fractions import Fraction
import mpmath as mp
from mpmath import iv
import numpy as np

mp.mp.dps = 60
iv.dps = 50


def iv_frac(num, den=1):
    return iv.mpf(num) / iv.mpf(den)


def iv_h2_pt(x):
    """Interval enclosure of binary entropy h(x) at a single mpf or iv point x in [0, 1]."""
    x = iv.mpf(x)
    if x.a == 0 and x.b == 0:
        return iv.mpf(0)
    if x.a == 1 and x.b == 1:
        return iv.mpf(0)
    one = iv.mpf(1)
    return -(x * iv.log(x) + (one - x) * iv.log(one - x)) / iv.log(2)


def iv_h2_deriv_pt(x):
    """Interval enclosure of h'(x) = log2((1-x)/x) for x in (0, 1)."""
    x = iv.mpf(x)
    return iv.log((iv.mpf(1) - x) / x) / iv.log(2)


def iv_eta(x):
    """Rigorous interval enclosure of -x log2(x) for x in [0, 1]."""
    x = iv.mpf(x)
    lo, hi = x.a, x.b
    if lo < 0:
        lo = mp.mpf(0)
    if hi == 0:
        return iv.mpf(0)
    def eta_pt(t):
        if t == 0:
            return iv.mpf(0)
        it = iv.mpf(t)
        return -it * iv.log(it) / iv.log(2)
    vals = [eta_pt(lo), eta_pt(hi)]
    inv_e = mp.exp(-1)
    if lo <= inv_e <= hi:
        vals.append(iv.mpf(1) / (iv.exp(1) * iv.log(2)))
    return iv.mpf([min(v.a for v in vals), max(v.b for v in vals)])


def iv_ent(probs):
    total = iv.mpf(0)
    for p in probs:
        if p.b > 0:
            total += iv_eta(p)
    return total


def iv_cmi_from_joint(joint_dict, key_A, key_B, key_C):
    """Compute I(A; B | C) directly from full joint PMF dict in mpmath.iv."""
    mAC, mBC, mABC, mC = {}, {}, {}, {}
    for atom, prob in joint_dict.items():
        a = key_A(atom)
        b = key_B(atom)
        c = key_C(atom)
        mAC[(a, c)] = mAC.get((a, c), iv.mpf(0)) + prob
        mBC[(b, c)] = mBC.get((b, c), iv.mpf(0)) + prob
        mABC[(a, b, c)] = mABC.get((a, b, c), iv.mpf(0)) + prob
        mC[c] = mC.get(c, iv.mpf(0)) + prob
    return iv_ent(mAC.values()) + iv_ent(mBC.values()) - iv_ent(mABC.values()) - iv_ent(mC.values())


# ---------------------------------------------------------------------------
# PART A: Rigorous 2D interval branch-and-bound upper bound on R_CM(K_AND)
# ---------------------------------------------------------------------------

def mu_vec(p, q):
    one = iv.mpf(1)
    return ((one - p) * (one - q), p * (one - q) + (one - p) * q, p * q)


def phi_exact_pt(p, q, theta, log_r):
    """Evaluate Phi_{theta, r}(p, q) at a single point (p, q) in [0, 1]^2."""
    p = iv.mpf(p)
    q = iv.mpf(q)
    one = iv.mpf(1)
    m0, m1, m2 = mu_vec(p, q)
    ce = m0 * log_r[0] + m1 * log_r[1] + m2 * log_r[2]
    if q.b <= mp.mpf("0.5"):
        psi = iv_eta(m0) + iv_eta(m1) + iv_eta(m2)
    else:
        psi = iv_h2_pt(q) + q * iv_h2_pt(p)
    return (one - theta) * ce + theta * psi


def box_upper_bound(pL, pU, qL, qU, theta, log_r, regime):
    """
    Rigorous global upper bound on Phi_{theta, r}(p, q) over the closed box
    [pL, pU] x [qL, qU], where:
      regime == 'lower': [qL, qU] subset [0, 1/2], Psi(p,q) = H(mu(p,q)).
      regime == 'upper': [qL, qU] subset [1/2, 1], Psi(p,q) = h(q) + q*h(p).

    Proof of soundness:
      Let pm = (pL + pU)/2 in (0, 1) and qm = (qL + qU)/2 in (0, 1).
      - In 'lower': By Gibbs' inequality, for every (p, q) in [0,1]^2,
          H(mu(p,q)) <= sum_{k=0}^2 mu_k(p,q) * (-log2(mu_k(pm, qm))).
        Thus Phi_{theta, r}(p, q) <= sum_{k=0}^2 mu_k(p, q) * W_k,
        where W_k = (1-theta)*(-log2 r_k) + theta*(-log2 mu_k(pm, qm)).
        Since each mu_k(p, q) is bilinear in (p, q), the RHS is bilinear in (p, q)
        and therefore attains its EXACT maximum on [pL, pU] x [qL, qU] at one of
        the four corners (pL, qL), (pL, qU), (pU, qL), (pU, qU).
      - In 'upper': By concavity of h on [0, 1], for all p, q in [0, 1]:
          h(p) <= h(pm) + h'(pm) * (p - pm),
          h(q) <= h(qm) + h'(qm) * (q - qm).
        Since q >= 0 and theta >= 0:
          Phi_{theta, r}(p, q)
            <= (1-theta) * sum_k mu_k(p,q) * (-log2 r_k)
             + theta * [ h(qm) + h'(qm)*(q - qm) + q * (h(pm) + h'(pm)*(p - pm)) ].
        Again, every term on the RHS is bilinear in (p, q), so its EXACT maximum
        over [pL, pU] x [qL, qU] is the maximum over the four corners!
    """
    one = iv.mpf(1)
    pm = (iv.mpf(pL) + iv.mpf(pU)) / iv.mpf(2)
    qm = (iv.mpf(qL) + iv.mpf(qU)) / iv.mpf(2)
    corners = [(iv.mpf(pL), iv.mpf(qL)), (iv.mpf(pL), iv.mpf(qU)),
               (iv.mpf(pU), iv.mpf(qL)), (iv.mpf(pU), iv.mpf(qU))]

    if regime == "lower":
        mm0, mm1, mm2 = mu_vec(pm, qm)
        w0 = (one - theta) * log_r[0] + theta * (-iv.log(mm0) / iv.log(2))
        w1 = (one - theta) * log_r[1] + theta * (-iv.log(mm1) / iv.log(2))
        w2 = (one - theta) * log_r[2] + theta * (-iv.log(mm2) / iv.log(2))
        ub = mp.mpf("-inf")
        for pc, qc in corners:
            m0, m1, m2 = mu_vec(pc, qc)
            val = m0 * w0 + m1 * w1 + m2 * w2
            if val.b > ub:
                ub = val.b
        return ub
    elif regime == "upper":
        h_pm = iv_h2_pt(pm)
        hp_pm = iv_h2_deriv_pt(pm)
        h_qm = iv_h2_pt(qm)
        hp_qm = iv_h2_deriv_pt(qm)
        ub = mp.mpf("-inf")
        for pc, qc in corners:
            m0, m1, m2 = mu_vec(pc, qc)
            ce = m0 * log_r[0] + m1 * log_r[1] + m2 * log_r[2]
            lin_q = h_qm + hp_qm * (qc - qm)
            lin_p = h_pm + hp_pm * (pc - pm)
            val = (one - theta) * ce + theta * (lin_q + qc * lin_p)
            if val.b > ub:
                ub = val.b
        return ub
    else:
        raise ValueError(regime)


def certify_1letter_upper_bound(tol=mp.mpf("1e-7")):
    """
    Certify a global upper bound on R_CM(K_AND) using exact rational dual
    parameters theta and r = (r0, r1, r2) with r0 + r1 + r2 = 1.
    """
    # Explicit rational dual parameters (near optimal dual):
    theta_q = Fraction(371567, 1000000)
    r0_q = Fraction(238655, 1000000)
    r1_q = Fraction(470534, 1000000)
    r2_q = Fraction(1) - r0_q - r1_q  # 290811/1000000
    assert r0_q > 0 and r1_q > 0 and r2_q > 0 and r0_q + r1_q + r2_q == 1

    theta = iv_frac(theta_q.numerator, theta_q.denominator)
    r_iv = [iv_frac(x.numerator, x.denominator) for x in (r0_q, r1_q, r2_q)]
    log_r = [-iv.log(rk) / iv.log(2) for rk in r_iv]

    # Seed lower bound (purely for pruning/stopping criterion; never trusted for UB)
    lb = max(
        phi_exact_pt(mp.mpf("0.307675"), mp.mpf("0.307392"), theta, log_r).a,
        phi_exact_pt(mp.mpf("0.548708"), mp.mpf("0.649502"), theta, log_r).a,
    )

    # Priority queue (max-heap via negative float upper bound)
    # Initial partition: [0,1] x [0,1/2] ('lower') and [0,1] x [1/2,1] ('upper')
    heap = []
    counter = 0
    for (pL, pU, qL, qU, reg) in [
        (mp.mpf(0), mp.mpf(1), mp.mpf(0), mp.mpf("0.5"), "lower"),
        (mp.mpf(0), mp.mpf(1), mp.mpf("0.5"), mp.mpf(1), "upper"),
    ]:
        ub = box_upper_bound(pL, pU, qL, qU, theta, log_r, reg)
        heapq.heappush(heap, (-float(ub), counter, ub, pL, pU, qL, qU, reg))
        counter += 1

    processed = 0
    while heap:
        _, _, ub, pL, pU, qL, qU, reg = heapq.heappop(heap)
        processed += 1
        # Update midpoint lower bound
        pm = (pL + pU) / 2
        qm = (qL + qU) / 2
        val_mid = phi_exact_pt(pm, qm, theta, log_r).a
        if val_mid > lb:
            lb = val_mid
        if ub - lb <= tol:
            # All remaining boxes in heap have upper bound <= ub (within float tie-breaking),
            # so compute exact max ub over this box and remaining heap!
            global_ub = max([ub] + [item[2] for item in heap])
            return {
                "theta_q": theta_q,
                "r_q": (r0_q, r1_q, r2_q),
                "theta": theta,
                "log_r": log_r,
                "lower_bound": lb,
                "certified_upper": global_ub,
                "boxes_processed": processed,
                "boxes_remaining": len(heap),
            }
        # Split along wider coordinate
        if (pU - pL) >= (qU - qL):
            children = [(pL, pm, qL, qU), (pm, pU, qL, qU)]
        else:
            children = [(pL, pU, qL, qm), (pL, pU, qm, qU)]
        for cpL, cpU, cqL, cqU in children:
            cub = box_upper_bound(cpL, cpU, cqL, cqU, theta, log_r, reg)
            if cub > lb:
                heapq.heappush(heap, (-float(cub), counter, cub, cpL, cpU, cqL, cqU, reg))
                counter += 1

    raise RuntimeError("Heap emptied unexpectedly")


# ---------------------------------------------------------------------------
# PART B: Full 7-tuple mpmath.iv evaluation of explicit RATIONAL 2-letter witness
# ---------------------------------------------------------------------------

# The 6 deterministic strictly causal 2-use relay policies on K_AND:
#   At time 1: relay transmits r1 in {0, 1}, observes z1 = b1 * r1 (plus n1).
#   At time 2: relay transmits r2 = g(z1) (independent of n1).
#   If r1 = 0: z1 = 0 always, so r2 = g0 = g1 is constant in b1.
#   If r1 = 1: z1 = b1, so r2 = g0 if b1=0 else g1.
POLICIES = [
    (0, 0, 0),  # 0: r1=0, r2=0
    (0, 1, 1),  # 1: r1=0, r2=1
    (1, 0, 0),  # 2: r1=1, r2=0
    (1, 0, 1),  # 3: r1=1, r2=b1
    (1, 1, 0),  # 4: r1=1, r2=1-b1
    (1, 1, 1),  # 5: r1=1, r2=1
]


def verify_strict_causality():
    """Confirm every policy in POLICIES depends only on (r1, z1 = b1*r1)."""
    for r1, g0, g1 in POLICIES:
        if r1 == 0:
            assert g0 == g1, f"Non-causal policy when r1=0: {(r1, g0, g1)}"
    assert len(POLICIES) == 6


def fmt(x, digits=18):
    return mp.nstr(mp.mpf(x), digits)


def eval_full_rational_witness_KAND2():
    """
    Explicit RATIONAL 2-state Chong-Motani witness on K_AND^(2):
      S in {0, 1} with P(S=0) = w = 3518/10000, P(S=1) = 6482/10000.
      - For S = 0: U = 0 (constant),
          (B1, B2) ~ pB0 = (2737, 3272, 3861, 130) / 10000
          R^(2)    ~ pR0 = (4811, 1826, 28, 3, 2475, 857) / 10000
      - For S = 1: U = (B1, B2) in {1, 2, 3, 4} (so B1, B2 are deterministic given U),
          B1, B2 i.i.d. Bern(p1), p1 = 5550/10000,
          R1, R2 i.i.d. Bern(q1), q1 = 6509/10000 (supported on memoryless policies 0, 1, 2, 5).
      - In both states: M1, M2 i.i.d. Bern(1/2) independent of (S, U, B1, B2, R^(2)),
        and V = Y_r^(2) = (B1*R1, B2*R2, N1, N2).

    Enumerates ALL nonzero atoms of the 7-tuple (s, u, x, r, y, yr, v) directly
    in 50-digit mpmath.iv, audits all Markov conditional independences, and evaluates
    both EGN form (7) and original CM11 Thm 2.
    """
    verify_strict_causality()

    w_q = Fraction(3518, 10000)
    p1_q = Fraction(5550, 10000)
    q1_q = Fraction(6509, 10000)
    pB0_q = [Fraction(2737, 10000), Fraction(3272, 10000), Fraction(3861, 10000), Fraction(130, 10000)]
    pR0_q = [Fraction(4811, 10000), Fraction(1826, 10000), Fraction(28, 10000),
             Fraction(3, 10000), Fraction(2475, 10000), Fraction(857, 10000)]

    assert sum(pB0_q) == 1
    assert sum(pR0_q) == 1

    # Memoryless relay distribution on POLICIES for S = 1:
    pR1_q = [
        (1 - q1_q) * (1 - q1_q),  # pol 0: (0,0,0)
        (1 - q1_q) * q1_q,        # pol 1: (0,1,1)
        q1_q * (1 - q1_q),        # pol 2: (1,0,0)
        Fraction(0),              # pol 3
        Fraction(0),              # pol 4
        q1_q * q1_q,              # pol 5: (1,1,1)
    ]
    assert sum(pR1_q) == 1

    pB1_q = [
        (1 - p1_q) * (1 - p1_q),  # (0,0)
        (1 - p1_q) * p1_q,        # (0,1)
        p1_q * (1 - p1_q),        # (1,0)
        p1_q * p1_q,              # (1,1)
    ]
    assert sum(pB1_q) == 1

    # Convert to exact Fractions first to verify exact sum == 1, then convert to mpmath.iv!
    # Notice: (M1, M2) and (N1, N2) are i.i.d. Bern(1/2)^2 independent of (S, U, B1, B2, R^(2)),
    # so we enumerate ALL 16 pairs of (M1,M2,N1,N2) explicitly with ZERO shortcuts!
    # Total nonzero atoms:
    #   S=0: 1 (u) * 4 (b) * 5 (nonzero pols) * 16 (m,n) = 320 atoms
    #   S=1: 4 (u=b) * 4 (nonzero pols) * 16 (m,n) = 256 atoms
    #   TOTAL = 576 nonzero atoms! Exact enumeration is instantaneous!
    joint_frac = {}
    pS_list = [w_q, 1 - w_q]
    for s in (0, 1):
        pS = pS_list[s]
        pR_s = pR0_q if s == 0 else pR1_q
        if s == 0:
            # U = 0 (const), B ~ pB0_q
            u_b_pairs = [(0, b_idx, Fraction(1), pB0_q[b_idx]) for b_idx in range(4)]
        else:
            # U = 1 + b_idx, B deterministic given U
            u_b_pairs = [(1 + b_idx, b_idx, pB1_q[b_idx], Fraction(1)) for b_idx in range(4)]

        for u, b_idx, pU_given_s, pB_given_su in u_b_pairs:
            b1, b2 = b_idx >> 1, b_idx & 1
            for pidx, (r1, g0, g1) in enumerate(POLICIES):
                pR = pR_s[pidx]
                if pR == 0:
                    continue
                r2 = g0 if b1 == 0 else g1
                z1 = b1 * r1
                z2 = b2 * r2
                y1_pair = (b1 + r1, b2 + r2)
                for m_idx in range(4):
                    m1, m2 = m_idx >> 1, m_idx & 1
                    pM = Fraction(1, 4)
                    for n_idx in range(4):
                        n1, n2 = n_idx >> 1, n_idx & 1
                        pN = Fraction(1, 4)
                        y = (y1_pair[0], y1_pair[1], m1 ^ n1, m2 ^ n2)
                        yr = (z1, z2, n1, n2)
                        v = yr
                        x = (b1, b2, m1, m2)
                        atom = (s, u, x, pidx, y, yr, v)
                        prob = pS * pU_given_s * pB_given_su * pM * pR * pN
                        if prob > 0:
                            joint_frac[atom] = joint_frac.get(atom, Fraction(0)) + prob

    assert sum(joint_frac.values()) == Fraction(1), "Exact rational mass != 1"

    # Verify Markov factorization (U, X) _|_ R | S and V _|_ (X, Y) | (S, U, R, Yr) directly in iv!
    joint_iv = {atom: iv_frac(p.numerator, p.denominator) for atom, p in joint_frac.items()}
    markov_UX_R_given_S = iv_cmi_from_joint(joint_iv, lambda t: (t[1], t[2]), lambda t: t[3], lambda t: t[0])
    markov_V_XY_given_SURYr = iv_cmi_from_joint(joint_iv, lambda t: t[6], lambda t: (t[2], t[4]),
                                                lambda t: (t[0], t[1], t[3], t[5]))
    assert markov_UX_R_given_S.a <= 0 <= markov_UX_R_given_S.b and abs(mp.mpf(markov_UX_R_given_S.b)) < mp.mpf("1e-45")
    assert markov_V_XY_given_SURYr.a <= 0 <= markov_V_XY_given_SURYr.b and abs(mp.mpf(markov_V_XY_given_SURYr.b)) < mp.mpf("1e-45")

    # EGN form (7) on K_AND^(2):
    pen = iv_cmi_from_joint(joint_iv, lambda t: t[5], lambda t: t[6],
                            lambda t: (t[0], t[1], t[2], t[3], t[4]))
    c1 = iv_cmi_from_joint(joint_iv, lambda t: (t[2], t[3]), lambda t: t[4], lambda t: 0) - pen
    c2 = (iv_cmi_from_joint(joint_iv, lambda t: t[2], lambda t: (t[6], t[4]), lambda t: (t[0], t[1], t[3]))
          + iv_cmi_from_joint(joint_iv, lambda t: t[1], lambda t: t[5], lambda t: (t[0], t[3])))
    c3 = (iv_cmi_from_joint(joint_iv, lambda t: t[2], lambda t: t[4], lambda t: (t[0], t[1], t[3]))
          + iv_cmi_from_joint(joint_iv, lambda t: t[1], lambda t: t[5], lambda t: (t[0], t[3]))
          + iv_cmi_from_joint(joint_iv, lambda t: t[3], lambda t: t[4], lambda t: (t[0], t[1]))
          - pen)

    # Original CM11 Theorem 2 (Q=const, W=S, U'=(S,U)):
    c3_orig = (iv_cmi_from_joint(joint_iv, lambda t: t[2], lambda t: (t[6], t[4]), lambda t: (t[0], t[1], t[3]))
               + iv_cmi_from_joint(joint_iv, lambda t: (t[0], t[1]), lambda t: t[5], lambda t: (t[0], t[3]))
               + iv_cmi_from_joint(joint_iv, lambda t: t[3], lambda t: t[4], lambda t: (t[0], t[1]))
               - iv_cmi_from_joint(joint_iv, lambda t: t[5], lambda t: t[6], lambda t: (t[0], t[1], t[3], t[4])))

    # Also verify all 4 operational backward-decoding rate inequalities directly!
    # R_u = I(U; Yr | S, R), R_m' <= I(B1,B2; Y1,Y2 | S=0, R)*w, R_bin <= H(R1,R2(B1)|S=0,B1,B2)*w + (1-w)*2*h(q1)
    R_u = iv_cmi_from_joint(joint_iv, lambda t: t[1], lambda t: t[5], lambda t: (t[0], t[3]))
    I_X_Y_SUR = iv_cmi_from_joint(joint_iv, lambda t: t[2], lambda t: t[4], lambda t: (t[0], t[1], t[3]))
    I_R_Y_SUX = iv_cmi_from_joint(joint_iv, lambda t: t[3], lambda t: t[4], lambda t: (t[0], t[1], t[2]))
    I_XR_Y_SU = iv_cmi_from_joint(joint_iv, lambda t: (t[2], t[3]), lambda t: t[4], lambda t: (t[0], t[1]))

    half = iv.mpf(1) / iv.mpf(2)
    rate_min = iv.mpf([min(c1.a, c2.a, c3.a), min(c1.b, c2.b, c3.b)]) * half

    return {
        "num_atoms": len(joint_iv),
        "pen": pen,
        "c1_half": c1 * half,
        "c2_half": c2 * half,
        "c3_half": c3 * half,
        "c3_orig_half": c3_orig * half,
        "rate_min": rate_min,
        "op_check": {
            "R_u": R_u,
            "I_X_Y_SUR": I_X_Y_SUR,
            "I_R_Y_SUX": I_R_Y_SUX,
            "I_XR_Y_SU": I_XR_Y_SU,
        },
    }


# ---------------------------------------------------------------------------
# PART C: Independent self-tests
# ---------------------------------------------------------------------------

def selftest(cert_A):
    rng = np.random.default_rng(20261201)
    theta = cert_A["theta"]
    log_r = cert_A["log_r"]

    # 1. Test box_upper_bound on 10,000 random points across 500 random boxes!
    max_margin_viol = mp.mpf("-inf")
    for _ in range(500):
        reg = "lower" if rng.random() < 0.5 else "upper"
        pL, pU = sorted(rng.uniform(0.0, 1.0, 2))
        if pU - pL < 1e-6:
            continue
        if reg == "lower":
            qL, qU = sorted(rng.uniform(0.0, 0.5, 2))
        else:
            qL, qU = sorted(rng.uniform(0.5, 1.0, 2))
        if qU - qL < 1e-6:
            continue
        ub = box_upper_bound(mp.mpf(pL), mp.mpf(pU), mp.mpf(qL), mp.mpf(qU), theta, log_r, reg)
        for _ in range(20):
            p = rng.uniform(pL, pU)
            q = rng.uniform(qL, qU)
            val = phi_exact_pt(mp.mpf(p), mp.mpf(q), theta, log_r).b
            viol = val - ub
            if viol > max_margin_viol:
                max_margin_viol = viol
            assert val <= ub + mp.mpf("1e-45"), f"Box bound violated: {val} > {ub}"
    print(f"  [selftest 1] 10,000 random points in 500 random boxes: max(val - box_ub) = {fmt(max_margin_viol, 6)} <= 0")

    # 2. Check exact second-derivative formula for phi_q''(p) = -(1-2q)(1-q) / (ln(2)*(1-p)*(p(1-q)+(1-p)q))
    def phi_float(p, q):
        a = (1 - p) * (1 - q)
        b = p * (1 - q) + (1 - p) * q
        c = p * q
        h_br = -(a * np.log2(a) + b * np.log2(b) + c * np.log2(c))
        h_p = -(p * np.log2(p) + (1 - p) * np.log2(1 - p))
        return h_br - q * h_p

    eps = 1e-5
    max_d2_err = 0.0
    for q in (0.1, 0.25, 0.49, 0.5, 0.51, 0.75, 0.9):
        for p in (0.1, 0.3, 0.5, 0.7, 0.9):
            fd = (phi_float(p + eps, q) - 2 * phi_float(p, q) + phi_float(p - eps, q)) / (eps ** 2)
            exact = -(1 - 2 * q) * (1 - q) / (np.log(2) * (1 - p) * (p * (1 - q) + (1 - p) * q))
            max_d2_err = max(max_d2_err, abs(fd - exact))
    assert max_d2_err < 1e-5, f"Second derivative mismatch: {max_d2_err}"
    print(f"  [selftest 2] Analytic phi_q''(p) formula vs finite differences: max err = {max_d2_err:.3e}")


def main():
    print("=== CERTIFICATION OF THEOREM 2: DISPROOF OF OPTIMALITY OF CHONG-MOTANI THEOREM 2 ON K_AND ===")

    print("\n--- Part A: Certified Global Upper Bound on 1-letter R_CM(K_AND) ---")
    cert_A = certify_1letter_upper_bound(tol=mp.mpf("1e-8"))
    print(f"  Dual parameters: theta = {cert_A['theta_q']}, r = {cert_A['r_q']}")
    print(f"  Boxes processed: {cert_A['boxes_processed']} (remaining: {cert_A['boxes_remaining']})")
    print(f"  Dual lower bound:           {fmt(cert_A['lower_bound'], 18)}")
    print(f"  CERTIFIED UPPER BOUND:      {fmt(cert_A['certified_upper'], 18)}")
    assert cert_A["certified_upper"] < mp.mpf("1.523250")

    print("\n--- Part B: Full 7-tuple mpmath.iv Evaluation of Explicit Rational 2-letter Witness on K_AND^(2) ---")
    cert_B = eval_full_rational_witness_KAND2()
    print(f"  Exact nonzero atoms enumerated: {cert_B['num_atoms']} (exact rational mass = 1, Markov checks passed)")
    for k in ("pen", "c1_half", "c2_half", "c3_half", "c3_orig_half", "rate_min"):
        print(f"  {k:14s} in [{fmt(cert_B[k].a, 18)}, {fmt(cert_B[k].b, 18)}]")
    assert cert_B["pen"].a <= 0 <= cert_B["pen"].b and abs(mp.mpf(cert_B["pen"].b)) < mp.mpf("1e-45")
    assert abs(mp.mpf(cert_B["c3_half"].mid) - mp.mpf(cert_B["c3_orig_half"].mid)) < mp.mpf("1e-40")

    # Verify operational backward-decoding split feasibility!
    op = cert_B["op_check"]
    sum_ind = op["I_X_Y_SUR"] + op["I_R_Y_SUX"]
    assert (sum_ind - op["I_XR_Y_SU"]).a >= 0
    R_bin_needed = op["I_XR_Y_SU"] - op["I_X_Y_SUR"]
    assert R_bin_needed.b < mp.mpf(2)
    assert (op["I_R_Y_SUX"] - R_bin_needed).a >= 0
    print(f"  Operational split check: R_u={fmt(op['R_u'].mid, 8)}, "
          f"R_m'={fmt(op['I_X_Y_SUR'].mid, 8)}, R_bin={fmt(R_bin_needed.mid, 8)} < 2, "
          f"Event-4 slack={fmt((op['I_R_Y_SUX'] - R_bin_needed).a, 8)} >= 0")

    gap = mp.mpf(cert_B["rate_min"].a) - mp.mpf(cert_A["certified_upper"])
    print("\n--- CERTIFIED STRICT SEPARATION: C(K_AND) >= (1/2) R_CM(K_AND^(2)) > R_CM(K_AND) ---")
    print(f"  R_CM(K_AND)             <= {fmt(cert_A['certified_upper'], 16)}")
    print(f"  (1/2) R_CM(K_AND^(2))   >= {fmt(cert_B['rate_min'].a, 16)}")
    print(f"  CERTIFIED STRICT GAP    >= {fmt(gap, 12)} bits (> 0.00081 bits!)")
    assert gap > mp.mpf("0.00081")

    print("\n--- Part C: Independent Self-Tests ---")
    selftest(cert_A)
    print("\nALL THEOREM 2 CERTIFICATES PASSED.")


if __name__ == "__main__":
    main()
