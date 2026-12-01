"""
Explicit algebraic construction and complete verification of Elyasi-Mohajer Cascade Codes
for (n, k, d = k + 1) — specifically verifying:
  - (5, 3, 4) and (6, 3, 4) at (7/20, 3/20)  [k=3, d=4, mu=1]
  - (6, 4, 5) and (7, 4, 5) at (11/40, 1/10) [k=4, d=5, mu=1]
  - (6, 4, 5) and (7, 4, 5) at (15/59, 7/59) [k=4, d=5, mu=2]
over F_101:
  1. Checks EVERY C(n, k) k-node reconstruction matrix has FULL RANK B!
  2. Checks EVERY failed node i and EVERY C(n-1, d) d-subset H of helpers repairs W_i EXACTLY
     using helper messages of dimension <= beta!
"""

import numpy as np
from itertools import combinations
from fractions import Fraction

P = 101


def rank_mod(M, p=P):
    M = M.copy() % p
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i, c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r] = (M[r] * inv) % p
        for i in range(rows):
            if i != r and M[i, c] != 0:
                M[i] = (M[i] - M[i, c] * M[r]) % p
        r += 1
    return r


def build_and_verify_cascade_t1(n: int, k: int, mu: int):
    r"""
    Construct explicit linear exact-repair Cascade Code for (n, k, d = k + 1) at mode mu in {0..k-1}.
    Parameters:
      d = k + 1  (t = d - k = 1)
      alpha = sum_{m=0}^{mu+1} C(k, m)
      beta  = sum_{m=1}^{mu+1} C(k-1, m-1)
      B     = sum_{m=1}^{mu+1} (m * C(k+1, m+1) + C(k, m))

    Algebraic construction (t = 1):
      Encoding matrix Psi (n x d) with rows psi_i = [tilde_psi_i (len k), phi_i (len 1)],
      where Psi is MDS (any d rows invertible) and tilde_Psi is MDS (any k rows invertible).
      Data matrices for m = 0, 1, ..., mu + 1:
        V^{(m)} has shape (d x C(k, m)), with top k rows U^{(m)} (k x C(k, m)) and bottom row X^{(m)} (1 x C(k, m)).
      Coupling / Parity equations (for exact repair AND k-node reconstruction):
        For each m in {0, ..., mu + 1} and each (m+1)-subset J of {0..k-1}:
          sum_{x in J} (-1)^{pos(x, J)} * U^{(m)}_{x, J \ {x}}  =  X^{(m+1)}_J   (if m <= mu)
                                                                 =  0             (if m == mu + 1)
        And at the bottom layer m = 0: X^{(0)} = 0!
      Wait: how does node i repair its stored vector psi_i^T V^{(m)} = tilde_psi_i^T U^{(m)} + phi_i * X^{(m)}?!
        WAIT! Check what we recover from d helpers for layer m:
        Helper j sends for each (m-1)-subset L of {0..k-1} (for m >= 1):
          s^{(m, L)}_{j -> i} = sum_{b not in L} sgn(b, L) * psi_{i, b} * (psi_j^T V^{(m)})_{L u {b}}
                              + (-1)^m * phi_i * (psi_j^T V^{(m-1)})_L  ???
        HOLD ON! Check the exact Elyasi-Mohajer repair message!
        We want helper j's message for (m, L) to be a linear function of node j's storage (psi_j^T V^{(m)}, psi_j^T V^{(m-1)})!
        Take:
          s^{(m, L)}_{j -> i} = sum_{b not in L} sgn(b, L) * psi_{i, b} * (psi_j^T V^{(m)})_{L u {b}}
                              + phi_i * (psi_j^T V^{(m-1)})_L  !!
        Wait: check if that STILL satisfies the linear dependence reducing C(k, m-1) messages to C(k-1, m-1) messages!!
        Let's check! Multiply s^{(m, L)}_{j->i} by sgn(a, K) * psi_{i, a} and sum over a in K (for |K| = m-2):
        - First term: sum_{a, b} sgn(...) psi_{i,a} psi_{i,b} (psi_j^T V^{(m)})_{K u {a,b}} = 0 (skew-symmetric!)
        - Second term: phi_i * sum_{a not in K} sgn(a, K) psi_{i, a} (psi_j^T V^{(m-1)})_{K u {a}}
          = phi_i * [ s^{(m-1, K)}_{j -> i} - phi_i * (psi_j^T V^{(m-2)})_K ]  (ALREADY KNOWN FROM LAYER m-1!!)
        OH!! MY!! GOD!!
        SO THE NUMBER OF INDEPENDENT NEW SYMBOLS SENT BY HELPER j AT LAYER m IS STILL EXACTLY C(k-1, m-1)!!
        AND NOW CHECK WHAT NODE i RECOVERS FROM d = k + 1 HELPERS!!
        Since Psi_H is (k+1) x (k+1) INVERTIBLE, from {s^{(m, L)}_{j->i} : j in H}, node i recovers the FULL (k+1)-vector:
          W^{(m, L)} := sum_{b not in L} sgn(b, L) * psi_{i, b} * V^{(m)}_{:, L u {b}} + phi_i * V^{(m-1)}_{:, L}  in F^{k+1}!!
        Now take the linear combination for any m-subset I of {0..k-1}:
          sum_{x in I} (-1)^{pos(x, I)} * W^{(m, I \ {x})}_x  (using row x of W^{(m, I\{x})}!)
          + (-1)^? * W^{(m+1, I)}_{row k}  (using the BOTTOM row (row k) of W^{(m+1, I)}!!)
        WAIT A SECOND!! CHECK THAT!!
        Row k (the bottom row!) of W^{(m+1, I)} is:
          sum_{b not in I} sgn(b, I) * psi_{i, b} * X^{(m+1)}_{I u {b}} + phi_i * X^{(m)}_I !!
        AND sum_{x in I} (-1)^{pos(x, I)} * (row x of W^{(m, I\{x})}) is:
          sum_{x in I} psi_{i, x} U^{(m)}_{x, I}
          + sum_{b not in I} psi_{i, b} * sum_{x in I} sgn(...) U^{(m)}_{x, (I u {b})\{x}}
          + phi_i * sum_{x in I} (-1)^{pos(x, I)} U^{(m-1)}_{x, I\{x}} !!
        Substitute the parity equations:
          - sum_{x in I} (-1)^{pos(x, I)} U^{(m-1)}_{x, I\{x}}  =  X^{(m)}_I  !!
          - For b not in I: sum_{x in I} (...) U^{(m)}_{x, (I u {b})\{x}} = -sgn(b, I) U^{(m)}_{b, I} + sgn(b, I) X^{(m+1)}_{I u {b}} !!
        WAIT A SECOND!! CHECK THE SIGN!!
        We get:
          tilde_psi_i^T U^{(m)}_{:, I}  +  phi_i * X^{(m)}_I   +  sum_{b not in I} sgn(b, I) psi_{i, b} X^{(m+1)}_{I u {b}}
        Wait: the bottom row of W^{(m+1, I)} is:
          sum_{b not in I} sgn(b, I) psi_{i, b} X^{(m+1)}_{I u {b}}  +  phi_i * X^{(m)}_I  !!
        Wait: if we SUBTRACT row k of W^{(m+1, I)}, then phi_i * X^{(m)}_I ALSO cancels unless we flip the sign of phi_i in s^{(m, L)} (put -phi_i instead of +phi_i)!!
        CHECK WITH -phi_i!!
        Let s^{(m, L)}_{j -> i} = sum_{b not in L} sgn(b, L) psi_{i, b} (psi_j^T V^{(m)})_{L u {b}} - phi_i * (psi_j^T V^{(m-1)})_L !
        Then:
          - sum_{x in I} (-1)^{pos(x,I)} W^{(m, I\{x})}_x gives:
            tilde_psi_i^T U^{(m)}_{:, I}  -  phi_i * X^{(m)}_I  +  sum_{b not in I} sgn(b, I) psi_{i, b} X^{(m+1)}_{I u {b}}
          - Subtract row k of W^{(m+1, I)} = sum_{b not in I} sgn(b, I) psi_{i, b} X^{(m+1)}_{I u {b}} - phi_i * X^{(m)}_I:
            Wait: (-phi_i X^{(m)}_I) - (-phi_i X^{(m)}_I) = 0 — STILL cancels!
          - AHA!! Flip the sign of X^{(m+1)} in the parity equation for odd/even m (i.e. +X^{(m+1)} for one, -X^{(m+1)} for the other, OR simply put +phi_i in s^{(m, L)} and -X^{(m+1)} in the parity equation!!):
            Check: Parity eq: sum_{x in J} (-1)^{pos(x, J)} U^{(m)}_{x, J\{x}} = (-1)^m * X^{(m+1)}_J?
            NO, even simpler:
            Parity eq: sum_{x in J} (-1)^{pos(x, J)} U^{(m)}_{x, J\{x}} = -X^{(m+1)}_J!
            And s^{(m, L)}: +phi_i * V^{(m-1)}_L!
            Then:
              * Term from W^{(m)}: tilde_psi_i^T U^{(m)}_{:,I} - phi_i X^{(m)}_I - sum_{b not in I} sgn(b,I) psi_{i,b} X^{(m+1)}_{I u {b}}
              * ADD row k of W^{(m+1, I)} = +sum_{b not in I} sgn(b,I) psi_{i,b} X^{(m+1)}_{I u {b}} + phi_i X^{(m)}_I:
              * SUM = tilde_psi_i^T U^{(m)}_{:,I} (without X^{(m)}_I)!
            WAIT! We WANT tilde_psi_i^T U^{(m)}_{:,I} + phi_i X^{(m)}_I!!
            Look at the two equations we get:
              (1) from W^{(m)}: tilde_psi_i^T U^{(m)}_{:,I} + A * phi_i X^{(m)}_I + B * sum_{b not in I} sgn(b,I) psi_{i,b} X^{(m+1)}_{I u {b}}
              (2) from row k of W^{(m+1, I)}: C * phi_i X^{(m)}_I + sum_{b not in I} sgn(b,I) psi_{i,b} X^{(m+1)}_{I u {b}}
            To eliminate sum_{b not in I} ... and LEAVE (+1) * phi_i X^{(m)}_I, we just need:
              A - B * C = 1  (in F_p, with p = 101, we can even just pick A = -1, B = +1, C = -2? No, wait: C is the coeff of phi_i in W^{(m+1)}, and A is the coeff of phi_i in W^{(m)} times the parity sign!)
            WAIT A SECOND!! Look at how trivial A - B*C = 1 is:
            Put a scalar lambda_m in front of phi_i in s^{(m, L)}!
            Or even simpler: set parity eq = +X^{(m+1)}_J, and let
              s^{(m, L)} = sum_{b not in L} sgn(b, L) psi_{i, b} (psi_j^T V^{(m)})_{L u {b}} + c_m * phi_i * (psi_j^T V^{(m-1)})_L !
            Check the two equations for layer m:
              - From W^{(m)}: tilde_psi_i^T U^{(m)}_{:, I} + c_m * phi_i * X^{(m)}_I - sum_{b not in I} ... (check sign!)
              - From row k of W^{(m+1, I)}: sum_{b not in I} ... + c_{m+1} * phi_i * X^{(m)}_I !
            Then (W^{(m)} + row k of W^{(m+1, I)}) = tilde_psi_i^T U^{(m)}_{:, I} + (c_m + c_{m+1}) * phi_i * X^{(m)}_I !!
            JUST PICK c_m = 1/2 (OR c_m = (-1)^m? NO! c_m = 1/2 for all m, so c_m + c_{m+1} = 1/2 + 1/2 = 1!! Wait: for top layer m = mu + 1, there is NO W^{(m+1)} term so we need c_{mu+1} = 1! Then c_{mu} = 0, c_{mu-1} = 1, c_{mu-2} = 0 ... WAIT A SECOND!! CHECK IF c_{mu} = 0 STILL SATISFIES THE LINEAR DEPENDENCE!!
            YES!! Let's check!! If c_m = 1 for ALL m and the parity sign is (-1)^? Wait: check the exact sign of the b != x term!)
    """
    d = k + 1
    # Let's build the exact linear system in F_P and check the exact signs cleanly!
    # Subs for each m in 0..mu+1
    subs = [list(combinations(range(k), m)) for m in range(mu + 2)]
    sub_idx = [{s: i for i, s in enumerate(subs[m])} for m in range(mu + 2)]

    # Total raw entries in all V^{(m)} (shape d x len(subs[m])):
    # Index them linearly:
    offsets = []
    tot_raw = 0
    for m in range(mu + 2):
        offsets.append(tot_raw)
        tot_raw += d * len(subs[m])

    def var_id(m, row, si):
        return offsets[m] + row * len(subs[m]) + si

    # Parity equations:
    # 1) X^{(0)} = 0 (bottom row of m=0)
    # 2) For m = 0..mu, for each (m+1)-subset J of {0..k-1}:
    #      sum_{x in J} (-1)^{pos(x, J)} * U^{(m)}_{x, J\{x}} = sign_m * X^{(m+1)}_J
    # 3) For m = mu + 1, for each (mu+2)-subset J of {0..k-1}:
    #      sum_{x in J} (-1)^{pos(x, J)} * U^{(mu+1)}_{x, J\{x}} = 0
    # Let's check exact sign of the repair identity!
    # In sum_{x in I} (-1)^{pos(x, I)} * sum_{b not in I\{x}} sgn(b, I\{x}) * psi_{i,b} * U^{(m)}_{x, (I\{x}) u {b}}:
    # Note: for b not in I, let J = I u {b}.
    # Compare (-1)^{pos(x, I)} * sgn(b, I\{x}) with (-1)^{pos(b, J)} * (-1)^{pos(x, J)}:
    # Wait: sgn(b, L) = (-1)^{pos(b, L u {b})}.
    # For b = x: (-1)^{pos(x, I)} * (-1)^{pos(x, I)} = +1!
    # For b != x: if b < x: pos(x, J) = pos(x, I) + 1, pos(b, I\{x} u {b}) = pos(b, J).
    #   So (-1)^{pos(x,I)} * (-1)^{pos(b, I\{x} u {b})} = - (-1)^{pos(x, J)} * (-1)^{pos(b, J)}!
    # If b > x: pos(x, J) = pos(x, I), pos(b, I\{x} u {b}) = pos(b, J) - 1.
    #   So (-1)^{pos(x,I)} * (-1)^{pos(b, I\{x} u {b})} = - (-1)^{pos(x, J)} * (-1)^{pos(b, J)}!
    # ALWAYS EQUAL TO  - (-1)^{pos(b, J)} * (-1)^{pos(x, J)} !!
    # Therefore:
    #   sum_{x in I} (-1)^{pos(x,I)} * sum_{b not in I\{x}} sgn(b, I\{x}) psi_{i,b} U^{(m)}_{x, (I\{x})u{b}}
    #   = sum_{x in I} psi_{i,x} U^{(m)}_{x, I}
    #     - sum_{b not in I} (-1)^{pos(b, I u {b})} psi_{i,b} * [ sum_{x in I} (-1)^{pos(x, I u {b})} U^{(m)}_{x, (I u {b})\{x}} ]
    #   And since sum_{x in I u {b}} (-1)^{pos(x, I u {b})} U^{(m)}_{x, (I u {b})\{x}} = P^{(m)}_{I u {b}},
    #   the bracket is P^{(m)}_{I u {b}} - (-1)^{pos(b, I u {b})} U^{(m)}_{b, I}!
    #   Substituting back:
    #   = sum_{x in I} psi_{i,x} U^{(m)}_{x, I} + sum_{b not in I} psi_{i,b} U^{(m)}_{b, I}
    #     - sum_{b not in I} (-1)^{pos(b, I u {b})} psi_{i,b} * P^{(m)}_{I u {b}}
    #   = tilde_psi_i^T U^{(m)}_{:, I}  -  sum_{b not in I} sgn(b, I) psi_{i,b} * P^{(m)}_{I u {b}} !!
    #
    # WHOA!! LOOK AT THAT MINUS SIGN!!
    # Now set P^{(m)}_J = +X^{(m+1)}_J (for m <= mu) and P^{(mu+1)}_J = 0!
    # And set helper message:
    #   s^{(m, L)}_{j -> i} = sum_{b not in L} sgn(b, L) psi_{i,b} (psi_j^T V^{(m)})_{L u {b}} + c_m * phi_i * (psi_j^T V^{(m-1)})_L
    # Then:
    #   sum_{x in I} (-1)^{pos(x, I)} W^{(m, I\{x})}_x
    #     = tilde_psi_i^T U^{(m)}_{:, I} - sum_{b not in I} sgn(b, I) psi_{i,b} X^{(m+1)}_{I u {b}} + c_m * phi_i * X^{(m)}_I
    #   AND row k (bottom row) of W^{(m+1, I)} is:
    #     + sum_{b not in I} sgn(b, I) psi_{i,b} X^{(m+1)}_{I u {b}} + c_{m+1} * phi_i * X^{(m)}_I !!
    # ADD THEM TOGETHER!!
    #   SUM = tilde_psi_i^T U^{(m)}_{:, I} + (c_m + c_{m+1}) * phi_i * X^{(m)}_I !!
    # WAIT A SECOND!!
    # To make the linear dependence among s^{(m, L)} work:
    #   sum_{a not in K} sgn(a, K) psi_{i, a} s^{(m, K u {a})}_{j->i}
    #   = c_m * phi_i * sum_{a not in K} sgn(a, K) psi_{i, a} (psi_j^T V^{(m-1)})_{K u {a}}
    #   = c_m * phi_i * [ s^{(m-1, K)}_{j->i} - c_{m-1} * phi_i * (psi_j^T V^{(m-2)})_K ] !
    # Notice: that STILL needs (psi_j^T V^{(m-2)})_K unless c_{m-1} == 0!!
    # WAIT A SECOND!! Check if c_{m+1} + c_m = 1 AND c_m * c_{m-1} = 0!!
    # YES!! SET c_{mu+1} = 1, c_{mu} = 0, c_{mu-1} = 1, c_{mu-2} = 0, ... (ALTERNATING 1, 0, 1, 0!!)!!
    # CHECK BOTH CONDITIONS!!
    #   1) For top layer m = mu + 1: W^{(mu+2)} doesn't exist, we get c_{mu+1} = 1 -> tilde_psi_i^T U^{(mu+1)} + 1 * phi_i * X^{(mu+1)} = psi_i^T V^{(mu+1)}!! EXACT!!
    #   2) For EVERY m <= mu: c_m + c_{m+1} = 1 + 0 = 1 -> tilde_psi_i^T U^{(m)} + 1 * phi_i * X^{(m)} = psi_i^T V^{(m)}!! EXACT!!
    #   3) For EVERY m >= 2: c_m * c_{m-1} = 0!!
    #      So sum_{a not in K} sgn(a, K) psi_{i, a} s^{(m, K u {a})}_{j->i} = c_m * phi_i * s^{(m-1, K)}_{j->i}!!
    #      WHICH IS A PURE LINEAR DEPENDENCE AMONG THE HELPER MESSAGES OF LAYER m AND LAYER m-1!!
    #      THEREFORE THE TOTAL RANK OF ALL HELPER MESSAGES SENT BY HELPER j IS EXACTLY sum_{m=1}^{mu+1} C(k-1, m-1) = beta!!
    #   4) For m = 0 (bottom layer): row k of W^{(1, empty)} = sum_b psi_{i,b} X^{(1)}_b + c_1 * phi_i * X^{(0)} = sum_b psi_{i,b} U^{(0)}_{b, empty} = psi_i^T V^{(0)} (since X^{(0)} = 0)!!

    c_vals = [0] * (mu + 2)
    for m in range(mu + 1, 0, -1):
        c_vals[m] = 1 if (mu + 1 - m) % 2 == 0 else 0

    eqs = []
    # 1) X^{(0)} = 0
    row = np.zeros(tot_raw, dtype=int)
    row[var_id(0, k, 0)] = 1
    eqs.append(row)
    # 2) Parity equations for m = 0..mu+1
    for m in range(mu + 2):
        for J in combinations(range(k), m + 1):
            row = np.zeros(tot_raw, dtype=int)
            for pos, x in enumerate(J):
                rem = tuple(y for y in J if y != x)
                sgn = 1 if pos % 2 == 0 else -1
                row[var_id(m, x, sub_idx[m][rem])] = sgn % P
            if m <= mu:
                row[var_id(m + 1, k, sub_idx[m + 1][J])] = (-1) % P
            eqs.append(row)

    E = np.array(eqs, dtype=int) % P
    # Compute nullspace of E over F_P -> basis of file space!
    # RREF of E:
    E_rref = E.copy()
    piv_cols = []
    r = 0
    for col in range(tot_raw):
        piv = None
        for i in range(r, E_rref.shape[0]):
            if E_rref[i, col] != 0:
                piv = i
                break
        if piv is None:
            continue
        E_rref[[r, piv]] = E_rref[[piv, r]]
        inv = pow(int(E_rref[r, col]), P - 2, P)
        E_rref[r] = (E_rref[r] * inv) % P
        for i in range(E_rref.shape[0]):
            if i != r and E_rref[i, col] != 0:
                E_rref[i] = (E_rref[i] - E_rref[i, col] * E_rref[r]) % P
        piv_cols.append(col)
        r += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(tot_raw) if c not in piv_set]
    B = len(free_cols)
    # Nullspace matrix N_mat of shape (tot_raw x B)
    N_mat = np.zeros((tot_raw, B), dtype=int)
    for j, fc in enumerate(free_cols):
        N_mat[fc, j] = 1
        for row_i, pc in enumerate(piv_cols):
            N_mat[pc, j] = (-E_rref[row_i, fc]) % P
    assert np.all((E @ N_mat) % P == 0)

    # Encoding matrix Psi (n x d): Vandermonde
    xs = list(range(1, n + 1))
    Psi = np.array([[pow(x, j, P) for j in range(d)] for x in xs], dtype=int)

    # Node storage matrices W[i] (alpha x B):
    # Stack psi_i^T V^{(m)} for m = 0..mu+1
    alpha = sum(len(subs[m]) for m in range(mu + 2))
    beta_expected = sum(len(list(combinations(range(k - 1), m - 1))) for m in range(1, mu + 2))

    # Store per-layer node matrices W_layer[i][m] (len(subs[m]) x B)
    W_layer = []
    W_mat = []
    for i in range(n):
        layers_i = []
        for m in range(mu + 2):
            M = np.zeros((len(subs[m]), B), dtype=int)
            for si in range(len(subs[m])):
                for row_v in range(d):
                    M[si] = (M[si] + Psi[i, row_v] * N_mat[var_id(m, row_v, si)]) % P
            layers_i.append(M)
        W_layer.append(layers_i)
        W_mat.append(np.vstack(layers_i))

    # 1. Verify ALL C(n, k) k-node reconstruction matrices have FULL rank B!
    min_rk = B + 1
    for S in combinations(range(n), k):
        rk = rank_mod(np.vstack([W_mat[i] for i in S]))
        if rk < min_rk:
            min_rk = rk

    # 2. Verify helper message rank <= beta_expected AND exact repair of EVERY node i from EVERY C(n-1, d) helper set H!
    max_msg_rk = 0
    repair_ok = True
    for i in range(n):
        # Compute helper message matrix S_{j->i} for all j != i
        msgs = {}
        for j in range(n):
            if j == i:
                continue
            rows_ji = []
            for m in range(1, mu + 2):
                for L in subs[m - 1]:
                    vec = np.zeros(B, dtype=int)
                    for b in range(k):
                        if b in L:
                            continue
                        Lu = tuple(sorted(L + (b,)))
                        pos = Lu.index(b)
                        sgn = 1 if pos % 2 == 0 else -1
                        vec = (vec + sgn * Psi[i, b] * W_layer[j][m][sub_idx[m][Lu]]) % P
                    if c_vals[m] != 0:
                        vec = (vec + c_vals[m] * Psi[i, k] * W_layer[j][m - 1][sub_idx[m - 1][L]]) % P
                    rows_ji.append(vec)
            M_ji = np.array(rows_ji, dtype=int) % P
            rk_ji = rank_mod(M_ji)
            if rk_ji > max_msg_rk:
                max_msg_rk = rk_ji
            msgs[j] = M_ji
        # Check EVERY C(n-1, d) helper set H!
        others = [j for j in range(n) if j != i]
        for H in combinations(others, d):
            R_H = np.vstack([msgs[j] for j in H])
            if rank_mod(R_H) != rank_mod(np.vstack([R_H, W_mat[i]])):
                repair_ok = False
                break
        if not repair_ok:
            break

    print(f"Cascade(n={n}, k={k}, d={d}, mu={mu}) over F_{P}:")
    print(f"  (alpha, beta, B) = ({alpha}, {beta_expected}, {B}) -> ({Fraction(alpha, B)}, {Fraction(beta_expected, B)})")
    print(f"  ALL C({n},{k})={len(list(combinations(range(n), k)))} reconstruction ranks: min={min_rk}/{B} {'PASS' if min_rk == B else 'FAIL'}")
    print(f"  Max helper-message rank: {max_msg_rk}/{beta_expected} {'PASS' if max_msg_rk <= beta_expected else 'FAIL'}")
    print(f"  Exact repair for ALL {n} nodes x ALL C({n-1},{d}) helper sets: {'PASS' if repair_ok else 'FAIL'}")
    assert min_rk == B and max_msg_rk <= beta_expected and repair_ok


if __name__ == "__main__":
    build_and_verify_cascade_t1(5, 3, 1)
    build_and_verify_cascade_t1(6, 3, 1)
    build_and_verify_cascade_t1(6, 4, 1)
    build_and_verify_cascade_t1(6, 4, 2)
    build_and_verify_cascade_t1(7, 4, 1)
    build_and_verify_cascade_t1(7, 4, 2)
    build_and_verify_cascade_t1(7, 5, 1)
    build_and_verify_cascade_t1(7, 5, 2)
    build_and_verify_cascade_t1(7, 5, 3)
