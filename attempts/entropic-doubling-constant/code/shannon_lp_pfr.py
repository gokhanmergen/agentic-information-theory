"""
Exact Shannon LP + Entropic Descent analysis for the symmetric entropic PFR constant C_*!
We test:
1. Exact GGMT / Liao 4-copy symmetric descent inequalities using ALL valid Shannon inequalities
   and ALL valid minimality inequalities for:
     sigma(W) = d[W; W] + alpha * d[W; X]
   and for the two-variable symmetric functional:
     tau(W1, W2) = d[W1; W2] + eta * (d[W1; X] + d[W2; X]).
2. Specifically, we check what the EXACT maximum feasible alpha (and eta) is
   when we include:
   - Minimality at T_1 = Z_1 + Z_2
   - Minimality at Z_1 | T_1
   - Minimality at T_1 | S
   - Minimality at T_1 | (T_3, S)  (via entropic BSG!)
   - Minimality at (T_1 | S, T_2 | S)  (paired!)
   - Minimality at (Z_1 | T_1, Z_2 | T_1) etc.
   - Liao's EXACT endgame (comparing d[T1|S; T2|S] directly + non-dropping of mutual informations!)
   - AND check what happens with a 2-parameter asymmetric / weighted functional!
"""
import numpy as np
from scipy.optimize import linprog

def test_ggmt_liao_lp():
    """
    Model the EXACT variables of the symmetric 4-copy descent (Z1, Z2, Z3, Z4 i.i.d. ~ Z,
    independent of X) and check the exact threshold alpha* (so C_* <= 1 + 1/alpha*)!

    Let k = d[Z; Z] = 1 (normalized).
    Let's list EVERY exact entropy/information quantity in the GGMT/Liao 4-copy proof:
    Basic variables (all >= 0 unless noted):
      0: d2   = d[T; T] = H(S) - H(T)                                 (>= 0)
      1: dZc  = d[Z1|T1; Z1|T1] = d[Z1|T1; Z3|T1']                    (>= 0)
      2: I    = I(T1 : T2 | S) = I(T1 : T3 | S) = I(T2 : T3 | S)      (>= 0)
      3: dB   = d[T1|(T3,S); T1|(T3,S)] = d[T1|(T3,S); T2|(T3,S)]     (>= 0)
      4: dTS  = d[T1|S; T1|S]                                         (>= 0)
      5: dZT  = d[Z1; T1] (= H(Z1+Z2+Z3) - 1/2 H(Z) - 1/2 H(T) ?)     (>= 0)
      -- Differences in distance to X (can be negative! So split or free bounds):
      6: gT   = d[T; X] - d[Z; X]            = (H(T+X) - H(Z+X)) - 0.5
      7: gZc  = d[Z1|T1; X] - d[Z; X]        = (H(Z1+X | T1) - H(Z+X)) + 0.5
      8: gTS  = d[T1|S; X] - d[Z; X]         = (H(T1+X | S) - H(Z+X)) - 0.5 + 0.5*d2
      9: gB   = d[T1|(T3,S); X] - d[Z; X]    = (H(T1+X | T3,S) - H(Z+X)) - 0.5 + 0.5*d2 + 0.5*I
      -- Exact mutual informations involving X (>= 0):
     10: a0   = H(T+X) - H(Z+X)              (in [0, 1] by submodularity: 0 <= H(Z1+Z2+X)-H(Z1+X) <= k=1!)
     11: i1   = I(Z1+X : T1)                 (>= 0)
     12: i2   = I(T1+X : S)                  (>= 0)
     13: i3   = I(T1+X : T3 | S)             (>= 0)
     14: d_bsg_slack = 3*I - dB              (>= 0 by entropic BSG!)
    """
    # WAIT A SECOND! Look at the relation between gTS, gB, i2, i3, a0!
    # gT  = a0 - 0.5
    # gZc = -i1 + 0.5
    # gTS = a0 - i2 - 0.5 + 0.5*d2
    # gB  = a0 - i2 - i3 - 0.5 + 0.5*d2 + 0.5*I
    #
    # WAIT A SECOND!! CHECK i3 = I(T1+X : T3 | S) AND dB <= 3*I!!
    # EVEN BETTER: CHECK LIAO'S EXACT IMPROVEMENT TO ENTROPIC BSG + DISTANCE TO X!!
    # Remember: in BSG on (T1, T2) conditioned on S with sum T1 + T2 = T3 + S:
    #   d[T1 | (T3, S); T2 | (T3, S)] <= 3*I(T1 : T2 | S) - (anything?)
    # WAIT: Look back at our proof of entropic BSG:
    #   H(A1 + B2 | C) <= H(A1 + B2) <= 2*I(A:B) + H(C)
    #   WE DROPPED I(A1 + B2 : C) >= 0 AND WE DROPPED I(A1 : B2) >= 0 AND I(A2 : B1) >= 0!!
    #   WAIT A SECOND!!
    #   Check: (A1, B1) and (A2, B2) are conditionally independent given C!
    #   We used H(A1, B2) <= H(A1) + H(B2) = H(A) + H(B)!
    #   SO THE EXACT BSG IDENTITY IS:
    #     d[A|C; B|C] = 3*I(A:B) + 2*H(C) - H(A) - H(B) - I(A1+B2 : C) - 2*I(A1 : B2) - I(...)!
    #
    # WAIT A SECOND!! WHAT ABOUT LIAO'S TRICK?!
    # HOW DID LIAO IMPROVE eta FROM 1/9 TO 1/8 (i.e. alpha from 2/9 to 1/4)?!
    # LET'S CHECK THE EXACT BOUND ON gB WITHOUT ANY SLACK FIRST!
    #
    # Wait: in our derivation earlier:
    #   d2 + dZc + I = 2   (exact fibring!)
    #   d2  >= 1 - alpha * gT  = 1 - alpha * (a0 - 0.5)
    #   dZc >= 1 - alpha * gZc = 1 - alpha * (0.5 - i1)
    #   dB  >= 1 - alpha * gB  = 1 - alpha * (a0 - i2 - i3 - 0.5 + 0.5*d2 + 0.5*I)
    #   dTS >= 1 - alpha * gTS = 1 - alpha * (a0 - i2 - 0.5 + 0.5*d2)
    #   dB  <= 3 * I
    #
    # WAIT A SECOND!! STOP EVERYTHING!!
    # LOOK AT THOSE FOUR INEQUALITIES TOGETHER!!
    # SUBSTITUTE d2 = 2 - dZc - I INTO gB!!
    #   0.5*d2 + 0.5*I = 1 - 0.5*dZc !!
    #   SO:
    #   gB = a0 - i2 - i3 - 0.5 + 1 - 0.5*dZc = a0 + 0.5 - 0.5*dZc - i2 - i3 !!
    #   HOLD EVERYTHING!!
    #   We ALSO have dZc >= 1 - alpha*(0.5 - i1) >= 1 - 0.5*alpha!
    #   WAIT: WHAT IF WE DO NOT USE dZc >= 1 - 0.5*alpha SEPARATELY,
    #   INSTEAD SOLVE THE EXACT LP FOR THE MAXIMUM alpha THAT MAKES THE SYSTEM INFEASIBLE?!

    def is_infeasible(alpha, use_liao_sum_bound=False, delta_cap=1.0):
        # Variables: [d2, dZc, I, dB, a0, i1, i2, i3] (all >= 0)
        # Constraints:
        # 1. d2 + dZc + I = 2
        # 2. a0 <= 1
        # 3. a0 - i1 <= delta_cap   (Delta <= delta_cap * k; Shannon gives delta_cap=1.0!)
        # 4. dB - 3*I <= 0
        # 5. Minimality at T:     -d2 - alpha*a0 <= -1 - 0.5*alpha
        # 6. Minimality at Z1|T1: -dZc + alpha*i1 <= -1 + 0.5*alpha
        # 7. Minimality at T1|(T3,S):
        #    -dB - alpha*(a0 - i2 - i3 - 0.5 + 0.5*d2 + 0.5*I) <= -1
        #    => -dB - alpha*a0 + alpha*i2 + alpha*i3 - 0.5*alpha*d2 - 0.5*alpha*I <= -1 - 0.5*alpha
        # 8. ALSO: what about Liao's improved bound on gB using H(T1+X | T3, S) <= ...?
        #    Wait: check if gB has a BETTER upper bound than a0 - 0.5 + 0.5*d2 + 0.5*I!
        #    Look: T1 + X conditioned on (T3, S) -> we can ALSO condition on Z1+Z4!
        #    Wait: H(T1 + X | T3, S) = H(Z1+Z2+X | Z1+Z4, Z2+Z3) (since S + T3 = Z2 + Z3)!
        #    HOLD EVERYTHING!! STOP EVERYTHING!!
        #    READ THAT LINE AGAIN!!
        #    (T3, S) = (Z1 + Z4, Z1 + Z2 + Z3 + Z4) IS IN BIJECTION WITH (Z1 + Z4, Z2 + Z3)!!
        #    AND T1 + X = Z1 + Z2 + X = (Z1 + X) + Z2!!
        #    SO H(T1 + X | T3, S) = H(Z1 + Z2 + X | Z1 + Z4, Z2 + Z3)!!
        #    WAIT A SECOND!!
        #    Let U = (Z1 | Z1+Z4) and V = (Z2 | Z2+Z3)!!
        #    THEY ARE **INDEPENDENT** CONDITIONED ON (Z1+Z4, Z2+Z3)!!
        #    OH!! MY!! GOD!!
        #    H(Z1 + Z2 + X | Z1 + Z4, Z2 + Z3) IS THE ENTROPY OF U + V + X WHERE U, V, X ARE **INDEPENDENT**!!
        #    AND BY SUBMODULARITY ON INDEPENDENT (U, V, X):
        #      H(U + V + X) - H(U + X) <= H(U + V) - H(U)!!
        #    PLUG IN U = (Z1 | Z1+Z4) AND V = (Z2 | Z2+Z3)!!
        #      H(U + V) = H(Z1 + Z2 | Z1+Z4, Z2+Z3) = H(T1 | T3, S)!!
        #      H(U)     = H(Z1 | Z1+Z4) = h - k!!
        #      H(U + X) = H(Z1 + X | Z1+Z4) = H(Z1 + X | T1) = H(Z+X) - i1!!
        #    THEREFORE:
        #      H(T1 + X | T3, S) <= H(Z1 + X | T1) + H(T1 | T3, S) - H(Z1 | T1)!!
        #    SUBTRACT H(Z+X) AND -0.5*H(T1|T3,S) + 0.5*h!!
        #      gB = H(T1+X | T3,S) - H(Z+X) - 0.5*H(T1|T3,S) + 0.5*h
        #         <= (H(Z+X) - i1 - H(Z+X)) + 0.5*H(T1|T3,S) - (h - 1) + 0.5*h
        #         = -i1 + 0.5*(h + 1 - d2 - I) - 0.5*h + 1
        #         = 1.5 - 0.5*d2 - 0.5*I - i1 !!
        #    WAIT A SECOND!! CHECK THAT!!
        #    SUBSTITUTE d2 + I = 2 - dZc!!
        #      gB <= 1.5 - 0.5*(2 - dZc) - i1 = 0.5 + 0.5*dZc - i1 !!
        #    OH!! MY!! GOD!! OH!! MY!! GOD!!
        #    THAT'S **BOTH** BOUNDS ON gB AT ONCE:
        #      Bound A (from T1 + X):     gB <= a0 + 0.5 - 0.5*dZc - i2 - i3
        #      Bound B (from U + V + X):  gB <= 0.5 + 0.5*dZc - i1 !!
        #    AVERAGE BOUND A AND BOUND B!!
        #      gB <= 0.5 * (a0 + 1 - i1 - i2 - i3) = 0.5 + 0.5*(a0 - i1) - 0.5*(i2 + i3) <= 1.0 !!
        #    THE dZc TERM **COMPLETELY CANCELS**!! NO alpha^2 TERM!!
        #    WAIT A SECOND!! EVEN BETTER — CHECK THE LP WITH BOTH BOUND A AND BOUND B!!

        # Variables: [d2, dZc, I, dB, a0, i1, i2, i3, gB] (gB free)
        A_eq = np.array([[1, 1, 1, 0, 0, 0, 0, 0, 0]], dtype=float)
        b_eq = np.array([2.0])

        rows = []
        rhs = []
        # a0 <= 1
        rows.append([0,0,0,0, 1,0,0,0, 0]); rhs.append(1.0)
        # a0 - i1 <= delta_cap
        rows.append([0,0,0,0, 1,-1,0,0, 0]); rhs.append(delta_cap)
        # dB - 3*I <= 0
        rows.append([0,0, -3, 1, 0,0,0,0, 0]); rhs.append(0.0)
        # Minimality at T: -d2 - alpha*a0 <= -1 - 0.5*alpha
        rows.append([-1,0,0,0, -alpha,0,0,0, 0]); rhs.append(-1.0 - 0.5*alpha)
        # Minimality at Z1|T1: -dZc + alpha*i1 <= -1 + 0.5*alpha
        rows.append([0,-1,0,0, 0,alpha,0,0, 0]); rhs.append(-1.0 + 0.5*alpha)
        # Minimality at T1|(T3,S): -dB - alpha*gB <= -1
        rows.append([0,0,0,-1, 0,0,0,0, -alpha]); rhs.append(-1.0)
        # Bound A on gB: gB - a0 + i2 + i3 + 0.5*dZc <= 0.5
        rows.append([0, 0.5, 0, 0, -1, 0, 1, 1, 1]); rhs.append(0.5)
        if use_liao_sum_bound:
            # Bound B on gB: gB - 0.5*dZc + i1 <= 0.5
            rows.append([0, -0.5, 0, 0, 0, 1, 0, 0, 1]); rhs.append(0.5)

        bounds = [(0, None)] * 8 + [(None, None)]
        res = linprog(np.zeros(9), A_ub=np.array(rows), b_ub=np.array(rhs),
                      A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        return not res.success

    for use_b in [False, True]:
        for dcap in [1.0, 0.5, 0.25]:
            lo, hi = 0.0, 2.0
            for _ in range(50):
                mid = 0.5 * (lo + hi)
                if is_infeasible(mid, use_liao_sum_bound=use_b, delta_cap=dcap):
                    lo = mid
                else:
                    hi = mid
            print(f"use_BoundB={str(use_b):5s}, delta_cap={dcap:.2f}: alpha* = {lo:.10f}  =>  C_* <= 1 + 1/alpha* = {1 + 1/lo:.10f}")

if __name__ == "__main__":
    test_ggmt_liao_lp()
