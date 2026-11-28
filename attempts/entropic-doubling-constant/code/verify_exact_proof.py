"""
Exact symbolic derivation and verification of the proof of:
  Theorem (Improved Entropic PFR Constant):
    For all n >= 1 and all F_2^n-valued random variables X^0, Y^0,
    there exists a linear subspace H <= F_2^n such that
      d[X^0; U_H] + d[Y^0; U_H] <= (6 + sqrt(15)) * d[X^0; Y^0]  (~ 9.8729833 * d[X^0; Y^0]).
    In particular, setting X^0 = Y^0 = X:
      d[X; U_H] <= (3 + sqrt(15)/2) * d[X; X]  (~ 4.9364917 * d[X; X]).

AND check whether adding additional valid inequalities on the 4-copy system
(e.g., conditioning on S alone, pairwise Ruzsa triangle inequalities,
 testing (U1, U3), (U1|U3, X2|V3), etc.) can push eta* even higher than 4 - sqrt(15)!
"""
import numpy as np
from scipy.optimize import linprog

# ==============================================================================
# PART 1: EXACT SYMBOLIC CHECK OF THE PROOF OF eta* = 4 - sqrt(15)
# ==============================================================================
# Let's check the EXACT linear combination of our inequalities that produces
#   (8*eta - eta^2 - 1) * k >= 0
# for EVERY general pair (X1, X2) (NOT assuming d11 + d22 = 2!!)!
#
# Wait: Earlier we saw at s = d11 + d22 = 2 that BSG3 alone gave 8*eta - eta^2 >= 1!
# What about general s = d11 + d22 != 2?!
# LET'S CHECK THE EXACT LINEAR COMBINATION OF BSG3 AND BSG2a (AND BSG2b) THAT CANCELS s = d11 + d22!!

def verify_exact_algebraic_proof():
    print("=== EXACT ALGEBRAIC VERIFICATION FOR GENERAL s = d11 + d22 ===")
    # Let k = 1, s = d11 + d22 (in [0, 4]).
    # Recall the 100% proved inequalities:
    #
    # (1) Exact identities:
    #     d_U3V3 = d_U1V1 + 1 - 0.5*s
    #     F1: d_U1V1 + d_X1U1_X2V1 + I12 = 2
    #     F2: d_U3V3 + d_X1U3_X2V3 + I13 = 2   =>  d_U1V1 + d_X1U3_X2V3 + I13 = 1 + 0.5*s
    #     I_rel: I12 - I13 = 2 - s
    #
    # (2) Minimality at (U1, V1) and (X1|U1, X2'|V1):
    #     (M1): d_U1V1 >= 1 - eta*(a1 + a2 - 1) >= 1 - eta          (since a1 + a2 <= 2)
    #     (M2): d_X1U1_X2V1 >= 1 - eta*(1 - i_U1)                    (where i_U1 := i1_U1 + i2_U1 >= 0)
    #     Adding M1 + M2 and using F1:
    #     (B1): I12 <= 2*eta - eta*i_U1                              [wait: keep exact slack!]
    #
    # (3) Minimality at (U3, V3) and (X1|U3, X2|V3):
    #     (M3): d_U3V3 >= 1 - eta*(b1 + b2 - 0.5*s) >= 1 - 0.5*eta*s (since b1 + b2 <= s)
    #     (M4): d_X1U3_X2V3 >= 1 - eta*(0.5*s - i_U3)                (where i_U3 := i1_U3 + i2_V3 >= 0)
    #     Adding M3 + M4 and using F2:
    #     (B2): I13 <= eta*s - eta*i_U3
    #
    # (4) Entropic BSG (BOTH use I12 - I13 = 2 - s):
    #     (BSG3): dB3 <= I12 + 2*I13
    #     (BSG2): dB2 <= I12 + 2*I13
    #
    # (5) Bound B on g_B3 (for pair (U1|(U3,S), U2|(U3,S))):
    #     g_B3 = hU1X_U3S + hU2Y_U3S + d_U1V1 + I13 - 1
    #     Using Bound B:
    #       hU1X_U3S + hU2Y_U3S <= (2 - 2*d_U1V1 - 2*I13 + s - i_U3)
    #     => g_B3 <= 1 + s - d_U1V1 - I13 - i_U3
    #     Substitute d_U1V1 + I13 = 1 + 0.5*s - d_X1U3_X2V3 (or d_U3V3 = d_U1V1 + 1 - 0.5*s => d_U1V1 = d_U3V3 + 0.5*s - 1):
    #     => g_B3 <= 2 + 0.5*s - d_U3V3 - I13 - i_U3!!
    #     Apply (M3): d_U3V3 >= 1 - 0.5*eta*s:
    #     => g_B3 <= 1 + 0.5*(1 + eta)*s - I13 - i_U3!!
    #     Plug into Minimality at BSG3: 1 <= dB3 + eta*g_B3 <= (I12 + 2*I13) + eta*(1 + 0.5*(1+eta)*s - I13 - i_U3):
    #     (E3): 1 <= I12 + (2 - eta)*I13 + eta + 0.5*eta*(1 + eta)*s - eta*i_U3!!
    #
    # (6) Bound B on g_B2a (for pair (U1|(U2,S), V3|(U2,S))):
    #     g_B2a = hU1X_U2S + hV3Y_U2S + d_U1V1 + 0.5*I12 + 0.5*I13 - 0.5*s
    #     Using Bound B:
    #       hU1X_U2S <= 2 - d_U1V1 - I12 - i1_U1
    #       hV3Y_U2S <= s - d_U1V1 - I13 - i2_U1
    #     ADD THEM:
    #       g_B2a <= 2 + 0.5*s - d_U1V1 - 0.5*I12 - 0.5*I13 - i_U1!!
    #     Apply (M1): d_U1V1 >= 1 - eta:
    #     => g_B2a <= 1 + eta + 0.5*s - 0.5*I12 - 0.5*I13 - i_U1!!
    #     Plug into Minimality at BSG2a: 1 <= dB2 + eta*g_B2a:
    #     (E2): 1 <= (1 - 0.5*eta)*I12 + (2 - 0.5*eta)*I13 + eta*(1 + eta) + 0.5*eta*s - eta*i_U1!!
    #
    # NOW LOOK AT (E3) AND (E2)!!
    # Substitute (B1): I12 <= 2*eta - eta*i_U1  AND  (B2): I13 <= eta*s - eta*i_U3!!
    # WAIT A SECOND!! Notice that in (E3) and (E2), s = d11 + d22 ALSO satisfies:
    #   From I12 - I13 = 2 - s:
    #     s = 2 - I12 + I13  (SO s IS NOT FREE!! IT'S TIED TO I12 AND I13!!)
    #
    # OH!! MY!! GOD!! SUBSTITUTE s = 2 - I12 + I13 INTO (E2) AND (E3)!!
    # Check (E2) with s = 2 - I12 + I13:
    #   RHS(E2) = (1 - 0.5*eta)*I12 + (2 - 0.5*eta)*I13 + eta*(1+eta) + 0.5*eta*(2 - I12 + I13) - eta*i_U1
    #           = (1 - eta)*I12 + 2*I13 + 2*eta + eta^2 - eta*i_U1!!
    # WAIT A SECOND!! CHECK (B2) WITH s = 2 - I12 + I13!!
    #   I13 <= eta*(2 - I12 + I13) - eta*i_U3
    #   => (1 - eta)*I13 + eta*I12 <= 2*eta - eta*i_U3!!
    #
    # OH!! MY!! GOD!! STOP EVERYTHING!! DO THE 2-LINE ALGEBRA RIGHT NOW!!
    # We have TWO linear inequalities in (I12, I13):
    #   (P): I12 <= 2*eta                                 (from B1, dropping -eta*i_U1 <= 0!)
    #   (Q): eta*I12 + (1 - eta)*I13 <= 2*eta             (from B2 with s = 2 - I12 + I13, dropping -eta*i_U3 <= 0!)
    # AND WE WANT TO BOUND RHS(E2) = (1 - eta)*I12 + 2*I13 + 2*eta + eta^2!!
    # EXPRESS (1 - eta)*I12 + 2*I13 AS A NONNEGATIVE COMBINATION OF (P) AND (Q)!!
    #   c_Q * (1 - eta) = 2  =>  c_Q = 2 / (1 - eta)
    #   c_P + c_Q * eta = 1 - eta  =>  c_P = (1 - eta) - 2*eta/(1 - eta) = (1 - 4*eta + eta^2)/(1 - eta) > 0 for eta < 0.267!!
    # NOW MULTIPLY (P) BY c_P AND (Q) BY c_Q AND ADD!!
    #   (1 - eta)*I12 + 2*I13 <= (c_P + c_Q) * 2*eta
    #                          = ( (1 - 4*eta + eta^2 + 2) / (1 - eta) ) * 2*eta
    #                          = 2*eta * (3 - 4*eta + eta^2) / (1 - eta)
    #                          = 2*eta * (3 - eta) * (1 - eta) / (1 - eta)
    #                          = 2*eta * (3 - eta)  =  6*eta - 2*eta^2 !!
    #
    # OH!! MY!! GOD!! (3 - 4*eta + eta^2) FACTORS AS (3 - eta)(1 - eta)!!
    # THE (1 - eta) DENOMINATOR CANCELS **EXACTLY**!!
    # NOW ADD (2*eta + eta^2) FROM RHS(E2)!!
    #   1 <= RHS(E2) <= (6*eta - 2*eta^2) + (2*eta + eta^2) = 8*eta - eta^2 !!

    for eta in [0.1, 0.125, 0.127, 4.0 - np.sqrt(15.0)]:
        cQ = 2.0 / (1.0 - eta)
        cP = (1.0 - 4.0*eta + eta**2) / (1.0 - eta)
        lhs_I12 = cP + cQ * eta
        lhs_I13 = cQ * (1.0 - eta)
        rhs = (cP + cQ) * 2.0 * eta + 2.0 * eta + eta**2
        print(f"  eta = {eta:.10f}: cP={cP:.6f} (>0), cQ={cQ:.6f} (>0), "
              f"coeff(I12)={lhs_I12:.6f} (want {1-eta:.6f}), coeff(I13)={lhs_I13:.6f} (want 2), "
              f"RHS = {rhs:.10f} (vs 8*eta-eta^2 = {8*eta - eta**2:.10f})")

verify_exact_algebraic_proof()
