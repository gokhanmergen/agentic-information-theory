"""
EXACT Two-Variable Entropic Descent LP for GGMT (2023) / Liao (2024) and improvements!

Setup:
Fix arbitrary X^0, Y^0 on F_2^n (or X^0 = Y^0 = X in the symmetric case).
Fix eta > 0, and let (X1, X2) minimize
    tau[W1; W2] := d[W1; W2] + eta * (d[W1; X^0] + d[W2; Y^0]).
Normalize k := d[X1; X2] = 1 (assuming k > 0 for contradiction).

Take 4 independent random variables: X1, X2, X1', X2' (with X1, X1' ~ law(X1) and X2, X2' ~ law(X2)),
independent of X^0, Y^0.
Define the 3 complementary sum pairs (all summing to S = X1 + X2 + X1' + X2'):
    U1 = X1 + X2,   V1 = X1' + X2'   (i.i.d. ~ X1 + X2)
    U2 = X1 + X2',  V2 = X2  + X1'   (i.i.d. ~ X1 + X2)
    U3 = X1 + X1',  V3 = X2  + X2'   (independent: U3 ~ X1+X1', V3 ~ X2+X2')

Note: U1 + U2 + U3 = S, and (U3, S) <-> (U3, V3), (U1, S) <-> (U1, V1), (U2, S) <-> (U2, V2)!

Let's write EVERY SINGLE EXACT identity and EVERY valid inequality for general (X1, X2)!
"""
import numpy as np
from scipy.optimize import linprog

def build_and_solve_two_var_lp(eta, include_bound_B=True, include_extra_cond=True, include_sym_swap=False):
    r"""
    Check if the LP system for general (X1, X2) is INFEASIBLE at given eta.
    If infeasible, then k = d[X1; X2] = 0 is PROVED, implying:
      d[X^0; U_H] + d[Y^0; U_H] <= (2 + 1/eta) * d[X^0; Y^0]
      and in particular (for X^0 = Y^0 = X):
      d[X; U_H] <= (1 + 1/(2*eta)) * d[X; X].

    Let's carefully verify EVERY variable and EVERY constraint!
    Normalize:
      k = d[X1; X2] = 1
      h1 = H(X1), h2 = H(X2)  -> can shift without loss? Keep only invariant differences!
    Let's define entropy differences relative to h_avg = (H(X1) + H(X2))/2, or track:
      delta_H = H(X1) - H(X2)  (free, in [-2, 2] since H(X1+X2) >= max(H(X1),H(X2)) => |H(X1)-H(X2)| <= 2*k = 2!)
    Check that!
      k = H(X1+X2) - 0.5*H(X1) - 0.5*H(X2) = 1.
      Since H(X1+X2) >= H(X1) and H(X1+X2) >= H(X2):
        H(X1) - H(X2) = 2*(H(X1) - 0.5*(H(X1)+H(X2))) <= 2*(H(X1+X2) - 0.5*(H(X1)+H(X2))) = 2k = 2!
      So delta_H := H(X1) - H(X2) satisfies -2 <= delta_H <= 2!

    Now define ALL basic nonnegative distances and mutual informations (all relative to k = 1):
      Let:
      -- Self-distances:
         d11 = d[X1; X1] = H(U3) - H(X1)        (>= 0, and <= 2 by Ruzsa triangle ineq!)
         d22 = d[X2; X2] = H(V3) - H(X2)        (>= 0, and <= 2 by Ruzsa triangle ineq!)
      -- Sums of two:
         d_U1V1 = d[U1; V1] = H(S) - H(U1)      (>= 0)
         d_U3V3 = d[U3; V3] = H(S) - 0.5*H(U3) - 0.5*H(V3) (>= 0)
         WAIT: Exact relation between d_U1V1 and d_U3V3!
           H(U1) = h_avg + 1
           H(U3) = h1 + d11,  H(V3) = h2 + d22
           => 0.5*(H(U3) + H(V3)) = h_avg + 0.5*(d11 + d22)
           => d_U3V3 - d_U1V1 = H(U1) - 0.5*(H(U3) + H(V3)) = 1 - 0.5*(d11 + d22)!!
           EXACT IDENTITY: d_U3V3 = d_U1V1 + 1 - 0.5*(d11 + d22)!!

      -- Conditional distances from Fibring:
         1. Fibring on A=(X1, X2), B=(X2', X1') with pi(a,b)=a+b (Wait: A+B=(X1+X2', X2+X1')=(U2, V2)):
            pi(A) = X1+X2 = U1, pi(B) = X2'+X1' = V1.
            d[A; B] = d[X1; X2'] + d[X2; X1'] = 2k = 2!
            A|pi(A) = X1|U1 (in bijection with X2|U1), B|pi(B) = X2'|V1 (in bijection with X1'|V1).
            Check which pair! A+B = (X1+X2', X2+X1'), so given U1, V1, the sum is X1+X2' = U2!
            So d[A|pi(A); B|pi(B)] = d[X1|U1; X2'|V1] = d[X1|U1; X2|V1]!!
            Mutual info term: I((U2, V2) : (U1, V1) | S) = I(U1 : U2 | S) =: I12!!
            EXACT FIBRING IDENTITY 1:
              d_U1V1 + d_X1U1_X2V1 + I12 = 2!!

         2. Fibring on A=(X1, X1'), B=(X2, X2') with pi(a,b)=a+b (A+B=(U1, V1)):
            pi(A) = U3, pi(B) = V3.
            d[A; B] = d[X1; X2] + d[X1'; X2'] = 2k = 2!
            d[A|pi(A); B|pi(B)] = d[X1|U3; X2|V3]!!
            Mutual info term: I((U1, V1) : (U3, V3) | S) = I(U1 : U3 | S) =: I13!!
            (By symmetry X2 <-> X2', I(U2 : U3 | S) = I(U1 : U3 | S) = I13!!)
            EXACT FIBRING IDENTITY 2:
              d_U3V3 + d_X1U3_X2V3 + I13 = 2!!

         3. Fibring on A=(X1, X2), B=(X1', X2') with pi(a,b)=a+b (A+B=(U3, V3)):
            d[A; B] = d11 + d22!
            pi(A) = U1, pi(B) = V1 -> d[pi(A); pi(B)] = d_U1V1!
            d[A|pi(A); B|pi(B)] = d[X1|U1; X1'|V1] = d[X2|U1; X2'|V1]!!
            Mutual info term: I((U3, V3) : (U1, V1) | S) = I13!!
            EXACT FIBRING IDENTITY 3:
              d_U1V1 + d_X1U1_X1V1 + I13 = d11 + d22!!

      -- ENTROPIC BSG ON (U1, U2, U3) CONDITIONED ON S!!
         Remember U1 + U2 = U3 + S!
         Conditioned on S, let's apply entropic BSG in ALL THREE WAYS!!
         Wait: check the entropies of U1|S, U2|S, U3|S:
           H(U1 | S) = H(U2 | S) = 2*H(U1) - H(S) = H(U1) - d_U1V1 = h_avg + 1 - d_U1V1.
           H(U3 | S) = H(U3, V3) - H(S) = H(U3) + H(V3) - H(S)
                     = 2*h_avg + d11 + d22 - (h_avg + 1 + d_U1V1)
                     = h_avg + d11 + d22 - 1 - d_U1V1!!
         LOOK AT THE ENTROPY DIFFERENCE:
           H(U3 | S) - H(U1 | S) = (d11 + d22) - 2!!
         Let D := d11 + d22 - 2 (note: d11 + d22 = 2 + D; can be positive or negative, in [-2, 2])!
         WAIT A SECOND!! CHECK THAT!!
         For ANY three variables (A, B, C) with A + B = C (conditioned on S):
           d[A | (C, S); B | (C, S)] <= 3*I(A : B | S) + 2*H(C | S) - H(A | S) - H(B | S)!!
         APPLY THIS IN ALL THREE PERMUTATIONS OF (U1, U2, U3)!!
         (BSG-3): A = U1, B = U2, C = U3:
           dB3 := d[U1 | (U3, S); U2 | (U3, S)] <= 3*I12 + 2*(H(U3|S) - H(U1|S)) = 3*I12 + 2*(d11 + d22 - 2)!!
         (BSG-2): A = U1, B = U3, C = U2:
           dB2 := d[U1 | (U2, S); U3 | (U2, S)] <= 3*I13 + 2*H(U2|S) - H(U1|S) - H(U3|S)
                = 3*I13 + (H(U1|S) - H(U3|S)) = 3*I13 + (2 - d11 - d22)!!
         (BSG-1): A = U2, B = U3, C = U1 -> identical to BSG-2 by symmetry!

         WAIT A SECOND!! LOOK AT THE SUM OF (BSG-3) AND 2*(BSG-2)!!
           dB3 + 2*dB2 <= 3*I12 + 6*I13  (THE (d11 + d22 - 2) TERM CANCELS COMPLETELY!!)
         EVEN BETTER: We ALSO have the EXACT symmetry between U3 and V3!
         Given S, V3 = U3 + S, so conditioning on (U3, S) is IDENTICAL to conditioning on (V3, S),
         AND d[U1|(U2,S); V3|(U2,S)] = d[U1|(U2,S); U3|(U2,S)] = dB2!
         Wait: CHECK THE SYMMETRY OF U1, U2 GIVEN (U3, S):
           U1 = X1 + X2, U2 = X1 + X2', U3 = X1 + X1', V3 = X2 + X2'.
           Swapping X2 <-> X2' swaps U1 <-> U2 while keeping (U3, V3) = (U3, S) FIXED!
           So U1|(U3, S) and U2|(U3, S) have the EXACT SAME conditional law!

      -- NOW CHECK EVERY DISTANCE TO X^0 AND Y^0!!
         Recall:
           tau[W1; W2] - tau[X1; X2] = (d[W1; W2] - 1) + eta * ( (d[W1; X^0] - d[X1; X^0]) + (d[W2; Y^0] - d[X2; Y^0]) ) >= 0!
         Also, by swapping W1 and W2, we can ALSO test (W2, W1) if X^0 != Y^0:
           (d[W1; W2] - 1) + eta * ( (d[W2; X^0] - d[X1; X^0]) + (d[W1; Y^0] - d[X2; Y^0]) ) >= 0!
         (Wait: for general (X^0, Y^0), d[W; X^0] - d[X1; X^0] and d[W; Y^0] - d[X2; Y^0] are SEPARATE;
          when X^0 = Y^0 = X, we ALSO know d[X2; X] - d[X1; X] is just a single number, wait:
          actually for general (X^0, Y^0) we can only upper-bound d[W; X^0] - d[X1; X^0] when W is built from X1,
          AND d[W; Y^0] - d[X2; Y^0] when W is built from X2!)

         Let's compute EVERY distance-to-(X^0, Y^0) difference CAREFULLY (100% exact, checking H(X1) vs H(X2)!):
         Recall H(X1) - H(X2) = delta_H!
         So:
           H(U1) - H(X1) = (h_avg + 1) - (h_avg + 0.5*delta_H) = 1 - 0.5*delta_H
           H(U1) - H(X2) = (h_avg + 1) - (h_avg - 0.5*delta_H) = 1 + 0.5*delta_H

         1. For (W1, W2) = (U1, V1) (both ~ X1 + X2):
            - d[U1; X^0] - d[X1; X^0] = (H(X1+X2+X^0) - H(X1+X^0)) - 0.5*(H(U1) - H(X1))
              Let a1 := H(X1+X2+X^0) - H(X1+X^0).
              By submodularity on independent (X1, X2, X^0):
                0 <= a1 <= H(X1+X2) - H(X1) = 1 - 0.5*delta_H!
              So: d[U1; X^0] - d[X1; X^0] = a1 - 0.5 + 0.25*delta_H!
            - d[V1; Y^0] - d[X2; Y^0] = (H(X1+X2+Y^0) - H(X2+Y^0)) - 0.5*(H(U1) - H(X2))
              Let a2 := H(X1+X2+Y^0) - H(X2+Y^0).
              By submodularity on independent (X1, X2, Y^0):
                0 <= a2 <= H(X1+X2) - H(X2) = 1 + 0.5*delta_H!
              So: d[V1; Y^0] - d[X2; Y^0] = a2 - 0.5 - 0.25*delta_H!
            - SUM:
              g_U1V1 := (d[U1; X^0] - d[X1; X^0]) + (d[V1; Y^0] - d[X2; Y^0]) = a1 + a2 - 1 <= 1!!
              (Notice delta_H cancels completely!)

         2. For (W1, W2) = (X1|U1, X2'|V1):
            - H(X1 | U1) = H(X1, X2) - H(U1) = 2*h_avg - (h_avg + 1) = h_avg - 1!
              So H(X1) - H(X1|U1) = (h_avg + 0.5*delta_H) - (h_avg - 1) = 1 + 0.5*delta_H!
              Let i1_U1 := I(X1 + X^0 : U1) >= 0.
              d[X1|U1; X^0] - d[X1; X^0] = -i1_U1 + 0.5*(1 + 0.5*delta_H) = 0.5 + 0.25*delta_H - i1_U1!
            - H(X2 | U1) = h_avg - 1!
              So H(X2) - H(X2|U1) = 1 - 0.5*delta_H!
              Let i2_U1 := I(X2 + Y^0 : U1) >= 0.
              d[X2|U1; Y^0] - d[X2; Y^0] = -i2_U1 + 0.5*(1 - 0.5*delta_H) = 0.5 - 0.25*delta_H - i2_U1!
            - SUM:
              g_X1U1_X2V1 = 1 - i1_U1 - i2_U1 <= 1!!

         3. For (W1, W2) = (U3, V3) where U3 = X1+X1', V3 = X2+X2':
            - H(U3) - H(X1) = d11.
              Let b1 := H(X1+X1'+X^0) - H(X1+X^0). By submodularity: 0 <= b1 <= d11!
              d[U3; X^0] - d[X1; X^0] = b1 - 0.5*d11!
            - H(V3) - H(X2) = d22.
              Let b2 := H(X2+X2'+Y^0) - H(X2+Y^0). By submodularity: 0 <= b2 <= d22!
              d[V3; Y^0] - d[X2; Y^0] = b2 - 0.5*d22!
            - SUM:
              g_U3V3 = (b1 - 0.5*d11) + (b2 - 0.5*d22) <= 0.5*(d11 + d22)!!

         4. For (W1, W2) = (X1|U3, X2|V3):
            - H(X1 | U3) = 2*H(X1) - H(U3) = H(X1) - d11!
              Let i1_U3 := I(X1 + X^0 : U3) >= 0.
              d[X1|U3; X^0] - d[X1; X^0] = 0.5*d11 - i1_U3!
            - H(X2 | V3) = H(X2) - d22!
              Let i2_V3 := I(X2 + Y^0 : V3) >= 0.
              d[X2|V3; Y^0] - d[X2; Y^0] = 0.5*d22 - i2_V3!
            - SUM:
              g_X1U3_X2V3 = 0.5*(d11 + d22) - i1_U3 - i2_V3!!

         5. For (W1, W2) = (U1|(U3, S), U2|(U3, S))  [FROM BSG-3!!]:
            Compute H(U1 | U3, S) = H(U1 | S) - I13 = h_avg + 1 - d_U1V1 - I13!
            Wait: CHECK THAT!!
            I(U1 : U3 | S) = I13, NOT I12!!
            Check: H(U1 | U3, S) = H(U1 | S) - I(U1 : U3 | S) = h_avg + 1 - d_U1V1 - I13!!
            And H(U2 | U3, S) = H(U1 | U3, S) = h_avg + 1 - d_U1V1 - I13!
            So:
              0.5*(H(X1) + H(X2)) - 0.5*(H(U1|U3,S) + H(U2|U3,S)) = h_avg - (h_avg + 1 - d_U1V1 - I13)
                                                                  = d_U1V1 + I13 - 1!!
            Now bound H(U1 + X^0 | U3, S) - H(X1 + X^0) AND H(U2 + Y^0 | U3, S) - H(X2 + Y^0) IN TWO WAYS!!
            - **Bound A (drop conditioning on (U3, S)):**
              H(U1 + X^0 | U3, S) <= H(U1 + X^0) = H(X1 + X^0) + a1
              H(U2 + Y^0 | U3, S) <= H(U2 + Y^0) = H(X2 + Y^0) + a2
              Adding the entropy term (d_U1V1 + I13 - 1):
                g_B3 <= a1 + a2 + d_U1V1 + I13 - 1!!
              Check using Fibring 1 (d_U1V1 = 2 - d_X1U1_X2V1 - I12) or Fibring 2 (d_U3V3 = d_U1V1 + 1 - 0.5*(d11+d22) = 2 - d_X1U3_X2V3 - I13):
                WAIT A SECOND!! LOOK AT FIBRING 2:
                d_U1V1 + I13 = 1 + 0.5*(d11 + d22) - d_X1U3_X2V3!!
                SO BOUND A IS:
                g_B3 <= a1 + a2 + 0.5*(d11 + d22) - d_X1U3_X2V3!!
            - **Bound B (OUR NEW BOUND — using (U3, S) <-> (U3, V3) and conditional independence of (X1|U3, X2|V3, X^0)!!):**
              H(U1 + X^0 | U3, V3) - H(X1 + X^0 | U3) <= H(U1 | U3, V3) - H(X1 | U3)
              H(U2 + Y^0 | U3, V3) - H(X2 + Y^0 | V3) <= H(U2 | U3, V3) - H(X2 | V3)
              ADD THESE TWO INEQUALITIES!!
              - LHS: H(U1 + X^0 | U3, S) - (H(X1 + X^0) - i1_U3) + H(U2 + Y^0 | U3, S) - (H(X2 + Y^0) - i2_V3)
              - RHS: 2*H(U1 | U3, S) - H(X1 | U3) - H(X2 | V3)
                     = 2*H(U1 | U3, S) - (H(X1) - d11) - (H(X2) - d22)
                     = 2*H(U1 | U3, S) - 2*h_avg + d11 + d22!
              Now add (h_avg - H(U1 | U3, S)) to BOTH sides to form g_B3!!
              g_B3 <= (H(U1 | U3, S) - h_avg) + d11 + d22 - i1_U3 - i2_V3
                    = (1 - d_U1V1 - I13) + d11 + d22 - i1_U3 - i2_V3!!
              NOW SUBSTITUTE d_U1V1 + I13 = 1 + 0.5*(d11 + d22) - d_X1U3_X2V3!!
                g_B3 <= 0.5*(d11 + d22) + d_X1U3_X2V3 - i1_U3 - i2_V3!!
              **WHOA!! STOP EVERYTHING!! CHECK THAT!!**
              Compare Bound A and Bound B for g_B3:
                Bound A: g_B3 <= a1 + a2 + 0.5*(d11 + d22) - d_X1U3_X2V3
                Bound B: g_B3 <=           0.5*(d11 + d22) + d_X1U3_X2V3 - i1_U3 - i2_V3!!
              Notice the -d_X1U3_X2V3 and +d_X1U3_X2V3 CANCEL AGAIN when averaged!!

         6. **NOW CHECK (W1, W2) = (U1|(U2, S), U3|(U2, S)) [FROM BSG-2!!] AND (U2|(U1, S), V3|(U1, S))!!**
            Check BOTH pairs:
            - Pair (U1|(U2, S), U3|(U2, S)) vs (X^0, Y^0)? Wait: U3 = X1 + X1' is built from X1, while V3 = X2 + X2' is built from X2!!
              SO PAIR **(U3|(U2, S), U1|(U2, S))** with (X^0, Y^0), AND **(U1|(U2, S), V3|(U2, S))** with (X^0, Y^0)!!
              WAIT A SECOND!! CHECK THAT!!
              Since U3 + V3 = S, conditioned on (U2, S), V3 is a deterministic translate of U3!
              So:
                d[U1|(U2,S); V3|(U2,S)] = d[U1|(U2,S); U3|(U2,S)] = dB2 <= 3*I13 + (2 - d11 - d22)!!
              AND ALSO:
                d[U3|(U2,S); U1|(U2,S)] = dB2 <= 3*I13 + (2 - d11 - d22)!!
              NOW COMPUTE g_B2a for (W1, W2) = (U1|(U2,S), V3|(U2,S)) AND g_B2b for (W1, W2) = (U3|(U2,S), U1|(U2,S))!!
              First, the conditional entropies:
                H(U1 | U2, S) = H(U1 | S) - I12 = h_avg + 1 - d_U1V1 - I12!
                H(U3 | U2, S) = H(V3 | U2, S) = H(U3 | S) - I13 = h_avg + d11 + d22 - 1 - d_U1V1 - I13!
              Compute the entropy shift term for (U1|(U2,S), V3|(U2,S)):
                h_avg - 0.5*H(U1|U2,S) - 0.5*H(V3|U2,S)
                = d_U1V1 + 0.5*(I12 + I13) - 0.5*(d11 + d22)!!
              Now bound H(U1 + X^0 | U2, S) - H(X1 + X^0) AND H(V3 + Y^0 | U2, S) - H(X2 + Y^0):
              - **Bound A (drop conditioning on (U2, S)):**
                H(U1 + X^0 | U2, S) - H(X1 + X^0) <= a1
                H(V3 + Y^0 | U2, S) - H(X2 + Y^0) <= b2
                So:
                g_B2a <= a1 + b2 + d_U1V1 + 0.5*(I12 + I13) - 0.5*(d11 + d22)!
                And similarly for (U3|(U2,S), U1|(U2,S)):
                g_B2b <= b1 + a2 + d_U1V1 + 0.5*(I12 + I13) - 0.5*(d11 + d22)!
              - **Bound B (using (U2, S) <-> (U2, V2) = (X1+X2', X2+X1')!!):**
                OH!! MY!! GOD!! STOP EVERYTHING!!
                CHECK (U2, V2) = (X1 + X2', X2 + X1')!!
                (X1, X2') AND (X2, X1') ARE **INDEPENDENT**!!
                SO CONDITIONED ON (U2, V2):
                - U1 = X1 + X2 is the sum of INDEPENDENT (X1 | U2) and (X2 | V2)!!
                - U3 = X1 + X1' is the sum of INDEPENDENT (X1 | U2) and (X1' | V2)!!
                - V3 = X2 + X2' is the sum of INDEPENDENT (X2 | V2) and (X2' | U2)!!
                THEREFORE, BY THE EXACT SAME 3-LINE SUBMODULARITY:
                1. H(U1 + X^0 | U2, V2) - H(X1 + X^0 | U2) <= H(U1 | U2, V2) - H(X1 | U2)
                   Notice H(X1 + X^0 | U2) = H(X1 + X^0) - i1_U1 (since law(X1, U2) = law(X1, U1)!!),
                   and H(X1 | U2) = h_avg - 1!
                   So: H(U1 + X^0 | U2, S) - H(X1 + X^0) <= H(U1 | U2, S) - h_avg + 1 - i1_U1
                                                          = 2 - d_U1V1 - I12 - i1_U1!!
                2. H(V3 + Y^0 | U2, V2) - H(X2 + Y^0 | V2) <= H(V3 | U2, V2) - H(X2 | V2)
                   Notice H(X2 + Y^0 | V2) = H(X2 + Y^0) - i2_U1 (law(X2, V2) = law(X2, U1)!!),
                   and H(X2 | V2) = h_avg - 1!
                   So: H(V3 + Y^0 | U2, S) - H(X2 + Y^0) <= H(V3 | U2, S) - h_avg + 1 - i2_U1
                                                          = d11 + d22 - d_U1V1 - I13 - i2_U1!!
                3. Similarly:
                   H(U3 + X^0 | U2, S) - H(X1 + X^0) <= d11 + d22 - d_U1V1 - I13 - i1_U1!!
                   H(U1 + Y^0 | U2, S) - H(X2 + Y^0) <= 2 - d_U1V1 - I12 - i2_U1!!
                WAIT A SECOND!! ADD (1) + (2) + ENTROPY SHIFT FOR g_B2a!!
                  g_B2a <= (2 - d_U1V1 - I12 - i1_U1) + (d11 + d22 - d_U1V1 - I13 - i2_U1)
                           + d_U1V1 + 0.5*(I12 + I13) - 0.5*(d11 + d22)
                         = 2 + 0.5*(d11 + d22) - d_U1V1 - 0.5*(I12 + I13) - i1_U1 - i2_U1!!
                AND WE CAN MIX-AND-MATCH BOUND A FOR ONE COMPONENT AND BOUND B FOR THE OTHER!!
                (i.e. keep individual terms hU1X_U2S, hV3Y_U2S, hU3X_U2S, hU1Y_U2S as separate variables,
                 each bounded by min(Bound A, Bound B)!!)

         7. **DON'T FORGET:** ALSO check minimality at (W1, W2) = (U1|S, V1|S) and (U3|S, V3|S) and (X1|U1, X1'|V1) (when X^0 = Y^0)!
            Wait: for (U1|S, V1|S), since U1+V1 = S is deterministic, d[U1|S; V1|S] = d[U1|S; U1|S] (no direct upper bound unless via BSG, skip unless helpful).
            What about (W1, W2) = (X1|U1, X1'|V1) when X^0 = Y^0? Wait: we only know d_X1U1_X1V1 = d11 + d22 - d_U1V1 - I13!
            Wait: EVEN FOR GENERAL (X^0, Y^0), we can test (X1|U1, X2'|V1) (already in #2)!
            AND when X^0 = Y^0 = X, we can ALSO test (X1|U1, X1'|V1) AND (X2|U1, X2'|V1)!!
            Check the sum of their two minimality inequalities when X^0 = Y^0 = X:
              d[X1|U1; X1'|V1] + eta * (2 * d[X1|U1; X]) >= 1 + eta * (d[X1; X] + d[X2; X])
              d[X2|U1; X2'|V1] + eta * (2 * d[X2|U1; X]) >= 1 + eta * (d[X1; X] + d[X2; X])
            Since X1|U1 and X2|U1 are deterministic translates of each other given U1:
              d[X1|U1; X1'|V1] = d[X2|U1; X2'|V1] = d_X1U1_X1V1!!
            Average those two inequalities:
              d_X1U1_X1V1 + eta * ( (d[X1|U1; X] - d[X1; X]) + (d[X2|U1; X] - d[X2; X]) ) >= 1!!
            OH!! MY!! GOD!! LOOK AT THAT:
              FOR X^0 = Y^0 = X, WE GET AN **EXTRA** MINIMALITY INEQUALITY ON `d_X1U1_X1V1`!!
              AND ALSO ON `(X1, X1)` AND `(X2, X2)` AVERAGED:
              0.5*(d11 + d22) >= 1!! (Because tau[X1; X1] + tau[X2; X2] = d11 + d22 + 2*eta*(d[X1;X] + d[X2;X]) >= 2*tau[X1; X2] = 2 + 2*eta*(d[X1;X]+d[X2;X]) => d11 + d22 >= 2!!)
              **WAIT A SECOND!! STOP EVERYTHING!!**
              READ THAT ONE-LINE PROOF AGAIN!!
              WHEN $X^0 = Y^0 = X$:
              $$\tau[X_1; X_1] = d[X_1; X_1] + 2 \eta \, d[X_1; X] \ge \tau[X_1; X_2],$$
              $$\tau[X_2; X_2] = d[X_2; X_2] + 2 \eta \, d[X_2; X] \ge \tau[X_1; X_2]!$$
              ADD THEM!! THE $2 \eta (d[X_1; X] + d[X_2; X])$ TERMS **CANCEL IDENTICALLY**!!
              $$d[X_1; X_1] + d[X_2; X_2] \;\ge\; 2 \, d[X_1; X_2] = 2!!$$
              AND EVEN BETTER: WHAT ABOUT $d[X_1 \mid U_1; X_1' \mid V_1]$?!
              $$d[X_1 \mid U_1; X_1' \mid V_1] + \eta \big((d[X_1 \mid U_1; X] - d[X_1; X]) + (d[X_2 \mid U_1; X] - d[X_2; X])\big) \ge 1!!$$
    """
    # Variables (21 variables):
    #  0: delta_H      (free, in [-2, 2])
    #  1: d11          (>= 0, <= 2)
    #  2: d22          (>= 0, <= 2)
    #  3: d_U1V1       (>= 0)
    #  4: d_U3V3       (>= 0)
    #  5: d_X1U1_X2V1  (>= 0)
    #  6: d_X1U3_X2V3  (>= 0)
    #  7: d_X1U1_X1V1  (>= 0)
    #  8: I12          (>= 0)
    #  9: I13          (>= 0)
    # 10: dB3          (>= 0)
    # 11: dB2          (>= 0)
    # 12: a1           (>= 0, <= 1 - 0.5*delta_H)
    # 13: a2           (>= 0, <= 1 + 0.5*delta_H)
    # 14: b1           (>= 0, <= d11)
    # 15: b2           (>= 0, <= d22)
    # 16: i1_U1        (>= 0)
    # 17: i2_U1        (>= 0)
    # 18: i1_U3        (>= 0)
    # 19: i2_V3        (>= 0)
    # -- Free variables for conditional X^0/Y^0 entropy differences:
    # 20: hU1X_U3S     = H(U1 + X^0 | U3, S) - H(X1 + X^0)   (free)
    # 21: hU2Y_U3S     = H(U2 + Y^0 | U3, S) - H(X2 + Y^0)   (free)
    # 22: hU1X_U2S     = H(U1 + X^0 | U2, S) - H(X1 + X^0)   (free)
    # 23: hV3Y_U2S     = H(V3 + Y^0 | U2, S) - H(X2 + Y^0)   (free)
    # 24: hU3X_U2S     = H(U3 + X^0 | U2, S) - H(X1 + X^0)   (free)
    # 25: hU1Y_U2S     = H(U1 + Y^0 | U2, S) - H(X2 + Y^0)   (free)

    NV = 26
    eq_rows = []
    eq_rhs = []
    ub_rows = []
    ub_rhs = []

    def add_eq(d, rhs):
        r = np.zeros(NV)
        for k, v in d.items(): r[k] = v
        eq_rows.append(r); eq_rhs.append(rhs)

    def add_ub(d, rhs):
        r = np.zeros(NV)
        for k, v in d.items(): r[k] = v
        ub_rows.append(r); ub_rhs.append(rhs)

    # Exact identities:
    # d_U3V3 - d_U1V1 + 0.5*d11 + 0.5*d22 = 1
    add_eq({4: 1, 3: -1, 1: 0.5, 2: 0.5}, 1.0)
    # Fibring 1: d_U1V1 + d_X1U1_X2V1 + I12 = 2
    add_eq({3: 1, 5: 1, 8: 1}, 2.0)
    # Fibring 2: d_U3V3 + d_X1U3_X2V3 + I13 = 2
    add_eq({4: 1, 6: 1, 9: 1}, 2.0)
    # Fibring 3: d_U1V1 + d_X1U1_X1V1 + I13 - d11 - d22 = 0
    add_eq({3: 1, 7: 1, 9: 1, 1: -1, 2: -1}, 0.0)

    # Submodularity bounds on a1, a2, b1, b2:
    add_ub({12: 1, 0: 0.5}, 1.0)   # a1 <= 1 - 0.5*delta_H
    add_ub({13: 1, 0: -0.5}, 1.0)  # a2 <= 1 + 0.5*delta_H
    add_ub({14: 1, 1: -1}, 0.0)    # b1 <= d11
    add_ub({15: 1, 2: -1}, 0.0)    # b2 <= d22

    # BSG upper bounds:
    # dB3 <= 3*I12 + 2*(d11 + d22 - 2)
    add_ub({10: 1, 8: -3, 1: -2, 2: -2}, -4.0)
    # dB2 <= 3*I13 + (2 - d11 - d22)
    add_ub({11: 1, 9: -3, 1: 1, 2: 1}, 2.0)

    # Bounds A (drop conditioning) on h-terms:
    add_ub({20: 1, 12: -1}, 0.0)  # hU1X_U3S <= a1
    add_ub({21: 1, 13: -1}, 0.0)  # hU2Y_U3S <= a2
    add_ub({22: 1, 12: -1}, 0.0)  # hU1X_U2S <= a1
    add_ub({23: 1, 15: -1}, 0.0)  # hV3Y_U2S <= b2
    add_ub({24: 1, 14: -1}, 0.0)  # hU3X_U2S <= b1
    add_ub({25: 1, 13: -1}, 0.0)  # hU1Y_U2S <= a2

    if include_bound_B:
        # Bound B on hU1X_U3S:
        # H(U1+X^0 | U3,V3) - H(X1+X^0) <= H(U1|U3,S) - H(X1|U3) - i1_U3
        # = (h_avg + 1 - d_U1V1 - I13) - (h_avg + 0.5*delta_H - d11) - i1_U3
        # = 1 - d_U1V1 - I13 - 0.5*delta_H + d11 - i1_U3
        add_ub({20: 1, 3: 1, 9: 1, 0: 0.5, 1: -1, 18: 1}, 1.0)
        # Bound B on hU2Y_U3S:
        # = 1 - d_U1V1 - I13 + 0.5*delta_H + d22 - i2_V3
        add_ub({21: 1, 3: 1, 9: 1, 0: -0.5, 2: -1, 19: 1}, 1.0)

        # Bound B on hU1X_U2S:
        # H(U1+X^0 | U2,V2) - H(X1+X^0) <= H(U1|U2,S) - H(X1|U2) - i1_U1
        # = (h_avg + 1 - d_U1V1 - I12) - (h_avg - 1) - i1_U1 = 2 - d_U1V1 - I12 - i1_U1
        add_ub({22: 1, 3: 1, 8: 1, 16: 1}, 2.0)
        # Bound B on hV3Y_U2S:
        # H(V3+Y^0 | U2,V2) - H(X2+Y^0) <= H(V3|U2,S) - H(X2|V2) - i2_U1
        # = (h_avg + d11 + d22 - 1 - d_U1V1 - I13) - (h_avg - 1) - i2_U1
        # = d11 + d22 - d_U1V1 - I13 - i2_U1
        add_ub({23: 1, 3: 1, 9: 1, 1: -1, 2: -1, 17: 1}, 0.0)
        # Bound B on hU3X_U2S:
        # = d11 + d22 - d_U1V1 - I13 - i1_U1
        add_ub({24: 1, 3: 1, 9: 1, 1: -1, 2: -1, 16: 1}, 0.0)
        # Bound B on hU1Y_U2S:
        # = 2 - d_U1V1 - I12 - i2_U1
        add_ub({25: 1, 3: 1, 8: 1, 17: 1}, 2.0)

    # Minimality constraints: -(d[W1;W2] + eta*g) <= -1
    # 1. (U1, V1): d_U1V1 + eta*(a1 + a2 - 1) >= 1
    add_ub({3: -1, 12: -eta, 13: -eta}, -1.0 - eta)
    # 2. (X1|U1, X2'|V1): d_X1U1_X2V1 + eta*(1 - i1_U1 - i2_U1) >= 1
    add_ub({5: -1, 16: eta, 17: eta}, -1.0 + eta)
    # 3. (U3, V3): d_U3V3 + eta*(b1 + b2 - 0.5*d11 - 0.5*d22) >= 1
    add_ub({4: -1, 14: -eta, 15: -eta, 1: 0.5*eta, 2: 0.5*eta}, -1.0)
    # 4. (X1|U3, X2|V3): d_X1U3_X2V3 + eta*(0.5*d11 + 0.5*d22 - i1_U3 - i2_V3) >= 1
    add_ub({6: -1, 1: -0.5*eta, 2: -0.5*eta, 18: eta, 19: eta}, -1.0)
    # 5. (U1|(U3,S), U2|(U3,S)):
    #    g_B3 = hU1X_U3S + hU2Y_U3S + d_U1V1 + I13 - 1
    add_ub({10: -1, 20: -eta, 21: -eta, 3: -eta, 9: -eta}, -1.0 - eta)
    # 6. (U1|(U2,S), V3|(U2,S)):
    #    g_B2a = hU1X_U2S + hV3Y_U2S + d_U1V1 + 0.5*I12 + 0.5*I13 - 0.5*d11 - 0.5*d22
    add_ub({11: -1, 22: -eta, 23: -eta, 3: -eta, 8: -0.5*eta, 9: -0.5*eta, 1: 0.5*eta, 2: 0.5*eta}, -1.0)
    # 7. (U3|(U2,S), U1|(U2,S)):
    #    g_B2b = hU3X_U2S + hU1Y_U2S + d_U1V1 + 0.5*I12 + 0.5*I13 - 0.5*d11 - 0.5*d22
    add_ub({11: -1, 24: -eta, 25: -eta, 3: -eta, 8: -0.5*eta, 9: -0.5*eta, 1: 0.5*eta, 2: 0.5*eta}, -1.0)

    if include_sym_swap:
        # Extra constraints valid specifically when X^0 = Y^0 = X!
        # (a) d11 + d22 >= 2  (from tau[X1;X1] + tau[X2;X2] >= 2*tau[X1;X2])
        add_ub({1: -1, 2: -1}, -2.0)
        # (b) d_X1U1_X1V1 + eta*(1 - i1_U1 - i2_U1) >= 1  (from averaging tau[X1|U1; X1'|V1] and tau[X2|U1; X2'|V1])
        add_ub({7: -1, 16: eta, 17: eta}, -1.0 + eta)

    bounds = [(-2, 2), (0, 2), (0, 2)] + [(0, None)] * 17 + [(None, None)] * 6
    res = linprog(np.zeros(NV), A_ub=np.array(ub_rows), b_ub=np.array(ub_rhs),
                  A_eq=np.array(eq_rows), b_eq=np.array(eq_rhs), bounds=bounds, method="highs")
    return not res.success, res

print("=== EXACT TWO-VARIABLE ENTROPIC DESCENT LP ===")
for sym in [False, True]:
    for use_b in [False, True]:
        lo, hi = 0.0, 0.5
        for _ in range(55):
            mid = 0.5 * (lo + hi)
            inf, _ = build_and_solve_two_var_lp(mid, include_bound_B=use_b, include_sym_swap=sym)
            if inf:
                lo = mid
            else:
                hi = mid
        C_two = 2.0 + 1.0 / lo
        C_sym = 1.0 + 1.0 / (2.0 * lo)
        label = "SYMMETRIC (X0=Y0)" if sym else "GENERAL (X0, Y0) "
        print(f"  {label} | BoundB={str(use_b):5s} | eta* = {lo:.10f} | C'(two-var) <= {C_two:.8f} | C_*(sym) <= {C_sym:.8f}")
