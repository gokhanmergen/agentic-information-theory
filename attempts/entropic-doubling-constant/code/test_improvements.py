"""
Test 3 potential ways to push the entropic PFR upper bound EVEN LOWER than
C' = 6 + sqrt(15) (~9.8730) / C_* = 3 + sqrt(15)/2 (~4.9365):

1. Modified symmetric functional:
   tau_lam[X1; X2] = d[X1; X2] + lam * (d[X1; X1] + d[X2; X2]) + eta * (d[X1; X] + d[X2; X])
   for lam in (-0.25, 0.5) (Wait: for general X^0, Y^0, at (Y^0, X^0) we'd pay lam*(d[X^0;X^0]+d[Y^0;Y^0]) <= 4*lam*d[X^0;Y^0] if lam>0,
   and for symmetric X^0 = Y^0 = X, at (X, X) we pay (1 + 2*lam + 2*eta)*d[X; X]!).
2. Exact Shannon LP for Entropic BSG when A + B = C and H(A) = H(B) = H(C):
   can we beat d[A|C; B|C] <= 3 * I(A : B)?
3. Exact check of whether adding Ruzsa triangle inequalities, or swapping X1 <-> X2 in Bound B,
   or conditioning on U1/U2/U3/S in other ways improves eta*!
"""
import numpy as np
from scipy.optimize import linprog

# ==============================================================================
# TEST 1: Exact Shannon LP for Entropic BSG when A + B = C and H(A) = H(B) = H(C)!
# Variables: (A1, B1, A2, B2, C) where:
#   A1 + B1 = C, A2 + B2 = C
#   (A1, B1) perp (A2, B2) | C  (so H(A1,B1,A2,B2) = 2*H(A1,B1) - H(C))
#   Also A1 + B2 = A2 + B1 =: D (so D is determined by (A1,B2) and by (A2,B1)!)
#   Atomic linear subspace basis over F_2^3: (A1, A2, C)!
#   Wait: B1 = A1 + C, B2 = A2 + C, D = A1 + B2 = A1 + A2 + C!
#   Notice ALL 6 variables {A1, B1, A2, B2, C, D} are linear combinations of (A1, A2, C) in F_2^3!!
#   Specifically:
#     A1 = 001, A2 = 010, C = 100
#     B1 = 101, B2 = 110, D = 111
#     And A1 + A2 = B1 + B2 = 011!
# ==============================================================================
def test_bsg_shannon_lp():
    print("=== TEST 1: EXACT SHANNON LP FOR ENTROPIC BSG (A+B=C, H(A)=H(B)=H(C)) ===")
    vecs = [0b001, 0b010, 0b100, 0b101, 0b110, 0b111, 0b011]
    # 0:A1, 1:A2, 2:C, 3:B1, 4:B2, 5:D=A1+B2, 6:E=A1+A2
    m = len(vecs)
    N = 1 << m
    def span_of(mask):
        sp = {0}
        for i in range(m):
            if (mask >> i) & 1:
                v = vecs[i]
                sp = sp | {u ^ v for u in sp}
        return frozenset(sp)

    spans = {}
    m2v = {}
    v2sp = []
    for mask in range(N):
        sp = span_of(mask)
        if sp not in spans:
            spans[sp] = len(v2sp)
            v2sp.append(sp)
        m2v[mask] = spans[sp]
    nv = len(v2sp)

    def vof(*idxs):
        mask = 0
        for i in idxs: mask |= (1 << i)
        return m2v[mask]

    ineqs = set()
    for mask in range(N):
        v1 = m2v[mask]
        for i in range(m):
            v2 = m2v[mask | (1 << i)]
            if v1 != v2:
                r = [0.0] * nv; r[v1] += 1; r[v2] -= 1
                ineqs.add(tuple(r))
    for mask in range(N):
        v0 = m2v[mask]
        for i in range(m):
            if (mask >> i) & 1: continue
            for j in range(i + 1, m):
                if (mask >> j) & 1: continue
                vi, vj, vij = m2v[mask|(1<<i)], m2v[mask|(1<<j)], m2v[mask|(1<<i)|(1<<j)]
                r = [0.0]*nv; r[v0]+=1; r[vij]+=1; r[vi]-=1; r[vj]-=1
                if any(abs(x) > 0 for x in r):
                    ineqs.add(tuple(r))

    A_ub = np.array(list(ineqs))
    b_ub = np.zeros(len(ineqs))

    eqs = []
    def add_eq(d, rhs):
        r = np.zeros(nv)
        for k, v in d.items(): r[k] = v
        eqs.append((r, rhs))

    add_eq({vof(): 1}, 0.0)
    # Identical laws: (A1, B1, C) ~ (A2, B2, C)
    add_eq({vof(0): 1, vof(1): -1}, 0.0)          # H(A1) = H(A2)
    add_eq({vof(3): 1, vof(4): -1}, 0.0)          # H(B1) = H(B2)
    add_eq({vof(0, 2): 1, vof(1, 2): -1}, 0.0)    # H(A1, C) = H(A2, C)
    # Symmetry (A1, B2) ~ (A2, B1):
    add_eq({vof(0, 4): 1, vof(1, 3): -1}, 0.0)
    # Conditional independence: (A1, B1) perp (A2, B2) | C => H(A1, A2, C) = 2*H(A1, C) - H(C)
    add_eq({vof(0, 1, 2): 1, vof(0, 2): -2, vof(2): 1}, 0.0)
    # Symmetric marginals: H(A1) = H(B1) = H(C)
    add_eq({vof(0): 1, vof(3): -1}, 0.0)
    add_eq({vof(0): 1, vof(2): -1}, 0.0)
    # Normalize I(A1 : B1) = H(A1) + H(B1) - H(A1, C) = 1
    add_eq({vof(0): 1, vof(3): 1, vof(0, 2): -1}, 1.0)

    A_eq = np.array([e[0] for e in eqs])
    b_eq = np.array([e[1] for e in eqs])

    # Maximize d[A|C; B|C] = H(D | C) - H(A1 | C) = (H(D, C) - H(C)) - (H(A1, C) - H(C)) = H(D, C) - H(A1, C)
    c = np.zeros(nv)
    c[vof(5, 2)] = -1.0
    c[vof(0, 2)] = 1.0
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    print(f"  Max d[A|C; B|C] / I(A:B) in Shannon LP = {-res.fun:.10f} (classic BSG is 3.0)")
    # Also check with extra symmetry: A1, B1, C completely symmetric (law(A1,B1,C) invariant under S_3)?
    # Notice above we already have H(A1)=H(B1)=H(C) and H(A1,B1)=H(A1,C)=H(B1,C) automatically!
    # What about H(D) = H(E) (since A1+B2 = A1+A2+C)? Not necessarily equal to A1+A2!
    # What if we ALSO maximize H(E | C) - H(A1 | C) (i.e. d[A|C; A|C])?
    c2 = np.zeros(nv)
    c2[vof(6, 2)] = -1.0
    c2[vof(0, 2)] = 1.0
    res2 = linprog(c2, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    print(f"  Max d[A|C; A|C] / I(A:B) in Shannon LP = {-res2.fun:.10f}")
    # Print achieving polymatroid for BSG!
    h = res.x
    print(f"  Polymatroid: H(A)=H(B)=H(C)={h[vof(0)]:.4f}, H(A,C)={h[vof(0,2)]:.4f}, H(D,C)={h[vof(5,2)]:.4f}, H(D)={h[vof(5)]:.4f}, H(A1,B2)={h[vof(0,4)]:.4f}")

# ==============================================================================
# TEST 2: Modified functional for SYMMETRIC PFR (X^0 = Y^0 = X):
#   tau_lam[W1; W2] = d[W1; W2] + lam * (d[W1; W1] + d[W2; W2]) + eta * (d[W1; X] + d[W2; X])
#Wait: for W1, W2 conditional (say W1 = X1|U1, W2 = X2'|V1), does E[d[W1; W1]] appear?
# For (U1, V1): d[U1; U1] = d[V1; V1] = d_U1V1! (EXACT!)
# For (X1|U1, X2'|V1): d[X1|U1; X1|U1] is E_u[d[X1|U1=u; X1|U1=u]], which is <= d[X1|U1; X1'|V1]??
#   Wait: NO! E_u d[W_u; W_u] is NOT necessarily <= E_{u,v} d[W_u; W_v]!
#   By convexity? Wait: d[W_u; W_v] = H(W_u + W_v) - 1/2 H(W_u) - 1/2 H(W_v).
#   Wait: H(W_u + W_u') vs H(W_u + W_v) - NO, by Ruzsa triangle ineq:
#     d[W_u; W_u] <= 2 * d[W_u; W_v]!!
#   YES! For EVERY (u, v), d[W_u; W_u] + d[W_v; W_v] <= 2 * d[W_u; W_v] + 2 * d[W_u; W_v] = 4 * d[W_u; W_v]!
#   Even better: d[W_u; W_u] <= 2 d[W_u; W_v] -> averaging over (u,v) gives:
#     E_u[d[W_u; W_u]] <= 2 * E_{u,v}[d[W_u; W_v]]! (That's loose!)
#   Wait: what if lam < 0?! Then we need a LOWER bound on d[W1; W1] + d[W2; W2] >= 0!
#   When lam < 0 (say lam = -c, c > 0):
#     - At (X, X): tau_lam[X; X] = (1 - 2c + 2*eta) * d[X; X]!
#     - At (U_H, U_H): tau_lam = 2*eta * d[X; U_H]!
#     - SO C_* <= (1 - 2c + 2*eta) / (2*eta) = 1 + (1 - 2c) / (2*eta)!!
#     - WAIT A SECOND!! STOP EVERYTHING!!
#     CHECK THAT WHEN lam = -c < 0!!
#     Is tau_lam[W1; W2] >= 0 ALWAYS?!
#     YES! Since d[W1; W1] <= 2 d[W1; W2] and d[W2; W2] <= 2 d[W1; W2] (Ruzsa triangle inequality!),
#     d[W1; W2] - c*(d[W1; W1] + d[W2; W2]) >= (1 - 4c) * d[W1; W2] >= 0 for ALL c < 1/4!!
#     AND FOR ANY TEST PAIR (W1, W2), minimality says:
#       d[W1; W2] - c*(d[W1; W1] + d[W2; W2]) + eta*(d[W1; X] + d[W2; X])
#         >= k - c*(d11 + d22) + eta*(d[X1; X] + d[X2; X])!!
#     Since -c*(d[W1; W1] + d[W2; W2]) <= 0 (for c > 0), dropping it gives a 100% VALID inequality:
#       d[W1; W2] + eta*(g) >= k - c*(d11 + d22)!!
#     AND for (W1, W2) = (U1, V1), we KNOW d[U1; U1] = d[V1; V1] = d_U1V1, so we KEEP -2c * d_U1V1!!
#       (1 - 2c) * d_U1V1 + eta * g_U1V1 >= k - c*(d11 + d22)!!
#     AND for (W1, W2) = (U1|(U3,S), U2|(U3,S)), since U1|(U3,S) ~ U2|(U3,S), we KNOW d[W1;W1] = d[W2;W2] = dB3!!
#       (1 - 2c) * dB3 + eta * g_B3 >= k - c*(d11 + d22)!!
#     AND for (W1, W2) = (X1, X1) and (X2, X2) averaged:
#       (1 - 2c) * (d11 + d22) >= 2*(k - c*(d11 + d22))  ==>  d11 + d22 >= 2*k (STILL TRUE!)!!
#     WAIT A SECOND!! HOLD EVERYTHING!! TEST c in (0, 0.25) IN THE LP RIGHT NOW!!
# ==============================================================================
def test_negative_lambda_lp():
    print("\n=== TEST 2: NEGATIVE-LAMBDA FUNCTIONAL tau_{-c}[W1;W2] = d[W1;W2] - c*(d[W1;W1]+d[W2;W2]) + eta*(d[W1;X]+d[W2;X]) ===")
    def is_infeasible(eta, c):
        NV = 26
        eq_rows, eq_rhs = [], []
        ub_rows, ub_rhs = [], []
        def add_eq(d, rhs):
            r = np.zeros(NV)
            for k, v in d.items(): r[k] = v
            eq_rows.append(r); eq_rhs.append(rhs)
        def add_ub(d, rhs):
            r = np.zeros(NV)
            for k, v in d.items(): r[k] = v
            ub_rows.append(r); ub_rhs.append(rhs)

        add_eq({4: 1, 3: -1, 1: 0.5, 2: 0.5}, 1.0)
        add_eq({3: 1, 5: 1, 8: 1}, 2.0)
        add_eq({4: 1, 6: 1, 9: 1}, 2.0)
        add_eq({3: 1, 7: 1, 9: 1, 1: -1, 2: -1}, 0.0)
        add_eq({5: 1, 7: -1}, 0.0)

        add_ub({12: 1, 0: 0.5}, 1.0)
        add_ub({13: 1, 0: -0.5}, 1.0)
        add_ub({14: 1, 1: -1}, 0.0)
        add_ub({15: 1, 2: -1}, 0.0)

        add_ub({10: 1, 8: -3, 1: -2, 2: -2}, -4.0)
        add_ub({11: 1, 9: -3, 1: 1, 2: 1}, 2.0)

        add_ub({20: 1, 12: -1}, 0.0)
        add_ub({21: 1, 13: -1}, 0.0)
        add_ub({22: 1, 12: -1}, 0.0)
        add_ub({23: 1, 15: -1}, 0.0)
        add_ub({24: 1, 14: -1}, 0.0)
        add_ub({25: 1, 13: -1}, 0.0)

        # Bound B
        add_ub({20: 1, 3: 1, 9: 1, 0: 0.5, 1: -1, 18: 1}, 1.0)
        add_ub({21: 1, 3: 1, 9: 1, 0: -0.5, 2: -1, 19: 1}, 1.0)
        add_ub({22: 1, 3: 1, 8: 1, 16: 1}, 2.0)
        add_ub({23: 1, 3: 1, 9: 1, 1: -1, 2: -1, 17: 1}, 0.0)
        add_ub({24: 1, 3: 1, 9: 1, 1: -1, 2: -1, 16: 1}, 0.0)
        add_ub({25: 1, 3: 1, 8: 1, 17: 1}, 2.0)

        # Minimality constraints with -c*(d[W1;W1]+d[W2;W2]) >= 1 - c*(d11 + d22):
        # 1. (U1, V1): (1-2c)*d_U1V1 + eta*(a1+a2-1) >= 1 - c*(d11+d22)
        add_ub({3: -(1 - 2*c), 12: -eta, 13: -eta, 1: -c, 2: -c}, -1.0 - eta)
        # 2. (X1|U1, X2'|V1): d_X1U1_X2V1 + eta*(1-i1_U1-i2_U1) >= 1 - c*(d11+d22)
        #    (Wait: dropped -c*(d[X1|U1;X1|U1] + d[X2|V1;X2|V1]) <= 0! Valid since c >= 0!)
        add_ub({5: -1, 16: eta, 17: eta, 1: -c, 2: -c}, -1.0 + eta)
        # 3. (U3, V3): d_U3V3 + eta*(b1+b2-0.5(d11+d22)) >= 1 - c*(d11+d22)
        add_ub({4: -1, 14: -eta, 15: -eta, 1: 0.5*eta - c, 2: 0.5*eta - c}, -1.0)
        # 4. (X1|U3, X2|V3): d_X1U3_X2V3 + eta*(0.5(d11+d22)-i1_U3-i2_V3) >= 1 - c*(d11+d22)
        add_ub({6: -1, 1: -0.5*eta - c, 2: -0.5*eta - c, 18: eta, 19: eta}, -1.0)
        # 5. BSG3: (U1|(U3,S), U2|(U3,S)): U1|(U3,S) ~ U2|(U3,S) so d[W1;W1]=d[W2;W2]=dB3!!
        #    (1-2c)*dB3 + eta*g_B3 >= 1 - c*(d11+d22)
        add_ub({10: -(1 - 2*c), 20: -eta, 21: -eta, 3: -eta, 9: -eta, 1: -c, 2: -c}, -1.0 - eta)
        # 6. BSG2a & BSG2b: dropped -c*(d[W1;W1]+d[W2;W2]) <= 0 (valid for c >= 0)
        add_ub({11: -1, 22: -eta, 23: -eta, 3: -eta, 8: -0.5*eta, 9: -0.5*eta, 1: 0.5*eta - c, 2: 0.5*eta - c}, -1.0)
        add_ub({11: -1, 24: -eta, 25: -eta, 3: -eta, 8: -0.5*eta, 9: -0.5*eta, 1: 0.5*eta - c, 2: 0.5*eta - c}, -1.0)
        # 7. Symmetric (X1, X1) & (X2, X2) averaged: d11 + d22 >= 2!
        add_ub({1: -1, 2: -1}, -2.0)

        bounds = [(-2, 2), (0, 2), (0, 2)] + [(0, None)] * 17 + [(None, None)] * 6
        res = linprog(np.zeros(NV), A_ub=np.array(ub_rows), b_ub=np.array(ub_rhs),
                      A_eq=np.array(eq_rows), b_eq=np.array(eq_rhs), bounds=bounds, method="highs")
        return not res.success

    best_C = 1e9
    best_params = None
    for c in np.linspace(0.0, 0.24, 25):
        lo, hi = 0.0, 0.5
        for _ in range(45):
            mid = 0.5 * (lo + hi)
            if is_infeasible(mid, c):
                lo = mid
            else:
                hi = mid
        if lo > 1e-6:
            C_sym = 1.0 + (1.0 - 2.0 * c) / (2.0 * lo)
            if C_sym < best_C:
                best_C = C_sym
                best_params = (c, lo)
            print(f"  c = {c:.3f}: eta* = {lo:.8f}  =>  C_* <= 1 + (1-2c)/(2*eta*) = {C_sym:.8f}")
    print(f"  >>> Best over c in [0, 0.24]: C_* <= {best_C:.10f} at c={best_params[0]:.4f}, eta*={best_params[1]:.8f}")

if __name__ == "__main__":
    test_bsg_shannon_lp()
    test_negative_lambda_lp()
