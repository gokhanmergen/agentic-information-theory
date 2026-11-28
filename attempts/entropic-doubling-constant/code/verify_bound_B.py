"""
1. Empirically verify EVERY SINGLE identity and inequality used in our
   C' <= 6 + sqrt(15) (~9.873) / C_* <= 3 + sqrt(15)/2 (~4.9365) proof
   on 500 random tuples (X1, X2, X^0, Y^0) on F_2^2 and F_2^3!
2. Also check the exact symbolic dual proof of C' <= 6 + sqrt(15).
3. Also check if T_1 + T_2 + T_3 = 0 allows a tighter endgame bound!
"""
import numpy as np

def H(p):
    p = np.asarray(p, dtype=np.float64).ravel()
    p = p[p > 1e-300]
    return float(-np.sum(p * np.log2(p)))

def conv(p, q):
    n = len(p)
    idx = np.arange(n)
    return (p[:, None] * q[idx[:, None] ^ idx[None, :]]).sum(axis=0)

def ruzsa_d(p, q):
    return H(conv(p, q)) - 0.5 * H(p) - 0.5 * H(q)

def verify_all_lp_constraints(n=2, n_trials=200, seed=42):
    N = 1 << n
    rng = np.random.default_rng(seed)
    idx = np.arange(N)
    xor = idx[:, None] ^ idx[None, :]

    max_eq_err = 0.0
    max_ub_viol = -1e9
    viol_names = {}

    def check_eq(name, val):
        nonlocal max_eq_err
        err = abs(val)
        if err > max_eq_err:
            max_eq_err = err
        if err > 1e-9:
            print(f"  [EQ FAIL] {name}: err = {err}")

    def check_ub(name, lhs_minus_rhs):
        nonlocal max_ub_viol
        if lhs_minus_rhs > max_ub_viol:
            max_ub_viol = lhs_minus_rhs
        if name not in viol_names or lhs_minus_rhs > viol_names[name]:
            viol_names[name] = lhs_minus_rhs
        if lhs_minus_rhs > 1e-9:
            print(f"  [UB FAIL] {name}: violation = {lhs_minus_rhs}")

    for trial in range(n_trials):
        alpha = rng.choice([0.2, 0.5, 1.0, 2.0])
        p1 = rng.dirichlet(np.full(N, alpha))
        p2 = rng.dirichlet(np.full(N, alpha))
        pX = rng.dirichlet(np.full(N, alpha))
        pY = rng.dirichlet(np.full(N, alpha))

        h1, h2, hX, hY = H(p1), H(p2), H(pX), H(pY)
        h_avg = 0.5 * (h1 + h2)
        delta_H = h1 - h2

        pU1 = conv(p1, p2)
        pU3 = conv(p1, p1)
        pV3 = conv(p2, p2)
        pS  = conv(pU1, pU1)  # = conv(pU3, pV3)

        k = H(pU1) - h_avg
        if k < 1e-6:
            continue
        d11 = H(pU3) - h1
        d22 = H(pV3) - h2
        d_U1V1 = H(pS) - H(pU1)
        d_U3V3 = H(pS) - 0.5 * H(pU3) - 0.5 * H(pV3)

        # Conditional distributions:
        # P(X1 = x | U1 = u) = p1[x] * p2[x ^ u] / pU1[u]
        # Compute d[X1 | U1; X2' | V1] and d[X1 | U1; X1' | V1]
        d_X1U1_X2V1 = 0.0
        d_X1U1_X1V1 = 0.0
        for u in range(N):
            if pU1[u] < 1e-15: continue
            w1_u = p1 * p2[idx ^ u] / pU1[u]  # law(X1 | U1 = u)
            for v in range(N):
                if pU1[v] < 1e-15: continue
                w2_v = p2 * p1[idx ^ v] / pU1[v]  # law(X2' | V1 = v)
                w1_v = p1 * p2[idx ^ v] / pU1[v]  # law(X1' | V1 = v)
                d_X1U1_X2V1 += pU1[u] * pU1[v] * ruzsa_d(w1_u, w2_v)
                d_X1U1_X1V1 += pU1[u] * pU1[v] * ruzsa_d(w1_u, w1_v)

        # Compute d[X1 | U3; X2 | V3]
        d_X1U3_X2V3 = 0.0
        for u3 in range(N):
            if pU3[u3] < 1e-15: continue
            w1_u3 = p1 * p1[idx ^ u3] / pU3[u3]
            for v3 in range(N):
                if pV3[v3] < 1e-15: continue
                w2_v3 = p2 * p2[idx ^ v3] / pV3[v3]
                d_X1U3_X2V3 += pU3[u3] * pV3[v3] * ruzsa_d(w1_u3, w2_v3)

        # Joint distribution of (U1, U2, U3, S) where U1+U2+U3 = S:
        # Index by (u1, u2, s): u3 = u1 ^ u2 ^ s
        # P(U1=u1, U2=u2, S=s) = sum_{x1} p1[x1] * p2[x1^u1] * p2[x1^u2] * p1[x1^u1^u2^s]
        P_u1_u2_s = np.zeros((N, N, N))
        for x1 in range(N):
            if p1[x1] < 1e-15: continue
            a = p2[x1 ^ idx]  # u1
            b = p2[x1 ^ idx]  # u2
            u12 = xor  # u1 ^ u2
            x1p = (x1 ^ u12)[:, :, None] ^ idx[None, None, :]  # (u1, u2, s)
            P_u1_u2_s += p1[x1] * a[:, None, None] * b[None, :, None] * p1[x1p]

        I12 = 0.0
        I13 = 0.0
        dB3 = 0.0
        dB2 = 0.0
        # Also compute H(U1 + X^0 | U3, S), H(U2 + Y^0 | U3, S),
        # H(U1 + X^0 | U2, S), H(V3 + Y^0 | U2, S), H(U3 + X^0 | U2, S), H(U1 + Y^0 | U2, S)!
        H_U1X_U3S = 0.0
        H_U2Y_U3S = 0.0
        H_U1X_U2S = 0.0
        H_V3Y_U2S = 0.0
        H_U3X_U2S = 0.0
        H_U1Y_U2S = 0.0

        for s in range(N):
            ps = pS[s]
            if ps < 1e-14: continue
            Q = P_u1_u2_s[:, :, s] / ps  # joint of (U1, U2) | S=s
            qU1 = Q.sum(axis=1)
            qU2 = Q.sum(axis=0)
            # qU3[u3] = sum_{u1} Q[u1, u1 ^ u3 ^ s]
            qU3 = np.array([sum(Q[u1, u1 ^ u3 ^ s] for u1 in range(N)) for u3 in range(N)])
            H_Q = H(Q)
            I12 += ps * (H(qU1) + H(qU2) - H_Q)
            I13 += ps * (H(qU1) + H(qU3) - H_Q)

            # Condition on (U3 = u3, S = s): U2 = U1 ^ u3 ^ s
            for u3 in range(N):
                pu3 = qU3[u3]
                if pu3 < 1e-14: continue
                wU1 = np.array([Q[u1, u1 ^ u3 ^ s] for u1 in range(N)]) / pu3
                wU2 = np.array([Q[u2 ^ u3 ^ s, u2] for u2 in range(N)]) / pu3
                dB3 += ps * pu3 * ruzsa_d(wU1, wU2)
                H_U1X_U3S += ps * pu3 * H(conv(wU1, pX))
                H_U2Y_U3S += ps * pu3 * H(conv(wU2, pY))

            # Condition on (U2 = u2, S = s): U3 = U1 ^ u2 ^ s, V3 = U3 ^ s = U1 ^ u2
            for u2 in range(N):
                pu2 = qU2[u2]
                if pu2 < 1e-14: continue
                wU1 = Q[:, u2] / pu2
                wU3 = np.array([Q[u3 ^ u2 ^ s, u2] for u3 in range(N)]) / pu2
                wV3 = np.array([Q[v3 ^ u2, u2] for v3 in range(N)]) / pu2
                dB2 += ps * pu2 * ruzsa_d(wU1, wU3)
                H_U1X_U2S += ps * pu2 * H(conv(wU1, pX))
                H_V3Y_U2S += ps * pu2 * H(conv(wV3, pY))
                H_U3X_U2S += ps * pu2 * H(conv(wU3, pX))
                H_U1Y_U2S += ps * pu2 * H(conv(wU1, pY))

        # X^0, Y^0 quantities:
        h1X = H(conv(p1, pX))
        h2Y = H(conv(p2, pY))
        a1 = H(conv(pU1, pX)) - h1X
        a2 = H(conv(pU1, pY)) - h2Y
        b1 = H(conv(pU3, pX)) - h1X
        b2 = H(conv(pV3, pY)) - h2Y

        # Mutual informations i1_U1 = I(X1+X^0 : U1), i2_U1 = I(X2+Y^0 : U1),
        # i1_U3 = I(X1+X^0 : U3), i2_V3 = I(X2+Y^0 : V3)
        H_X1X_given_U1 = sum(pU1[u] * H(conv(p1 * p2[idx ^ u] / pU1[u], pX)) for u in range(N) if pU1[u] > 1e-15)
        H_X2Y_given_U1 = sum(pU1[u] * H(conv(p2 * p1[idx ^ u] / pU1[u], pY)) for u in range(N) if pU1[u] > 1e-15)
        H_X1X_given_U3 = sum(pU3[u] * H(conv(p1 * p1[idx ^ u] / pU3[u], pX)) for u in range(N) if pU3[u] > 1e-15)
        H_X2Y_given_V3 = sum(pV3[v] * H(conv(p2 * p2[idx ^ v] / pV3[v], pY)) for v in range(N) if pV3[v] > 1e-15)

        i1_U1 = h1X - H_X1X_given_U1
        i2_U1 = h2Y - H_X2Y_given_U1
        i1_U3 = h1X - H_X1X_given_U3
        i2_V3 = h2Y - H_X2Y_given_V3

        # Check ALL 5 equalities (unnormalized, i.e., with k instead of 1):
        check_eq("d_U3V3 - d_U1V1 + 0.5(d11+d22) = k", d_U3V3 - d_U1V1 + 0.5 * (d11 + d22) - k)
        check_eq("Fibring 1", d_U1V1 + d_X1U1_X2V1 + I12 - 2 * k)
        check_eq("Fibring 2", d_U3V3 + d_X1U3_X2V3 + I13 - 2 * k)
        check_eq("Fibring 3", d_U1V1 + d_X1U1_X1V1 + I13 - d11 - d22)
        check_eq("d_X1U1_X1V1 = d_X1U1_X2V1", d_X1U1_X1V1 - d_X1U1_X2V1)

        # Check ALL 6 Bound B inequalities!!
        hU1X_U3S = H_U1X_U3S - h1X
        hU2Y_U3S = H_U2Y_U3S - h2Y
        hU1X_U2S = H_U1X_U2S - h1X
        hV3Y_U2S = H_V3Y_U2S - h2Y
        hU3X_U2S = H_U3X_U2S - h1X
        hU1Y_U2S = H_U1Y_U2S - h2Y

        check_ub("BoundB hU1X_U3S", hU1X_U3S - (k - d_U1V1 - I13 - 0.5 * delta_H + d11 - i1_U3))
        check_ub("BoundB hU2Y_U3S", hU2Y_U3S - (k - d_U1V1 - I13 + 0.5 * delta_H + d22 - i2_V3))
        check_ub("BoundB hU1X_U2S", hU1X_U2S - (2 * k - d_U1V1 - I12 - i1_U1))
        check_ub("BoundB hV3Y_U2S", hV3Y_U2S - (d11 + d22 - d_U1V1 - I13 - i2_U1))
        check_ub("BoundB hU3X_U2S", hU3X_U2S - (d11 + d22 - d_U1V1 - I13 - i1_U1))
        check_ub("BoundB hU1Y_U2S", hU1Y_U2S - (2 * k - d_U1V1 - I12 - i2_U1))

        # Check BSG3 and BSG2
        check_ub("BSG3", dB3 - (3 * I12 + 2 * (d11 + d22 - 2 * k)))
        check_ub("BSG2", dB2 - (3 * I13 + (2 * k - d11 - d22)))

        # Check exact g_B3 and g_B2a and g_B2b formulas against direct definition!
        # Direct d[U1|(U3,S); X^0] - d[X1; X^0] + d[U2|(U3,S); Y^0] - d[X2; Y^0]
        # = H_U1X_U3S - h1X + H_U2Y_U3S - h2Y + h_avg - H(U1|U3,S)
        # where H(U1|U3,S) = h_avg + k - d_U1V1 - I13 -> shift is d_U1V1 + I13 - k!
        H_U1_given_U3S = sum(pS[s] * sum((sum(P_u1_u2_s[u1, u1^u3^s, s] for u1 in range(N))/pS[s]) *
                         H(np.array([P_u1_u2_s[u1, u1^u3^s, s] for u1 in range(N)]) / sum(P_u1_u2_s[u1, u1^u3^s, s] for u1 in range(N)))
                         for u3 in range(N) if sum(P_u1_u2_s[u1, u1^u3^s, s] for u1 in range(N)) > 1e-14)
                         for s in range(N) if pS[s] > 1e-14)
        check_eq("H(U1|U3,S) formula", H_U1_given_U3S - (h_avg + k - d_U1V1 - I13))

    print(f"n={n} ({n_trials} random tuples): max_eq_err = {max_eq_err:.3e}, max_ub_viol = {max_ub_viol:+.3e}")
    for nm, v in viol_names.items():
        print(f"  {nm:20s}: max(lhs - rhs) = {v:+.6e}")

if __name__ == "__main__":
    verify_all_lp_constraints(n=2, n_trials=200, seed=1)
    verify_all_lp_constraints(n=3, n_trials=60, seed=2)
