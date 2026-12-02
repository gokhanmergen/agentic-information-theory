"""Check Tandon-Ulukus symmetric-rate AND sum-rate dependence balance bounds!
Wait: for ANY auxiliary channel P(z | x1, x2, y), the Tandon-Ulukus outer bound says every
achievable (R1, R2) satisfies, for SOME p(t) p(x1, x2 | t) with I(X1; X2 | T) <= I(X1; X2 | Y, Z, T):
  R1 <= I(X1; Y, Z | X2, T)  =: A1
  R2 <= I(X2; Y, Z | X1, T)  =: A2
  R1 + R2 <= I(X1, X2; Y)    =: B
  R1 + R2 <= I(X1, X2; Y, Z | T) =: C

CRITICAL DISTINCTION:
- For the SYMMETRIC rate (R1 = R2 = R), we maximize:
    min(A1, A2, B/2, C/2)  s.t.  D_bal >= 0 !
  Notice: when Z is asymmetric (like Z = X1), A1 = H(X1 | T) and A2 = I(X2; Y | X1, T).
  For the sum-rate A1 + A2 can be 1 + 0 = 1, whereas for symmetric rate min(A1, A2) <= 0.45330!
- EVEN BETTER: for a SYMMETRIC channel, the capacity region is symmetric in (R1, R2),
  so the MAX SUM-RATE is ALWAYS attained at a symmetric point R1 = R2 = R_sym (by convexity + symmetry)!
  WAIT A SECOND! If (R1, R2) is achievable, then (R2, R1) is achievable, so ((R1+R2)/2, (R1+R2)/2)
  is achievable! Therefore for ANY symmetric MAC,
      max_{C_FB} (R1 + R2) = 2 * max_{(R, R) in C_FB} R  !!
  So ANY outer bound on the symmetric rate R_sym IMMEDIATELY gives an outer bound 2*R_sym on the
  ENTIRE sum-capacity of a symmetric MAC!!
"""
import numpy as np
from scipy.optimize import linprog
from explore_db import H, make_simplex_grid, build_W_kramer, build_W_q, build_V_from_aux


def eval_quantities_split(P_grid, W, V):
    M = P_grid.shape[0]
    p2 = P_grid.reshape(M, 2, 2)
    px1 = p2.sum(axis=2)
    px2 = p2.sum(axis=1)
    I_x1x2 = H(px1) + H(px2) - H(P_grid)

    pv = P_grid @ V
    HV_cond = H(V)
    H_V_given_X1X2 = P_grid @ HV_cond
    C = H(pv) - H_V_given_X1X2

    V2 = V.reshape(2, 2, -1)
    p_x2_v = np.einsum("mij,ijv->mjv", p2, V2)
    H_V_given_X2 = H(p_x2_v.reshape(M, -1)) - H(px2)
    A1 = H_V_given_X2 - H_V_given_X1X2  # I(X1; V | X2)

    p_x1_v = np.einsum("mij,ijv->miv", p2, V2)
    H_V_given_X1 = H(p_x1_v.reshape(M, -1)) - H(px1)
    A2 = H_V_given_X1 - H_V_given_X1X2  # I(X2; V | X1)

    H_x1_v = H(p_x1_v.reshape(M, -1))
    H_x2_v = H(p_x2_v.reshape(M, -1))
    H_v = H(pv)
    H_x1x2_v = H(P_grid) + H_V_given_X1X2
    I_x1x2_g_V = H_x1_v + H_x2_v - H_v - H_x1x2_v

    Dbal = I_x1x2_g_V - I_x1x2
    return A1, A2, C, Dbal


def solve_db_sym(W, V, N=25, r_iters=10, product_only=False):
    """Exact dual LP for max symmetric rate R = min(A1, A2, B/2, C/2) s.t. Dbal >= 0."""
    if product_only:
        # When Dbal = -I(X1; X2), feasible iff X1 perp X2 | T!
        # Grid over product distributions [a, 1-a] x [b, 1-b]
        gs = np.linspace(0.0, 1.0, N + 1)
        pts = []
        for a in gs:
            for b in gs:
                pts.append([(1 - a) * (1 - b), (1 - a) * b, a * (1 - b), a * b])
        P_grid = np.array(pts, dtype=float)
    else:
        P_grid = make_simplex_grid(N)

    A1, A2, C, Dbal = eval_quantities_split(P_grid, W, V)
    M = len(P_grid)
    r = np.ones(W.shape[1]) / W.shape[1]

    best_val = np.inf
    best_par = None
    for _ in range(r_iters):
        with np.errstate(divide="ignore", invalid="ignore"):
            D_Wr = np.where(W > 0, W * np.log2(np.where(W > 0, W, 1.0) / r[None, :]), 0.0).sum(axis=1)
        B_lin = P_grid @ D_Wr

        # Dual LP for max R s.t. A1 >= R, A2 >= R, B_lin/2 >= R, C/2 >= R, (Dbal >= 0)
        if product_only:
            # vars: [R, a1, a2, a3, a4]
            c_obj = [1.0, 0.0, 0.0, 0.0, 0.0]
            A_ub = np.column_stack([-np.ones(M), A1, A2, 0.5 * B_lin, 0.5 * C])
            A_eq = [[0.0, 1.0, 1.0, 1.0, 1.0]]
            bounds = [(None, None), (0, 1), (0, 1), (0, 1), (0, 1)]
        else:
            # vars: [R, a1, a2, a3, a4, lam]
            c_obj = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0]
            A_ub = np.column_stack([-np.ones(M), A1, A2, 0.5 * B_lin, 0.5 * C, Dbal])
            A_eq = [[0.0, 1.0, 1.0, 1.0, 1.0, 0.0]]
            bounds = [(None, None), (0, 1), (0, 1), (0, 1), (0, 1), (0, None)]

        res = linprog(c_obj, A_ub=A_ub, b_ub=np.zeros(M), A_eq=A_eq, b_eq=[1.0], bounds=bounds, method="highs")
        assert res.success, res.message
        if res.fun < best_val:
            best_val = res.fun
            best_par = (res.x.copy(), r.copy())

        w = np.maximum(-res.ineqlin.marginals, 0.0)
        if w.sum() > 0:
            w /= w.sum()
            p_bar = w @ P_grid
            r_new = np.maximum(p_bar @ W, 1e-15)
            r_new /= r_new.sum()
            if np.max(np.abs(r_new - r)) < 1e-11:
                break
            r = r_new

    return best_val, best_par


if __name__ == "__main__":
    W_kr = build_W_kramer()
    print("=== KRAMER CHANNEL Y = X1 + X2 + N ===")
    # Z = X1 (deterministic -> product_only=True!)
    P_z = np.zeros((4, 4, 2))
    for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
        P_z[idx, :, x1] = 1.0
    V_x1 = build_V_from_aux(W_kr, P_z)
    val, par = solve_db_sym(W_kr, V_x1, N=80, product_only=True)
    print(f"  Z = X1 (product only, N=80): R_sym = {val:.6f}  (sum = {2*val:.6f})  [Tandon-Ulukus: 0.45330]")
    print(f"    dual: {par[0]}")

    # Check Z = X1 + Bern(eps) (BSC version of X1)
    for eps in [0.0, 0.02, 0.05, 0.1, 0.2, 0.3, 0.5]:
        P_z = np.zeros((4, 4, 2))
        for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
            P_z[idx, :, x1] = 1 - eps
            P_z[idx, :, 1 - x1] = eps
        V = build_V_from_aux(W_kr, P_z)
        val, par = solve_db_sym(W_kr, V, N=25, product_only=False)
        print(f"  Z = X1 + Bern({eps:.2f}): R_sym = {val:.6f}  (sum = {2*val:.6f})")

    # Check Z = BEC(e) of X1 (erased X1: Z in {0, 1, e})
    for e in [0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0]:
        P_z = np.zeros((4, 4, 3))
        for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
            P_z[idx, :, x1] = 1 - e
            P_z[idx, :, 2] = e
        V = build_V_from_aux(W_kr, P_z)
        val, par = solve_db_sym(W_kr, V, N=25, product_only=False)
        print(f"  Z = BEC_X1({e:.2f}): R_sym = {val:.6f}  (sum = {2*val:.6f})")

    # Check Z = X1 ONLY when Y in {1, 2}, else const! (Output-selective genie!)
    print("  --- Output-selective genie on Kramer ---")
    for e in [0.0, 0.1, 0.2, 0.3, 0.5, 0.7, 1.0]:
        P_z = np.zeros((4, 4, 3))
        for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
            for y in range(4):
                if y in (1, 2):
                    P_z[idx, y, x1] = 1 - e
                    P_z[idx, y, 2] = e
                else:
                    P_z[idx, y, 2] = 1.0
        V = build_V_from_aux(W_kr, P_z)
        val, par = solve_db_sym(W_kr, V, N=25, product_only=False)
        print(f"  Z = X1*(Y in {{1,2}}) w/ eras {e:.2f}: R_sym = {val:.6f}  (sum = {2*val:.6f})")

    print("\n=== W_{1/2} (Y = X_J) ===")
    W_half = build_W_q(0.5)
    # Z = X1
    P_z = np.zeros((4, 2, 2))
    for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
        P_z[idx, :, x1] = 1.0
    V_x1 = build_V_from_aux(W_half, P_z)
    val, par = solve_db_sym(W_half, V_x1, N=80, product_only=True)
    print(f"  Z = X1 (product only, N=80): R_sym = {val:.6f}  (sum = {2*val:.6f})")
    print(f"    dual: {par[0]}")

    for e in [0.0, 0.2, 0.4, 0.6, 0.8, 0.9, 1.0]:
        P_z = np.zeros((4, 2, 3))
        for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
            P_z[idx, :, x1] = 1 - e
            P_z[idx, :, 2] = e
        V = build_V_from_aux(W_half, P_z)
        val, par = solve_db_sym(W_half, V, N=25, product_only=False)
        print(f"  Z = BEC_X1({e:.2f}): R_sym = {val:.6f}  (sum = {2*val:.6f})")
