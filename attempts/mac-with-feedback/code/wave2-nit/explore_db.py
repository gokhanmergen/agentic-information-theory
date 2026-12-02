"""Explore Hekstra-Willems & Tandon-Ulukus dependence balance outer bounds via exact LP duality
over the 3-simplex Delta({0,1} x {0,1}).

For any auxiliary channel P(z | x1, x2, y), the Tandon-Ulukus outer bound on sum-rate is:
  max_{p(t) p(x1,x2|t)} min(A, B, C)   s.t.  D_bal >= 0
where:
  A = I(X1; Y, Z | X2, T) + I(X2; Y, Z | X1, T)
  B = I(X1, X2; Y)  <=  E_{p(x1,x2)}[ D(W(.|x1,x2) || r) ]   for any output pmf r
  C = I(X1, X2; Y, Z | T)
  D_bal = I(X1; X2 | Y, Z, T) - I(X1; X2 | T)

By strong duality (exact!), this equals:
  inf_{a1+a2+a3=1, a_i>=0, lam>=0, r}  max_{p in Delta_3}
      [ a1 * A(p) + a2 * <p, D(W||r)> + a3 * C(p) + lam * D_bal(p) ].
"""
import numpy as np
from scipy.optimize import linprog, minimize


def H(p, axis=-1):
    p = np.asarray(p, dtype=float)
    with np.errstate(divide="ignore", invalid="ignore"):
        t = np.where(p > 0, -p * np.log2(np.where(p > 0, p, 1.0)), 0.0)
    return t.sum(axis=axis)


def make_simplex_grid(N=20):
    """All p = (p00, p01, p10, p11) on grid of step 1/N."""
    pts = []
    for i in range(N + 1):
        for j in range(N + 1 - i):
            for k in range(N + 1 - i - j):
                l = N - i - j - k
                pts.append((i / N, j / N, k / N, l / N))
    return np.array(pts, dtype=float)


def eval_quantities(P_grid, W, V):
    """
    P_grid: (M, 4) joint distributions p(x1, x2) ordered (00, 01, 10, 11)
    W: (4, ny) original channel W(y | x1, x2)
    V: (4, nv) enhanced channel V(v | x1, x2) where v = (y, z)
    Returns arrays of length M:
      A = I(X1; V | X2) + I(X2; V | X1)
      C = I(X1, X2; V)
      Dbal = I(X1; X2 | V) - I(X1; X2)
      B_exact = I(X1, X2; Y)
    """
    M = P_grid.shape[0]
    p2 = P_grid.reshape(M, 2, 2)  # p[m, x1, x2]
    px1 = p2.sum(axis=2)  # (M, 2)
    px2 = p2.sum(axis=1)  # (M, 2)
    # I(X1; X2) = H(X1) + H(X2) - H(X1, X2)
    I_x1x2 = H(px1) + H(px2) - H(P_grid)

    # Joint p(x1, x2, v) = P_grid[:, :, None] * V[None, :, :]  shape (M, 4, nv)
    pv = P_grid @ V  # (M, nv)
    HV_cond = H(V)   # (4,)
    H_V_given_X1X2 = P_grid @ HV_cond  # (M,)
    C = H(pv) - H_V_given_X1X2  # I(X1, X2; V)

    # I(X1; V | X2) = H(V | X2) - H(V | X1, X2)
    # p(x2, v): sum over x1
    V2 = V.reshape(2, 2, -1)  # (x1, x2, nv)
    p_x2_v = np.einsum("mij,ijv->mjv", p2, V2)  # (M, 2, nv)
    H_V_given_X2 = H(p_x2_v.reshape(M, -1)) - H(px2)
    I_x1_V_g_x2 = H_V_given_X2 - H_V_given_X1X2

    p_x1_v = np.einsum("mij,ijv->miv", p2, V2)  # (M, 2, nv)
    H_V_given_X1 = H(p_x1_v.reshape(M, -1)) - H(px1)
    I_x2_V_g_x1 = H_V_given_X1 - H_V_given_X1X2

    A = I_x1_V_g_x2 + I_x2_V_g_x1

    # I(X1; X2 | V) = H(X1 | V) + H(X2 | V) - H(X1, X2 | V)
    # = [H(X1, V) - H(V)] + [H(X2, V) - H(V)] - [H(X1, X2, V) - H(V)]
    # = H(X1, V) + H(X2, V) - H(V) - H(X1, X2, V)
    # Notice H(X1, X2, V) = H(X1, X2) + H(V | X1, X2)
    H_x1_v = H(p_x1_v.reshape(M, -1))
    H_x2_v = H(p_x2_v.reshape(M, -1))
    H_v = H(pv)
    H_x1x2_v = H(P_grid) + H_V_given_X1X2
    I_x1x2_g_V = H_x1_v + H_x2_v - H_v - H_x1x2_v

    Dbal = I_x1x2_g_V - I_x1x2

    # Also B_exact = I(X1, X2; Y)
    py = P_grid @ W
    B_exact = H(py) - P_grid @ H(W)

    return A, B_exact, C, Dbal


def solve_db_bound(W, V, N=24, r_iters=8, use_C=True):
    """Solve the dependence balance outer bound via grid LP + alternating r update."""
    P_grid = make_simplex_grid(N)
    A, B_exact, C, Dbal = eval_quantities(P_grid, W, V)
    M = len(P_grid)

    # Initialize r = uniform output distribution
    r = np.ones(W.shape[1]) / W.shape[1]

    best_val = np.inf
    best_params = None

    for it in range(r_iters):
        # D(W(.|x) || r) for each x in {00, 01, 10, 11}
        with np.errstate(divide="ignore", invalid="ignore"):
            D_Wr = np.where(W > 0, W * np.log2(np.where(W > 0, W, 1.0) / r[None, :]), 0.0).sum(axis=1)
        B_lin = P_grid @ D_Wr  # (M,)

        # Primal LP over weights w >= 0, sum w = 1:
        # max t  s.t.  w . A >= t, w . B_lin >= t, (w . C >= t), w . Dbal >= 0
        # Dual LP: variables = (t_val, a1, a2, a3, lam)
        # min t_val
        # s.t. a1 + a2 + a3 = 1, a1, a2, a3, lam >= 0
        #      a1*A[m] + a2*B_lin[m] + a3*C[m] + lam*Dbal[m] <= t_val   for all m
        if use_C:
            # vars: [t_val, a1, a2, a3, lam]
            c_obj = [1.0, 0.0, 0.0, 0.0, 0.0]
            A_ub = np.column_stack([-np.ones(M), A, B_lin, C, Dbal])
            b_ub = np.zeros(M)
            A_eq = [[0.0, 1.0, 1.0, 1.0, 0.0]]
            b_eq = [1.0]
            bounds = [(None, None), (0, 1), (0, 1), (0, 1), (0, None)]
        else:
            c_obj = [1.0, 0.0, 0.0, 0.0]
            A_ub = np.column_stack([-np.ones(M), A, B_lin, Dbal])
            b_ub = np.zeros(M)
            A_eq = [[0.0, 1.0, 1.0, 0.0]]
            b_eq = [1.0]
            bounds = [(None, None), (0, 1), (0, 1), (0, None)]

        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        assert res.success, res.message
        val = res.fun
        if val < best_val:
            best_val = val
            best_params = (res.x.copy(), r.copy())

        # Primal weights are dual marginals of A_ub!
        w = -res.ineqlin.marginals
        w = np.maximum(w, 0.0)
        if w.sum() > 0:
            w /= w.sum()
            p_bar = w @ P_grid
            r_new = p_bar @ W
            r_new = np.maximum(r_new, 1e-15)
            r_new /= r_new.sum()
            if np.max(np.abs(r_new - r)) < 1e-10:
                break
            r = r_new

    return best_val, best_params


def build_W_kramer():
    """Y = X1 + X2 + N, N ~ Bern(1/2), Y in {0,1,2,3}."""
    W = np.zeros((4, 4))
    for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
        for n in (0, 1):
            W[idx, x1 + x2 + n] += 0.5
    return W


def build_W_q(q):
    """P(Y=1 | x1, x2) = q * (x1 + x2)."""
    W = np.zeros((4, 2))
    for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
        p1 = q * (x1 + x2)
        W[idx] = [1 - p1, p1]
    return W


def build_V_from_aux(W, P_z_given_xy):
    """
    W: (4, ny)
    P_z_given_xy: (4, ny, nz) conditional pmf of Z given (x1, x2, y)
    Returns V: (4, ny * nz) where V[x, y*nz + z] = W[x, y] * P_z_given_xy[x, y, z].
    """
    nx, ny = W.shape
    nz = P_z_given_xy.shape[2]
    V = (W[:, :, None] * P_z_given_xy).reshape(nx, ny * nz)
    return V


if __name__ == "__main__":
    W_kr = build_W_kramer()
    val_kr_hw, par_kr_hw = solve_db_bound(W_kr, W_kr, N=25)
    print(f"Kramer channel (Y=X1+X2+N):")
    print(f"  Pure HW (Z=const) DB sum-rate = {val_kr_hw:.6f}  (sym = {val_kr_hw/2:.6f})  [Tandon-Ulukus pub: 0.45330 -> sum 0.90660]")
    print(f"    dual params: {par_kr_hw[0]}")

    # Check Tandon-Ulukus choice: Z = N (revealing noise -> binary adder) vs noisy N
    # Given (x1, x2, y), n = y - x1 - x2 is deterministic!
    for eps in [0.0, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.35, 0.4, 0.5]:
        P_z = np.zeros((4, 4, 2))
        for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
            for y in range(4):
                n = y - x1 - x2
                if n in (0, 1):
                    P_z[idx, y, n] = 1 - eps
                    P_z[idx, y, 1 - n] = eps
                else:
                    P_z[idx, y, :] = [0.5, 0.5]
        V = build_V_from_aux(W_kr, P_z)
        v, par = solve_db_bound(W_kr, V, N=25)
        print(f"  Z = N + Bern({eps:.2f}) DB sum-rate = {v:.6f}  (sym = {v/2:.6f})")

    # Check Z = X1 + Bern(eps) (erased / noisy X1)
    for eps in [0.0, 0.1, 0.2, 0.3, 0.4]:
        P_z = np.zeros((4, 4, 2))
        for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
            for y in range(4):
                P_z[idx, y, x1] = 1 - eps
                P_z[idx, y, 1 - x1] = eps
        V = build_V_from_aux(W_kr, P_z)
        v, par = solve_db_bound(W_kr, V, N=25)
        print(f"  Z = X1 + Bern({eps:.2f}) DB sum-rate = {v:.6f}  (sym = {v/2:.6f})")

    # Now W_{1/2}
    print("\nW_{1/2} (Y = X_J):")
    W_half = build_W_q(0.5)
    val_h_hw, par_h_hw = solve_db_bound(W_half, W_half, N=25)
    print(f"  Pure HW (Z=const) DB sum-rate = {val_h_hw:.6f}  (sym = {val_h_hw/2:.6f})")
    print(f"    dual params: {par_h_hw[0]}")

    # Z = J (exact or noisy) on W_{1/2}:
    # When x1=x2, J ~ Bern(1/2) independent of Y; when x1 != x2, Y=X1 => J=1, Y=X2 => J=2!
    for eps in [0.0, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.4, 0.5]:
        P_z = np.zeros((4, 2, 2))
        for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
            for y in range(2):
                if x1 == x2:
                    P_z[idx, y] = [0.5, 0.5]
                else:
                    j = 0 if y == x1 else 1
                    P_z[idx, y, j] = 1 - eps
                    P_z[idx, y, 1 - j] = eps
        V = build_V_from_aux(W_half, P_z)
        v, par = solve_db_bound(W_half, V, N=25)
        print(f"  Z = J + Bern({eps:.2f}) DB sum-rate = {v:.6f}  (sym = {v/2:.6f})")

    # Also Z = erasure version of J (BEC(e)): Z in {0, 1, e}
    for e in [0.0, 0.2, 0.4, 0.6, 0.8, 0.9, 1.0]:
        P_z = np.zeros((4, 2, 3))
        for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
            for y in range(2):
                if x1 == x2:
                    P_z[idx, y] = [(1 - e) / 2, (1 - e) / 2, e]
                else:
                    j = 0 if y == x1 else 1
                    P_z[idx, y, j] = 1 - e
                    P_z[idx, y, 2] = e
        V = build_V_from_aux(W_half, P_z)
        v, par = solve_db_bound(W_half, V, N=25)
        print(f"  Z = BEC_J({e:.2f}) DB sum-rate = {v:.6f}  (sym = {v/2:.6f})")
