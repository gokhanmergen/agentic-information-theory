"""Test Tandon-Ulukus (2009) dependence balance bound INCLUDING the marginal cut-set bounds:
  R1 <= I(X1; Y, Z | X2, T)   AND   R1 <= I(X1; Y | X2)
  R2 <= I(X2; Y, Z | X1, T)   AND   R2 <= I(X2; Y | X1)
  R1 + R2 <= I(X1, X2; Y)     AND   R1 + R2 <= I(X1, X2; Y, Z | T)
  I(X1; X2 | T) <= I(X1; X2 | Y, Z, T)

Check on Kramer's channel (Y = X1 + X2 + N) and W_{1/2} (Y = X_J)!
"""
import numpy as np
from scipy.optimize import linprog, minimize
from explore_db import H, make_simplex_grid, build_W_kramer, build_W_q, build_V_from_aux
from explore_db_sym import eval_quantities_split


def solve_tu_full(W, V, N=25, r_iters=15, product_only=False):
    """Exact dual LP for Tandon-Ulukus symmetric rate including ALL 6 rate constraints:
      A1 = I(X1; Y, Z | X2, T)
      A2 = I(X2; Y, Z | X1, T)
      B1 = I(X1; Y | X2)    <= E[ D(W(.|X1,X2) || q1(.|X2)) ]
      B2 = I(X2; Y | X1)    <= E[ D(W(.|X1,X2) || q2(.|X1)) ]
      B  = I(X1, X2; Y)     <= E[ D(W(.|X1,X2) || r(.)) ]
      C  = I(X1, X2; Y, Z | T)
    """
    if product_only:
        gs = np.linspace(0.0, 1.0, N + 1)
        pts = [[(1 - a) * (1 - b), (1 - a) * b, a * (1 - b), a * b] for a in gs for b in gs]
        P_grid = np.array(pts, dtype=float)
    else:
        P_grid = make_simplex_grid(N)

    A1, A2, C, Dbal = eval_quantities_split(P_grid, W, V)
    M = len(P_grid)
    ny = W.shape[1]

    # Reference distributions: r(y), q1(y|x2) shape (2, ny), q2(y|x1) shape (2, ny)
    r = np.ones(ny) / ny
    q1 = np.ones((2, ny)) / ny
    q2 = np.ones((2, ny)) / ny

    best_val = np.inf
    best_par = None

    for it in range(r_iters):
        with np.errstate(divide="ignore", invalid="ignore"):
            D_Wr = np.where(W > 0, W * np.log2(np.where(W > 0, W, 1.0) / r[None, :]), 0.0).sum(axis=1)
            # idx 0=(0,0), 1=(0,1), 2=(1,0), 3=(1,1) -> x1 = idx//2, x2 = idx%2
            q1_rows = np.array([q1[0], q1[1], q1[0], q1[1]])
            q2_rows = np.array([q2[0], q2[0], q2[1], q2[1]])
            D_Wq1 = np.where(W > 0, W * np.log2(np.where(W > 0, W, 1.0) / q1_rows), 0.0).sum(axis=1)
            D_Wq2 = np.where(W > 0, W * np.log2(np.where(W > 0, W, 1.0) / q2_rows), 0.0).sum(axis=1)

        B_lin = P_grid @ D_Wr
        B1_lin = P_grid @ D_Wq1
        B2_lin = P_grid @ D_Wq2

        cols = [A1, A2, B1_lin, B2_lin, 0.5 * B_lin, 0.5 * C]
        n_a = len(cols)
        if product_only:
            c_obj = [1.0] + [0.0] * n_a
            A_ub = np.column_stack([-np.ones(M)] + cols)
            A_eq = [[0.0] + [1.0] * n_a]
            bounds = [(None, None)] + [(0, 1)] * n_a
        else:
            c_obj = [1.0] + [0.0] * n_a + [0.0]
            A_ub = np.column_stack([-np.ones(M)] + cols + [Dbal])
            A_eq = [[0.0] + [1.0] * n_a + [0.0]]
            bounds = [(None, None)] + [(0, 1)] * n_a + [(0, None)]

        res = linprog(c_obj, A_ub=A_ub, b_ub=np.zeros(M), A_eq=A_eq, b_eq=[1.0], bounds=bounds, method="highs")
        assert res.success, res.message
        if res.fun < best_val:
            best_val = res.fun
            best_par = (res.x.copy(), r.copy(), q1.copy(), q2.copy())

        w = np.maximum(-res.ineqlin.marginals, 0.0)
        if w.sum() == 0:
            break
        w /= w.sum()
        p_bar = w @ P_grid  # (4,)
        r_new = np.maximum(p_bar @ W, 1e-15)
        r_new /= r_new.sum()

        p2 = p_bar.reshape(2, 2)
        W2 = W.reshape(2, 2, ny)
        q1_new = np.zeros((2, ny))
        q2_new = np.zeros((2, ny))
        for x2 in range(2):
            mass = p2[:, x2].sum()
            if mass > 1e-12:
                q1_new[x2] = (p2[:, x2] @ W2[:, x2, :]) / mass
            else:
                q1_new[x2] = r_new
        for x1 in range(2):
            mass = p2[x1, :].sum()
            if mass > 1e-12:
                q2_new[x1] = (p2[x1, :] @ W2[x1, :, :]) / mass
            else:
                q2_new[x1] = r_new
        q1_new = np.maximum(q1_new, 1e-15); q1_new /= q1_new.sum(axis=1, keepdims=True)
        q2_new = np.maximum(q2_new, 1e-15); q2_new /= q2_new.sum(axis=1, keepdims=True)

        diff = max(np.max(np.abs(r_new - r)), np.max(np.abs(q1_new - q1)), np.max(np.abs(q2_new - q2)))
        r, q1, q2 = r_new, q1_new, q2_new
        if diff < 1e-11:
            break

    return best_val, best_par


if __name__ == "__main__":
    W_kr = build_W_kramer()
    print("=== KRAMER CHANNEL Y = X1 + X2 + N (Tandon-Ulukus pub: 0.45330) ===")
    P_z = np.zeros((4, 4, 2))
    for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
        P_z[idx, :, x1] = 1.0
    V_x1 = build_V_from_aux(W_kr, P_z)
    val, par = solve_tu_full(W_kr, V_x1, N=100, product_only=True)
    print(f"  Z = X1 (product_only, N=100): R_sym = {val:.8f}  (sum = {2*val:.8f})")
    print(f"    dual [R, a_A1, a_A2, a_B1, a_B2, a_B/2, a_C/2] = {np.round(par[0], 5)}")

    # Also test Z = X1*(Y in {1,2}) + erased/noisy!
    for eps in [0.0, 0.05, 0.1, 0.15, 0.2, 0.3]:
        P_z = np.zeros((4, 4, 2))
        for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
            P_z[idx, :, x1] = 1 - eps
            P_z[idx, :, 1 - x1] = eps
        V = build_V_from_aux(W_kr, P_z)
        val, _ = solve_tu_full(W_kr, V, N=28, product_only=False)
        print(f"  Z = X1 + Bern({eps:.2f}): R_sym = {val:.6f}  (sum = {2*val:.6f})")

    for e in [0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.7]:
        P_z = np.zeros((4, 4, 3))
        for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
            P_z[idx, :, x1] = 1 - e
            P_z[idx, :, 2] = e
        V = build_V_from_aux(W_kr, P_z)
        val, _ = solve_tu_full(W_kr, V, N=28, product_only=False)
        print(f"  Z = BEC_X1({e:.2f}): R_sym = {val:.6f}  (sum = {2*val:.6f})")

    print("\n=== W_{1/2} (Y = X_J) ===")
    W_half = build_W_q(0.5)
    P_z = np.zeros((4, 2, 2))
    for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
        P_z[idx, :, x1] = 1.0
    V_x1 = build_V_from_aux(W_half, P_z)
    val, par = solve_tu_full(W_half, V_x1, N=100, product_only=True)
    print(f"  Z = X1 (product_only, N=100): R_sym = {val:.8f}  (sum = {2*val:.8f})")
    print(f"    dual [R, a_A1, a_A2, a_B1, a_B2, a_B/2, a_C/2] = {np.round(par[0], 5)}")

    # Also test Z = J on W_{1/2} WITH marginal cut-set bounds!
    P_z = np.zeros((4, 2, 2))
    for idx, (x1, x2) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
        for y in range(2):
            if x1 == x2:
                P_z[idx, y] = [0.5, 0.5]
            else:
                j = 0 if y == x1 else 1
                P_z[idx, y, j] = 1.0
    V_j = build_V_from_aux(W_half, P_z)
    val, par = solve_tu_full(W_half, V_j, N=100, product_only=True)
    print(f"  Z = J (product_only, N=100):  R_sym = {val:.8f}  (sum = {2*val:.8f})")
    print(f"    dual [R, a_A1, a_A2, a_B1, a_B2, a_B/2, a_C/2] = {np.round(par[0], 5)}")
