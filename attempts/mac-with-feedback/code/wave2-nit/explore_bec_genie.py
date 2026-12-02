"""Test whether a NOISY/ERASED genie Z = BEC_{X1}(eps) or Z = BSC_{X1}(eps) (or general P(Z|X1,X2,Y))
STRICTLY BEATS the deterministic genie Z = X1 (Tandon-Ulukus 0.45330 on Kramer, 0.31581 on W_{1/2})!

For Z = BEC_{X1}(eps) (independent erasure of X1 with prob eps):
  - A1(p) = (1 - eps) * I(X1; X1, Y | X2) + eps * I(X1; Y | X2)
          = (1 - eps) * H(X1 | X2) + eps * I(X1; Y | X2)     [check! When Z=X1, I(X1; Y, X1 | X2) = H(X1 | X2)!]
  - A2(p) = I(X2; Y, Z | X1) = I(X2; Y | X1)                 [exact! Since Z - X1 - (X2, Y)]
  - Dbal(p) = eps * I(X1; X2 | Y) - I(X1; X2)                [exact!]

And for ANY symmetric MAC (Kramer, W_{1/2}), the Coupled Two-Genie bound at symmetric p_bar(alpha)
(combining Z1 = BEC_{X1}(eps) and Z2 = BEC_{X2}(eps) on the same p_bar(alpha)) is:
  R_sym <= max_{alpha in [0,1]} min(
      0.5 * I_{p_bar(alpha)}(X1, X2; Y),
      max_{p(t) p(x1,x2|t): E[p]=p_bar(alpha), E[Dbal]>=0} min(E[A1], E[A2])
  )
Wait: check! Is the feasible set convex in p_bar? YES!
So by concavity + symmetry, the global max over ALL p_bar in Delta_3 IS attained at p_bar(alpha)!
AND we can solve the inner LP in 7 dual variables [lam0, lam1, lam2, lam3, u1, u2, mu] (mu >= 0 for Dbal)!
"""
import numpy as np
from scipy.optimize import linprog
from explore_db import H, make_simplex_grid, build_W_kramer, build_W_q


def precompute_base(W, N=40):
    """Precompute H(X1|X2), I(X1;Y|X2), I(X2;Y|X1), I(X1;X2), I(X1;X2|Y) on the 3-simplex grid."""
    P = make_simplex_grid(N)
    # Also add product grid points so eps=0 is well-covered!
    gs = np.linspace(0.0, 1.0, 81)
    prod_pts = np.array([[(1 - a) * (1 - b), (1 - a) * b, a * (1 - b), a * b] for a in gs for b in gs])
    P = np.vstack([P, prod_pts])
    M = len(P)
    p2 = P.reshape(M, 2, 2)
    px1 = p2.sum(axis=2)
    px2 = p2.sum(axis=1)

    H_x1x2 = H(P)
    H_x1 = H(px1)
    H_x2 = H(px2)
    H_x1_g_x2 = H_x1x2 - H_x2
    I_x1x2 = H_x1 + H_x2 - H_x1x2

    ny = W.shape[1]
    W2 = W.reshape(2, 2, ny)
    py = P @ W
    HW = H(W)
    H_y_g_x1x2 = P @ HW

    p_x2_y = np.einsum("mij,ijy->mjy", p2, W2)
    p_x1_y = np.einsum("mij,ijy->miy", p2, W2)
    H_x2_y = H(p_x2_y.reshape(M, -1))
    H_x1_y = H(p_x1_y.reshape(M, -1))

    I_x1_y_g_x2 = (H_x2_y - H_x2) - H_y_g_x1x2
    I_x2_y_g_x1 = (H_x1_y - H_x1) - H_y_g_x1x2

    H_y = H(py)
    I_x1x2_g_y = H_x1_y + H_x2_y - H_y - (H_x1x2 + H_y_g_x1x2)

    return P, H_x1_g_x2, I_x1_y_g_x2, I_x2_y_g_x1, I_x1x2, I_x1x2_g_y


def eval_bec_genie(W, base, eps, alphas):
    P, H_x1_g_x2, I1, I2, Ix, Ix_g_y = base
    M = len(P)
    A1 = (1.0 - eps) * H_x1_g_x2 + eps * I1
    A2 = I2
    Dbal = eps * Ix_g_y - Ix

    best = (-1.0, None)
    for alpha in alphas:
        p_bar = np.array([(1 - alpha) / 2, alpha / 2, alpha / 2, (1 - alpha) / 2])
        I_sum = float(H(p_bar @ W) - p_bar @ H(W))
        # Dual LP: vars [lam0, lam1, lam2, lam3, u1, u2, mu]
        # min lam . p_bar
        # s.t. u1*A1 + u2*A2 + mu*Dbal - P @ lam <= 0,  u1 + u2 = 1, u1, u2, mu >= 0
        c_obj = [p_bar[0], p_bar[1], p_bar[2], p_bar[3], 0.0, 0.0, 0.0]
        A_ub = np.column_stack([-P, A1, A2, Dbal])
        A_eq = [[0.0, 0.0, 0.0, 0.0, 1.0, 1.0, 0.0]]
        bounds = [(None, None)] * 4 + [(0, 1), (0, 1), (0, None)]
        res = linprog(c_obj, A_ub=A_ub, b_ub=np.zeros(M), A_eq=A_eq, b_eq=[1.0], bounds=bounds, method="highs")
        assert res.success, res.message
        val = min(0.5 * I_sum, res.fun)
        if val > best[0]:
            best = (val, (alpha, 0.5 * I_sum, res.fun, res.x))
    return best


if __name__ == "__main__":
    print("=== KRAMER CHANNEL Y = X1 + X2 + N (Z = X1 gives 0.45329) ===")
    W_kr = build_W_kramer()
    base_kr = precompute_base(W_kr, N=30)
    alphas_kr = np.linspace(0.32, 0.39, 15)
    for eps in [0.0, 0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0]:
        val, info = eval_bec_genie(W_kr, base_kr, eps, alphas_kr)
        print(f"  eps={eps:.2f}: R_sym = {val:.7f} (sum={2*val:.7f}) at alpha={info[0]:.3f} "
              f"[halfI={info[1]:.6f}, fT={info[2]:.6f}, u1={info[3][4]:.3f}, mu={info[3][6]:.3f}]", flush=True)

    print("\n=== W_{1/2} (Y = X_J) (Z = X1 gives 0.31581) ===")
    W_h = build_W_q(0.5)
    base_h = precompute_base(W_h, N=30)
    alphas_h = np.linspace(0.34, 0.42, 17)
    for eps in [0.0, 0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0]:
        val, info = eval_bec_genie(W_h, base_h, eps, alphas_h)
        print(f"  eps={eps:.2f}: R_sym = {val:.7f} (sum={2*val:.7f}) at alpha={info[0]:.3f} "
              f"[halfI={info[1]:.6f}, fT={info[2]:.6f}, u1={info[3][4]:.3f}, mu={info[3][6]:.3f}]", flush=True)
