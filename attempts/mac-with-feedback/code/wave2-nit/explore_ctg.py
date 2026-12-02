"""Compute the Coupled Two-Genie (Z1=X1, Z2=X2) Dependence Balance Outer Bound!

Theorem (Coupled Two-Genie Outer Bound):
For ANY feedback code on a DM-MAC W achieving (R1, R2) with time-averaged input law p_bar:
  - From Z1 = X1 (T1 = (Q, Y^{Q-1}, X1^{Q-1})): X1 perp X2 | T1, E[p1|T1 x p2|T1] = p_bar,
      R1 <= H(X1 | T1),   R2 <= I(X2; Y | X1, T1).
  - From Z2 = X2 (T2 = (Q, Y^{Q-1}, X2^{Q-1})): X1 perp X2 | T2, E[q1|T2 x q2|T2] = p_bar,
      R2 <= H(X2 | T2),   R1 <= I(X1; Y | X2, T2).
  - Cut-set sum-rate:
      R1 + R2 <= I_{p_bar}(X1, X2; Y).

Notice: the feasible set of (R1, R2, p_bar) is CONVEX!
For a symmetric MAC (user-swap + bit-flip invariant) at R1 = R2 = R:
By concavity + symmetry, the global maximum over ALL p_bar in Delta_3 is attained at
  p_bar(alpha) = ((1-alpha)/2, alpha/2, alpha/2, (1-alpha)/2)  for alpha in [0, 1]!
And at symmetric p_bar(alpha), T2 is just the user-swap of T1!
So the exact Coupled Two-Genie bound on symmetric rate is:
  R_CTG = max_{alpha in [0, 1]} min(
      0.5 * I_{p_bar(alpha)}(X1, X2; Y),
      max_{T: X1 perp X2 | T, E[p1|T x p2|T] = p_bar(alpha)} min(H(X1 | T), I(X2; Y | X1, T))
  ).
Even better: by LP duality over (a, b) in [0, 1]^2, for ANY fixed alpha (or jointly over alpha!),
we get a RIGOROUS DUAL CERTIFICATE with NO cardinality assumption on T!
"""
import numpy as np
from scipy.optimize import linprog
from explore_db import H, build_W_kramer, build_W_q


def eval_product_grid(W, N=200):
    gs = np.linspace(0.0, 1.0, N + 1)
    A_grid, B_grid = np.meshgrid(gs, gs, indexing="ij")
    a = A_grid.ravel()  # P(X1 = 1)
    b = B_grid.ravel()  # P(X2 = 1)
    P = np.column_stack([(1 - a) * (1 - b), (1 - a) * b, a * (1 - b), a * b])  # (M, 4)

    # H(X1) = h(a)
    H1 = H(np.column_stack([1 - a, a]))
    # I(X2; Y | X1) for product distribution (a, b):
    # = (1-a) * I(X2; Y | X1=0) + a * I(X2; Y | X1=1)
    W2 = W.reshape(2, 2, -1)
    HV = H(W2)  # (2, 2)
    # X1=0: p(y) = (1-b) W[0,0] + b W[0,1]
    py_x1_0 = (1 - b)[:, None] * W2[0, 0][None, :] + b[:, None] * W2[0, 1][None, :]
    I2_g_0 = H(py_x1_0) - ((1 - b) * HV[0, 0] + b * HV[0, 1])
    py_x1_1 = (1 - b)[:, None] * W2[1, 0][None, :] + b[:, None] * W2[1, 1][None, :]
    I2_g_1 = H(py_x1_1) - ((1 - b) * HV[1, 0] + b * HV[1, 1])
    I2_g_X1 = (1 - a) * I2_g_0 + a * I2_g_1
    return a, b, P, H1, I2_g_X1


def solve_ctg_at_alpha(W, P, H1, I2_g_X1, alpha):
    """For fixed p_bar(alpha) = ((1-a)/2, a/2, a/2, (1-a)/2),
    maximize min(H(X1|T), I(X2; Y|X1, T)) s.t. E[p] = p_bar(alpha).
    Using dual LP (much faster: only 6 variables!):
      min t + lam . p_bar(alpha)
      s.t. u1 + u2 = 1, u1, u2 >= 0
           u1 * H1[m] + u2 * I2_g_X1[m] <= t + lam . P[m]   for all m
      (Note: since sum_x P[m,x] = 1, we can drop t and just use lam in R^4!)
    """
    p_bar = np.array([(1 - alpha) / 2, alpha / 2, alpha / 2, (1 - alpha) / 2])
    # Exact I_{p_bar}(X1, X2; Y)
    py = p_bar @ W
    I_sum = float(H(py) - p_bar @ H(W))

    # Dual LP: vars = [lam0, lam1, lam2, lam3, u1, u2]
    # min lam . p_bar
    # s.t. u1*H1 + u2*I2_g_X1 - P @ lam <= 0,  u1 + u2 = 1, u1, u2 >= 0
    M = len(P)
    c_obj = [p_bar[0], p_bar[1], p_bar[2], p_bar[3], 0.0, 0.0]
    A_ub = np.column_stack([-P, H1, I2_g_X1])
    A_eq = [[0.0, 0.0, 0.0, 0.0, 1.0, 1.0]]
    bounds = [(None, None)] * 4 + [(0, 1), (0, 1)]
    res = linprog(c_obj, A_ub=A_ub, b_ub=np.zeros(M), A_eq=A_eq, b_eq=[1.0], bounds=bounds, method="highs")
    assert res.success, res.message
    return min(0.5 * I_sum, res.fun), 0.5 * I_sum, res.fun, res.x


def scan_channel(name, W, N=150):
    print(f"=== {name} (N={N}) ===")
    a, b, P, H1, I2_g_X1 = eval_product_grid(W, N=N)
    # Coarse scan of alpha in [0.02, 0.50]
    best = (-1.0, None)
    for alpha in np.linspace(0.05, 0.50, 46):
        val, half_I, f_t, x = solve_ctg_at_alpha(W, P, H1, I2_g_X1, alpha)
        if val > best[0]:
            best = (val, (alpha, half_I, f_t, x))
    a0 = best[1][0]
    # Fine scan around a0
    for alpha in np.linspace(max(0.01, a0 - 0.02), min(0.50, a0 + 0.02), 81):
        val, half_I, f_t, x = solve_ctg_at_alpha(W, P, H1, I2_g_X1, alpha)
        if val > best[0]:
            best = (val, (alpha, half_I, f_t, x))
    val, (alpha, half_I, f_t, x) = best
    print(f"  Best Coupled Two-Genie R_sym = {val:.8f}  (sum = {2*val:.8f})  at alpha = {alpha:.5f}")
    print(f"    0.5*I(X1,X2;Y) = {half_I:.8f},  max min(H1|T, I2|X1T) = {f_t:.8f}")
    print(f"    dual [lam00, lam01, lam10, lam11, u1, u2] = {np.round(x, 6)}")

    # Also compare: what if we ONLY require I(X2; Y | X1, T) (i.e. u1 = 0, u2 = 1) at symmetric p_bar(alpha)?
    # Notice: in solve_ctg_at_alpha, if u1 = 0, it's ONLY R <= I(X2; Y | X1, T)!
    best_only_I2 = (-1.0, None)
    for alpha in np.linspace(max(0.01, a0 - 0.05), min(0.50, a0 + 0.05), 51):
        p_bar = np.array([(1 - alpha) / 2, alpha / 2, alpha / 2, (1 - alpha) / 2])
        I_sum = float(H(p_bar @ W) - p_bar @ H(W))
        c_obj = list(p_bar)
        res = linprog(c_obj, A_ub=-P, b_ub=-I2_g_X1, bounds=[(None, None)] * 4, method="highs")
        v = min(0.5 * I_sum, res.fun)
        if v > best_only_I2[0]:
            best_only_I2 = (v, (alpha, 0.5 * I_sum, res.fun, res.x))
    v2, (al2, hI2, ft2, x2) = best_only_I2
    print(f"  Even WITHOUT H(X1|T) (just R<=I(X2;Y|X1,T) + symmetric p_bar): R_sym = {v2:.8f} (sum = {2*v2:.8f}) at alpha={al2:.5f}")


if __name__ == "__main__":
    scan_channel("Kramer channel Y = X1 + X2 + N (TU pub: 0.45330)", build_W_kramer(), N=150)
    print()
    scan_channel("W_{1/2} (Y = X_J)", build_W_q(0.5), N=150)
    print()
    scan_channel("W_{0.4} (Bross-Lapidoth q=0.4)", build_W_q(0.4), N=150)
