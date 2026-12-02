"""Check of the exact per-time loss identity for linear-feedback codes (Claim 3, step 1):
for the Gaussian surrogate of ANY length-n linear-feedback code (message covariances K_1, K_2, K_3),
    n f(S) = 1/2 log2 det(I + sum_{j in S} K_j / N)
           = sum_i [ f_S(Q_i) - l_{S^c, i} ],
    Q_i = Cov(X_i | Y^{i-1}),   l_{T,i} = I(W_T ; Y_i | X_{T,i}, Y^{i-1})   (l_empty = 0),
and the submodularity identity  n [f(12) + f(13) - f(123) - f(1)] = I(W2; W3 | Y^n) >= 0.
(sigma(Q) := f_12 + f_13 - f_123 - f_1;  per-time form  sum_i [sigma(Q_i) + l_23 - l_2 - l_3].)
Random K_j, several n.  Pure numpy, floating point.  Usage: python identity_check.py [ntrials] [seed]"""
import sys, itertools
import numpy as np

N = 1.0
SETS = [S for r in range(1, 4) for S in itertools.combinations(range(3), r)]


def condvar(C, a, B):
    """Var(a'V | V_B) for joint covariance C."""
    if len(B) == 0:
        return float(a @ C @ a)
    CB = C[np.ix_(B, B)]; cb = C[B, :] @ a
    return float(a @ C @ a - cb @ np.linalg.solve(CB, cb))


def f_S(Q, S):
    S = list(S); Sc = [j for j in range(3) if j not in S]
    u = np.zeros(3); u[S] = 1
    return 0.5 * np.log2(1 + condvar(Q, u, Sc) / N)


def run(n, rng):
    Ks = []
    for _ in range(3):
        G = rng.normal(size=(n, n)) * rng.uniform(0.2, 1.5); Ks.append(G @ G.T / n)
    # joint vector: W1 (n), W2 (n), W3 (n), Z (n);  V = W1 + W2 + W3 + Z  (Y is equivalent to V)
    d = 4 * n
    C = np.zeros((d, d))
    for j in range(3):
        C[j * n:(j + 1) * n, j * n:(j + 1) * n] = Ks[j]
    C[3 * n:, 3 * n:] = N * np.eye(n)
    Lv = np.hstack([np.eye(n)] * 4)                       # V = Lv @ (W1, W2, W3, Z)
    full = np.vstack([np.eye(d), Lv])                     # coordinates: base (d) then V (n)
    CC = full @ C @ full.T
    Vidx = lambda i: d + i
    W = lambda j: list(range(j * n, (j + 1) * n))
    lhs = {S: 0.5 * np.log2(np.linalg.det(np.eye(n) + sum(Ks[j] for j in S) / N)) for S in SETS}
    rhs = {S: 0.0 for S in SETS}
    sig_sum = 0.0
    for i in range(n):
        past = [Vidx(t) for t in range(i)]
        # conditional covariance of everything given V^{i-1}
        if past:
            P_ = CC[np.ix_(past, past)]; Cp = CC[:, past]
            Cc = CC - Cp @ np.linalg.solve(P_, Cp.T)
        else:
            Cc = CC.copy()
        Xi = [j * n + i for j in range(3)]
        Q = Cc[np.ix_(Xi, Xi)]
        e = np.zeros(CC.shape[0]); e[Vidx(i)] = 1.0
        def loss(T):
            if not T:
                return 0.0
            BX = [j * n + i for j in T]; BW = sum((W(j) for j in T), [])
            return 0.5 * np.log2(condvar(Cc, e, BX) / condvar(Cc, e, BW))
        for S in SETS:
            Sc = tuple(j for j in range(3) if j not in S)
            rhs[S] += f_S(Q, S) - loss(Sc)
        sig = f_S(Q, (0, 1)) + f_S(Q, (0, 2)) - f_S(Q, (0, 1, 2)) - f_S(Q, (0,))
        sig_sum += sig + loss((1, 2)) - loss((1,)) - loss((2,))
    err = max(abs(lhs[S] - rhs[S]) for S in SETS)
    sub = lhs[(0, 1)] + lhs[(0, 2)] - lhs[(0, 1, 2)] - lhs[(0,)]
    return err, sub, sig_sum


if __name__ == '__main__':
    ntr = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    worst = 0.0; worst_sub = 0.0; minsub = np.inf
    for t in range(ntr):
        n = int(rng.integers(1, 9))
        err, sub, sig_sum = run(n, rng)
        worst = max(worst, err); worst_sub = max(worst_sub, abs(sub - sig_sum)); minsub = min(minsub, sub)
    print(f'{ntr} random linear codes (n <= 8): max |n f(S) - sum_i [f_S(Q_i) - l_Sc,i]| = {worst:.2e}')
    print(f'   max |n[f12+f13-f123-f1] - sum_i[sigma(Q_i)+l23-l2-l3]| = {worst_sub:.2e};  min n[f12+f13-f123-f1] = {minsub:.3e} (>= 0)')
