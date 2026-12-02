"""Numerical checks of the Gaussian synergy lemma (Claim 2 of the attempt) and of the loss
identities on the best known linear codes (Claim 5).  numpy only, floating point.

Notation (one time step, everything conditioned on the past outputs, zero mean, jointly Gaussian):
X = (X1, X2, X3) with covariance Q;  U2, U3 vectors with Cov(U_j, X_j) = 0;  Z ~ N(0, N).
    l2   = I(U2; X1+X3+Z | X2)          l12' = I(U2; X3+Z | X1, X2)
    l3   = I(U3; X1+X2+Z | X3)          l13' = I(U3; X2+Z | X1, X3)
    l23  = I(U2, U3; X1+Z | X2, X3)
Lemma: with rho_T^2 = 1 - exp(-2 l_T) and the constants e, K of the attempt file,
    tau := e^2 K^2 / rho23^2 < 1/2   ==>   Corr(L2, L3) <= -1 + 2 tau  for the l23-optimal
    functional L = L2(U2) + L3(U3), hence the canonical correlation rho_max(U2; U3) >= 1 - 2 tau.
Part 1: random instances.  Part 2: the cancellation family (the bound is approached; the per-time
relaxation cannot exclude C*).  Part 3: steady state of the prior attempt's 6-mode codes.

Usage: python synergy_check.py [ntrials] [seed]"""
import sys, json, os
import numpy as np

N = 1.0


def cv(S, A, B):
    """Var(A | B) for index lists A (summed) and B, covariance S."""
    a = np.zeros(S.shape[0]); a[A] = 1.0
    if not B:
        return float(a @ S @ a)
    SB = S[np.ix_(B, B)]; SaB = S[:, B].T @ a
    return float(a @ S @ a - SaB @ np.linalg.solve(SB, SaB))


def cvec(S, a, B):
    """Var(a'V | V_B) for a general coefficient vector a."""
    if not B:
        return float(a @ S @ a)
    SB = S[np.ix_(B, B)]; SaB = S[:, B].T @ a
    return float(a @ S @ a - SaB @ np.linalg.solve(SB, SaB))


def mi(S, A, B, U):
    """I(U; sum_A V + Z | V_B) in nats (Z ~ N(0, N) independent)."""
    return 0.5 * np.log((N + cv(S, A, B)) / (N + cv(S, A, B + U)))


def canon_max(S, I, J):
    S11 = S[np.ix_(I, I)]; S22 = S[np.ix_(J, J)]; S12 = S[np.ix_(I, J)]
    M = np.linalg.solve(S11, S12) @ np.linalg.solve(S22, S12.T)
    return float(np.sqrt(max(np.max(np.real(np.linalg.eigvals(M))), 0.0)))


def lemma_quantities(S, d2, d3):
    """S: covariance of (X1, X2, X3, U2 (d2), U3 (d3)); returns losses, tau, corr(L2, L3), rho_max."""
    X1, X2, X3 = 0, 1, 2
    U2 = list(range(3, 3 + d2)); U3 = list(range(3 + d2, 3 + d2 + d3))
    Q = S[:3, :3]
    l2 = mi(S, [X1, X3], [X2], U2); l12 = mi(S, [X3], [X1, X2], U2)
    l3 = mi(S, [X1, X2], [X3], U3); l13 = mi(S, [X2], [X1, X3], U3)
    l23 = mi(S, [X1], [X2, X3], U2 + U3)
    rho = lambda l: np.sqrt(max(1 - np.exp(-2 * l), 0.0))
    alpha = np.linalg.solve(Q[np.ix_([0, 1], [0, 1])], Q[[0, 1], 2])[0]     # coef of X1 in E[X3|X1,X2]
    alphap = np.linalg.solve(Q[np.ix_([0, 2], [0, 2])], Q[[0, 2], 1])[0]    # coef of X1 in E[X2|X1,X3]
    sA2 = np.sqrt(N + cv(S, [X1, X3], [X2])); sB2 = np.sqrt(N + cv(S, [X3], [X1, X2]))
    sA3 = np.sqrt(N + cv(S, [X1, X2], [X3])); sB3 = np.sqrt(N + cv(S, [X2], [X1, X3]))
    e2 = (max(1, abs(alpha)) * rho(l2) * sA2 + rho(l12) * sB2) / abs(1 + alpha)
    e3 = (max(1, abs(alphap)) * rho(l3) * sA3 + rho(l13) * sB3) / abs(1 + alphap)
    e = max(e2, e3)
    V23 = Q[np.ix_([1, 2], [1, 2])]; beta = np.linalg.solve(V23, Q[[1, 2], 0])
    sC2 = N + cv(S, [X1], [X2, X3])
    K2 = (1 + abs(beta[0]) + abs(beta[1])) ** 2 / sC2 + 1 / np.min(np.linalg.eigvalsh(V23))
    r23 = rho(l23)
    tau = e ** 2 * K2 / r23 ** 2 if r23 > 0 else np.inf
    # l23-optimal functional L = c' U (conditional on X2, X3)
    U = U2 + U3; B = [X2, X3]
    SB = S[np.ix_(B, B)]
    SUU = S[np.ix_(U, U)] - S[np.ix_(U, B)] @ np.linalg.solve(SB, S[np.ix_(B, U)])
    SU1 = S[U, X1] - S[np.ix_(U, B)] @ np.linalg.solve(SB, S[B, X1])
    c = np.linalg.solve(SUU, SU1)
    c2 = np.zeros(S.shape[0]); c2[U2] = c[:d2]; c3 = np.zeros(S.shape[0]); c3[U3] = c[d2:]
    corrL = float(c2 @ S @ c3 / np.sqrt((c2 @ S @ c2) * (c3 @ S @ c3)))
    return dict(l2=l2, l12=l12, l3=l3, l13=l13, l23=l23, tau=tau, corrL=corrL,
                rho_max=canon_max(S, U2, U3), alpha=alpha, alphap=alphap)


def project_out(S, d2, d3):
    """Replace U_j by U_j - E[U_j | X_j] so that Cov(U_j, X_j) = 0."""
    n = S.shape[0]; T = np.eye(n)
    for j, U in [(1, range(3, 3 + d2)), (2, range(3 + d2, 3 + d2 + d3))]:
        for u in U:
            T[u, j] = -S[u, j] / S[j, j]
    return T @ S @ T.T


def part1(ntrials, seed):
    """Random instances built from independent latents: X = chol(Q) x, and
         U2 = c V + s A2 x + eps E2,   U3 = -c V + s A3 x + eps E3   (then Cov(U_j, X_j) removed),
    with log-uniform magnitudes, so that small losses, large l23 and near-cancellation all occur."""
    rng = np.random.default_rng(seed)
    worst = np.inf; nchecked = 0; viol = 0
    for t in range(ntrials):
        d2, d3 = (int(v) for v in rng.integers(1, 4, size=2))
        G = rng.normal(size=(3, 3)); Q = G @ G.T + 0.1 * np.eye(3)
        c, s_, eps = 10 ** rng.uniform(-1, 4), 10 ** rng.uniform(-3, 0.5), 10 ** rng.uniform(-3, 0.5)
        nl = 3 + 1 + d2 + d3                                  # latents: x (3), V, E2, E3
        T = np.zeros((3 + d2 + d3, nl))
        T[:3, :3] = np.linalg.cholesky(Q)
        T[3:3 + d2, :3] = s_ * rng.normal(size=(d2, 3)); T[3 + d2:, :3] = s_ * rng.normal(size=(d3, 3))
        T[3:3 + d2, 3] = c * rng.normal(size=d2); T[3 + d2:, 3] = -c * rng.normal(size=d3)
        T[3:3 + d2, 4:4 + d2] = eps * rng.normal(size=(d2, d2)); T[3 + d2:, 4 + d2:] = eps * rng.normal(size=(d3, d3))
        S = T @ T.T
        S = project_out(S, d2, d3)
        try:
            q = lemma_quantities(S, d2, d3)
        except np.linalg.LinAlgError:
            continue
        if q['tau'] < 0.5:
            nchecked += 1
            margin = (-1 + 2 * q['tau']) - q['corrL']       # must be >= 0
            worst = min(worst, margin)
            viol += margin < -1e-9
    print(f'Part 1: {ntrials} random instances, {nchecked} with tau < 1/2; '
          f'violations of Corr(L2,L3) <= -1 + 2 tau: {viol}; smallest margin {worst:.3e}')


def part2():
    """Cancellation family at Q = Q*(P=1): U2 = V + d, U3 = -V + d', with d, d' correlated with X1
    only through a fixed small-variance direction.  As Var(V) grows, l2, l3, l12', l13' -> 0 while
    l23 stays constant and rho_max(U2;U3) -> 1 (consistent with the lemma)."""
    a, b = 0.27957041723586951598, 0.35105723459942059327
    Q = np.array([[1, a, a], [a, 1, b], [a, b, 1]])
    print('Part 2: cancellation family at Q*(1):  Var(V)   l2      l12\'    l3      l13\'    l23     1-rho_max   tau')
    for sv in [1e0, 1e2, 1e4, 1e6, 1e8]:
        # variables: X1, X2, X3, V, D (D independent of X2, X3 given X1 up to projection), E (noise)
        # U2 = V + D/2, U3 = -V + D/2  with D = 0.3 * X1-innovation + 0.1 * E
        n = 6
        S0 = np.zeros((n, n)); S0[:3, :3] = Q; S0[3, 3] = sv; S0[4, 4] = 1.0
        # build (X, U2, U3) linearly from (X, V, E)
        L = np.zeros((5, n))
        L[0, 0] = L[1, 1] = L[2, 2] = 1
        # X1 innovation given X2, X3
        beta = np.linalg.solve(Q[1:, 1:], Q[1:, 0])
        inn = np.array([1, -beta[0], -beta[1], 0, 0, 0])
        Dv = 0.3 * inn + 0.1 * np.eye(n)[4]
        L[3] = np.eye(n)[3] + Dv / 2
        L[4] = -np.eye(n)[3] + Dv / 2
        S = L @ S0 @ L.T
        S = project_out(S, 1, 1)
        q = lemma_quantities(S, 1, 1)
        print(f'        {sv:8.0e}  {q["l2"]:.2e} {q["l12"]:.2e} {q["l3"]:.2e} {q["l13"]:.2e} {q["l23"]:.4f}  '
              f'{1 - q["rho_max"]:.2e}  {q["tau"]:.2e}')


def part3():
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, '..', 'k3-kramer-vs-db', 'data', 'refine.jsonl')
    rows = [json.loads(l) for l in open(path)]
    print('Part 3: steady state of the best 6-mode codes (prior attempt, P = 1), per-real-use bits')
    owner = np.array([0, 0, 1, 1, 2, 2])
    for d in rows:
        if d['P'] != 1.0 or d['w'] not in ([1.0, 1.1, 1.1], [1.0, 1.5, 1.5], [1.0, 2.0, 2.0]):
            continue
        x = np.array(d['x']); nm = 6
        lam = (1 + np.exp(x[:nm])) * np.exp(1j * np.concatenate([[0.0], x[nm:2 * nm - 1]]))
        qsplit = 1.0 / (1 + np.exp(-np.clip(x[2 * nm - 1:], -50, 50)))
        Mm = 1 / (np.conj(lam)[:, None] * lam[None, :] - 1)
        Kc = np.linalg.inv(Mm); Kc = (Kc + Kc.conj().T) / 2
        E = np.zeros((6, 3)); E[np.arange(6), owner] = 1
        # joint covariance of (X1, X2, X3, eta_1..eta_6) (complex circular)
        T = np.vstack([E.T, np.eye(6)])
        S = T @ Kc @ T.conj().T
        def cvc(A, B):
            a = np.zeros(9, complex); a[A] = 1
            if not B:
                return float(np.real(a.conj() @ S @ a))
            SB = S[np.ix_(B, B)]; SaB = S[np.ix_(B, list(range(9)))] @ a
            return float(np.real(a.conj() @ S @ a - SaB.conj() @ np.linalg.pinv(SB, rcond=1e-12, hermitian=True) @ SaB))
        modes = {j: [3 + p for p in range(6) if owner[p] == j] for j in range(3)}
        loss = {}
        for Tset in [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2)]:
            Sset = [j for j in range(3) if j not in Tset]
            Bx = list(Tset); Bm = Bx + sum((modes[j] for j in Tset), [])
            loss[Tset] = 0.5 * np.log2((N + cvc(Sset, Bx)) / (N + cvc(Sset, Bm)))
        # canonical correlation between the posteriors of users 2 and 3 (their modes)
        I2, I3 = modes[1], modes[2]
        S22 = S[np.ix_(I2, I2)]; S33 = S[np.ix_(I3, I3)]; S23 = S[np.ix_(I2, I3)]
        Mc = np.linalg.pinv(S22, rcond=1e-12, hermitian=True) @ S23 @ np.linalg.pinv(S33, rcond=1e-12, hermitian=True) @ S23.conj().T
        rmax = float(np.sqrt(np.max(np.real(np.linalg.eigvals(Mc)))))
        Q = np.real(Kc_x := E.T @ Kc @ E)
        print(f"   w = {d['w']}: value {d['inner']:.7f}, R = {np.round(d['R'], 6).tolist()}, max split frac {qsplit.max():.1e}")
        print(f"      Q12 = Q13 = {Q[0, 1]:.5f}, Q23 = {Q[1, 2]:.5f}  (Q*: 0.27957, 0.35106);  max |Im K_x| = {np.abs(np.imag(Kc_x)).max():.1e}")
        print('      losses l_T (T = conditioned group):', {''.join(str(j + 1) for j in k): round(v, 5) for k, v in loss.items()})
        print(f'      canonical correlation rho_max(W2; W3 | past) = {rmax:.5f}')


if __name__ == '__main__':
    ntr = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    part1(ntr, seed)
    part2()
    part3()
