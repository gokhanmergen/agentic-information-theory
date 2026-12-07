"""Numerical replay of the box / radius-1/3 entanglement-breaking criterion
(attempt 2026-12-07-claude-opus-5-5-eb-radius-one-third.md).

For random channels N : M_d -> M_2 (Haar-random Stinespring isometries, d in 2..6,
Kraus rank k in ceil(d/2)..2d), we
  1. compute the adjoint Pauli observables A_j = N^dag(sigma_j);
  2. compute the output radius about a centre c (c = Bloch vector of N(I/d)):
        r_c = max_{unit n} lambda_max(n.(A - c I))   (sphere grid + local refinement);
  3. post-compose with an output depolariser and a shift so that |c| + 3 r_c <= 1
     (this keeps the channel CPTP: we mix with the replacement channel);
  4. build the explicit measure-and-prepare decomposition of the box criterion
     (frame = standard Pauli frame) and check that it reproduces the Choi matrix,
     that all effects are PSD and sum to I, and that all prepared Bloch vectors
     lie in the unit ball.
What this establishes: the algebra of Claims 1-2 on ~500 random instances.
What it does not establish: anything about additivity beyond Shor's theorem.
Run: python3 verify_eb_box_criterion.py   (numpy only, seed 20261207)
"""
import numpy as np

rng = np.random.default_rng(20261207)
SX = np.array([[0, 1], [1, 0]], complex)
SY = np.array([[0, -1j], [1j, 0]], complex)
SZ = np.array([[1, 0], [0, -1]], complex)
PAULI = [SX, SY, SZ]


def random_channel(d, k):
    G = rng.normal(size=(2 * k, d)) + 1j * rng.normal(size=(2 * k, d))
    V, _ = np.linalg.qr(G)  # isometry C^d -> C^2 (x) C^k
    V = V.reshape(2, k, d)
    return [V[:, a, :] for a in range(k)]  # Kraus ops 2 x d


def adj(kraus, X):
    return sum(K.conj().T @ X @ K for K in kraus)


def choi(apply, d):
    J = np.zeros((2 * d, 2 * d), complex)
    for i in range(d):
        for j in range(d):
            E = np.zeros((d, d), complex); E[i, j] = 1
            J += np.kron(E, apply(E))
    return J


def radius(A, c):
    best = 0.0
    th = np.linspace(0, np.pi, 61); ph = np.linspace(0, 2 * np.pi, 121)
    for t in th:
        for p in ph:
            n = np.array([np.sin(t) * np.cos(p), np.sin(t) * np.sin(p), np.cos(t)])
            M = sum(n[j] * (A[j] - c[j] * np.eye(A[0].shape[0])) for j in range(3))
            best = max(best, np.linalg.eigvalsh(M)[-1])
    return best * (1 + 2e-3)  # grid slack: outward rounding for the test


worst = 0.0
for trial in range(500):
    d = int(rng.integers(2, 7)); k = int(rng.integers((d + 1) // 2, 2 * d + 1))
    kr = random_channel(d, k)
    A = [adj(kr, P) for P in PAULI]
    c0 = np.array([np.trace(A[j]).real / d for j in range(3)])
    r0 = radius(A, c0)
    # shrink: a -> lam * a  (output depolariser, CPTP for lam in [0,1])
    lam = min(1.0, 1.0 / (np.linalg.norm(c0) + 3 * r0))
    A = [lam * X for X in A]; c = lam * c0; r = lam * r0
    assert np.linalg.norm(c) + 3 * r <= 1 + 1e-12
    I = np.eye(d)
    w = [np.abs(np.linalg.eigvalsh(A[j] - c[j] * I)).max() for j in range(3)]
    t = [np.sqrt(1 - c @ c + c[j] ** 2) - abs(c[j]) for j in range(3)]
    ratio = [w[j] / t[j] for j in range(3)]
    assert sum(ratio) <= 1 + 1e-9, sum(ratio)
    p = [ratio[j] + (1 - sum(ratio)) / 3 for j in range(3)]
    effects, vecs = [], []
    for j in range(3):
        if w[j] < 1e-14:
            continue
        B = (A[j] - c[j] * I) / w[j]
        e = np.zeros(3); e[j] = 1
        for s in (1, -1):
            effects.append(p[j] * (I + s * B) / 2)
            vecs.append(c + s * (w[j] / p[j]) * e)
    leftover = I - sum(effects)
    effects.append(leftover); vecs.append(c)
    for E in effects:
        assert np.linalg.eigvalsh(E)[0] > -1e-10
    for v in vecs:
        assert np.linalg.norm(v) <= 1 + 1e-9
    def N_eff(X):
        a = [np.trace(X @ Aj) for Aj in A]
        return 0.5 * (np.trace(X) * np.eye(2) + sum(a[j] * PAULI[j] for j in range(3)))
    def N_mp(X):
        out = np.zeros((2, 2), complex)
        for E, v in zip(effects, vecs):
            out += np.trace(X @ E) * 0.5 * (np.eye(2) + sum(v[j] * PAULI[j] for j in range(3)))
        return out
    err = np.abs(choi(N_eff, d) - choi(N_mp, d)).max()
    worst = max(worst, err)
    assert err < 1e-10
print(f"500 random channels: box decomposition valid, max Choi error {worst:.2e}")

# Sharpness of the isotropic constant 1/3: qubit depolariser D_t has R = t and is
# entanglement breaking iff t <= 1/3 (its Choi matrix has eigenvalue (1-3t)/4 after
# partial transpose).
for t in (1 / 3, 1 / 3 + 1e-3, 0.5):
    J = choi(lambda X: t * X + (1 - t) * np.trace(X) * np.eye(2) / 2, 2)
    JT = J.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)
    print(f"t={t:.4f}: min eig of partial transpose = {np.linalg.eigvalsh(JT)[0]:+.4e}")
