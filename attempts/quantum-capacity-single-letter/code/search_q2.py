"""Search qubit->qubit channels N for two-letter superadditivity Q1(N (x) N) > 2 Q1(N).
Family: N = D_p o C, C a random qubit channel (Haar isometry 2 -> 2r), D_p depolarizing; p is
scanned upward towards the zero-Q1 region where degenerate codes help most."""
import sys, numpy as np
sys.path.insert(0, "../../superactivation-qubit-channels/code")
from fastopt import maximise

I2 = np.eye(2); X = np.array([[0, 1], [1, 0]]); Y = np.array([[0, -1j], [1j, 0]]); Z = np.diag([1, -1])
def rand_channel(r, rng):
    A = rng.normal(size=(2 * r, 2)) + 1j * rng.normal(size=(2 * r, 2))
    Q, _ = np.linalg.qr(A)
    return [Q[2 * k:2 * k + 2, :] for k in range(r)]
def minimal_kraus(K):
    """Kraus set of minimal size (Choi rank) for the same channel."""
    d = K[0].shape[1]
    vecs = [k.reshape(-1) for k in K]          # vec(K) in row-major
    J = sum(np.outer(v, v.conj()) for v in vecs)
    w, V = np.linalg.eigh(J)
    return [np.sqrt(wi) * V[:, i].reshape(K[0].shape) for i, wi in enumerate(w) if wi > 1e-12]
def compose_dep(K, p):
    return minimal_kraus([np.sqrt(w) * P @ k for w, P in ((1 - p, I2), (p / 3, X), (p / 3, Y), (p / 3, Z)) for k in K])
def tensor(K):
    return [np.kron(a, b) for a in K for b in K]
def rstarts(d, n, rng):
    return [rng.normal(size=2 * d * d) for _ in range(n)]
def q1(K, rng, n=12):
    return maximise(np.array(K), 2, rstarts(2, n, rng))
def q2(K, rho1, rng, n=12):
    starts = [np.kron(rho1, rho1)] + rstarts(4, n, rng)
    # degenerate-code style starts: projector on span{|00>,|11>} and Bell-like
    for v in (np.array([1, 0, 0, 1]) / np.sqrt(2), np.array([0, 1, 1, 0]) / np.sqrt(2)):
        P = np.outer(v, v.conj()); starts.append(0.7 * P + 0.3 * np.eye(4) / 4)
    starts.append(np.diag([.5, 0, 0, .5]).astype(complex) + 1e-3 * np.eye(4))
    return maximise(np.array(tensor(K)), 4, starts)

if __name__ == "__main__":
    seed0, ntrial = int(sys.argv[1]), int(sys.argv[2])
    best = []
    for t in range(ntrial):
        rng = np.random.default_rng(seed0 + t)
        r = rng.choice([1, 2, 3])
        C = rand_channel(r, rng)
        for p in np.linspace(0.0, 0.3, 13):
            K = compose_dep(C, p)
            v1, rho1 = q1(K, rng)
            if v1 < -0.05: break
            v2, rho2 = q2(K, rho1, rng)
            gap = v2 - 2 * max(v1, 0)
            if gap > 1e-4:
                print(f"seed {seed0+t} r={r} p={p:.3f}: Q1={v1:.6f} Q2={v2:.6f} gap={gap:.6f}", flush=True)
                best.append((gap, seed0 + t, r, p))
    best.sort(reverse=True)
    print("TOP", best[:5])
