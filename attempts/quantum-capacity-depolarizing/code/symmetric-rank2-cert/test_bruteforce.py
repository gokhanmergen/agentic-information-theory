"""Cross-check paulicoh.coh_info (Schur-Weyl block formula) against explicit 2^n x 2^n density matrices, n = 1..6,
for the depolarizing channel and two other Pauli channels, plus a finite-difference gradient check.
usage: OMP_NUM_THREADS=2 python3 test_bruteforce.py"""
import numpy as np, itertools
from math import comb
from paulicoh import build_L, coh_info, total_trace, depol_weights

I2 = np.eye(2); X = np.array([[0, 1], [1, 0]], complex); Y = np.array([[0, -1j], [1j, 0]]); Z = np.diag([1., -1]).astype(complex)


def dicke_vec(n, s):
    v = np.zeros(2 ** n)
    for w in itertools.combinations(range(n), s):
        v[sum(1 << (n - 1 - q) for q in w)] = 1
    return v / np.sqrt(comb(n, s))


def apply_channel_all(rho, n, w):
    K = [np.sqrt(w[0]) * I2, np.sqrt(w[1]) * X, np.sqrt(w[2]) * Y, np.sqrt(w[3]) * Z]
    d = rho.shape[0] // 2 ** n
    for q in range(n):
        out = np.zeros_like(rho)
        for k in K:
            op = np.kron(np.eye(d), np.kron(np.eye(2 ** q), np.kron(k, np.eye(2 ** (n - q - 1)))))
            out += op @ rho @ op.conj().T
        rho = out
    return rho


def S(r):
    w = np.linalg.eigvalsh((r + r.conj().T) / 2); w = w[w > 1e-15]; return -np.sum(w * np.log2(w))


def brute(n, w, psi):
    D = np.array([dicke_vec(n, s) for s in range(n + 1)]).T
    Psi = np.kron([1, 0], D @ psi[0]) + np.kron([0, 1], D @ psi[1])
    rhoRB = apply_channel_all(np.outer(Psi, Psi.conj()), n, w)
    rhoB = rhoRB[:2 ** n, :2 ** n] + rhoRB[2 ** n:, 2 ** n:]
    return S(rhoB) - S(rhoRB)


if __name__ == '__main__':
    rng = np.random.default_rng(1)
    worst = 0
    chans = [('depol 0.05', depol_weights(0.05)), ('depol 0.1949', depol_weights(0.1949)), ('depol 0.3', depol_weights(0.3)),
             ('2-Pauli 0.23', (0.77, 0.115, 0.0, 0.115)), ('generic', (0.7, 0.05, 0.15, 0.1))]
    for n in [1, 2, 3, 4, 5, 6]:
        for name, w in chans:
            psi = rng.normal(size=(2, n + 1)) + 1j * rng.normal(size=(2, n + 1)); psi /= np.linalg.norm(psi)
            bf = brute(n, w, psi); Ls = build_L(n, w); ic = coh_info(Ls, psi)
            worst = max(worst, abs(bf - ic))
            print(f'n={n} {name:13s} brute={bf:+.12f} schur={ic:+.12f} diff={abs(bf-ic):.1e} trace={total_trace(Ls, psi):.12f}')
    print('max |diff| =', worst)
    n = 5; Ls = build_L(n, 0.19)
    psi = rng.normal(size=(2, n + 1)) + 1j * rng.normal(size=(2, n + 1)); psi /= np.linalg.norm(psi)
    f0, g = coh_info(Ls, psi, grad=True)
    h = 1e-6; E = np.zeros_like(psi); E[1, 3] = 1
    fr = (coh_info(Ls, psi + h * E) - coh_info(Ls, psi - h * E)) / (2 * h)
    fi = (coh_info(Ls, psi + 1j * h * E) - coh_info(Ls, psi - 1j * h * E)) / (2 * h)
    print('grad check (fd vs analytic):', fr, 2 * g[1, 3].real, fi, 2 * g[1, 3].imag)
