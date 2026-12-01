"""Reproducible numerical exploration of small-width layered general DAGs
at delta = 1/6 and delta = 0.17 (Markov chain spectral radius test).

Run with /opt/homebrew/bin/python3.
"""

import numpy as np


def build_transition_matrix(gates, delta, W):
    """Exact 2^W x 2^W Markov transition matrix for one layer of W 3-input
    delta-noisy Boolean gates.
    """
    N = 1 << W
    M = np.ones((N, N), dtype=float)
    xs = np.arange(N)
    ys = np.arange(N)[:, None]
    for out_bit, (i, j, k, tt) in enumerate(gates):
        in_idx = ((xs >> i) & 1) | (((xs >> j) & 1) << 1) | (((xs >> k) & 1) << 2)
        clean = (tt >> in_idx) & 1
        y_bit = (ys >> out_bit) & 1
        M *= np.where(y_bit == clean[None, :], 1.0 - delta, delta)
    return M


def main():
    rng = np.random.default_rng(42)
    MAJ3 = 0b11101000  # 232: majority of 3 bits
    W = 5
    N = 1 << W

    for delta in [1.0 / 6.0, 0.17]:
        gates_maj = [(i % W, (i + 1) % W, (i + 2) % W, MAJ3) for i in range(W)]
        M_maj = build_transition_matrix(gates_maj, delta, W)
        eigs_maj = np.sort(np.abs(np.linalg.eigvals(M_maj)))[::-1]

        d0 = np.zeros(N)
        d0[0] = 1.0
        d1 = np.zeros(N)
        d1[N - 1] = 1.0
        tv1 = 0.5 * np.sum(np.abs(M_maj @ d0 - M_maj @ d1))
        tv2 = 0.5 * np.sum(np.abs(M_maj @ (M_maj @ d0) - M_maj @ (M_maj @ d1)))
        print(f"delta={delta:.6f}, W={W}: cyclic MAJ3 |lam2|={eigs_maj[1]:.6f}, TV(1)={tv1:.6f}, TV(2)={tv2:.6f}")

        best_rand = 0.0
        for _ in range(400):
            gates = []
            for _ in range(W):
                ins = rng.choice(W, size=3, replace=False)
                tt = int(rng.integers(0, 256))
                gates.append((int(ins[0]), int(ins[1]), int(ins[2]), tt))
            M = build_transition_matrix(gates, delta, W)
            lam2 = float(np.sort(np.abs(np.linalg.eigvals(M)))[-2])
            if lam2 > best_rand:
                best_rand = lam2
        print(f"  Best over 400 random 3-input gate layers: |lam2|={best_rand:.6f}")

        best_maj = 0.0
        for _ in range(100):
            gates = []
            for _ in range(W):
                ins = rng.choice(W, size=3, replace=False)
                gates.append((int(ins[0]), int(ins[1]), int(ins[2]), MAJ3))
            M = build_transition_matrix(gates, delta, W)
            lam2 = float(np.sort(np.abs(np.linalg.eigvals(M)))[-2])
            if lam2 > best_maj:
                best_maj = lam2
        print(f"  Best over 100 random MAJ3 wirings:        |lam2|={best_maj:.6f}")


if __name__ == "__main__":
    main()
