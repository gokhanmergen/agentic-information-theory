#!/usr/bin/env python3
"""
Float sanity check of the identity behind Claim 5 (pure-branch additivity) of the attempt file:
for a product of two BCs (X1 -> Y1,Z1 and X2 -> Y2,Z2, independent noise) and ANY joint P_{X1X2},
    H(Y1Y2) - H(Z1Z2) = E_{Z2}[ H_{P(X1|Z2)}(Y1) - H_{P(X1|Z2)}(Z1) ]
                      + E_{Y1}[ H_{P(X2|Y1)}(Y2) - H_{P(X2|Y1)}(Z2) ].
Checked on random channels (input sizes 2..3, output sizes 2..4) and random joint inputs.
usage: python branch_identity_check.py <ntrials> <seed>
"""
import sys
import numpy as np


def H(p):
    p = np.asarray(p, float).ravel()
    p = p[p > 0]
    return float(-(p * np.log2(p)).sum())


def main(n, seed):
    rng = np.random.default_rng(seed)
    worst = 0.0
    for _ in range(n):
        x1, x2 = rng.integers(2, 4, size=2)
        ky1, kz1, ky2, kz2 = rng.integers(2, 5, size=4)
        TY1, TZ1 = rng.dirichlet(np.ones(ky1), x1), rng.dirichlet(np.ones(kz1), x1)
        TY2, TZ2 = rng.dirichlet(np.ones(ky2), x2), rng.dirichlet(np.ones(kz2), x2)
        P = rng.dirichlet(np.full(x1 * x2, 0.5)).reshape(x1, x2)
        lhs = H(np.einsum('ab,ay,bw->yw', P, TY1, TY2)) - H(np.einsum('ab,az,bw->zw', P, TZ1, TZ2))
        rhs = 0.0
        PX1Z2 = np.einsum('ab,bz->az', P, TZ2)               # joint of X1 and Z2
        for z in range(kz2):
            pz = PX1Z2[:, z].sum()
            if pz > 0:
                c = PX1Z2[:, z] / pz
                rhs += pz * (H(c @ TY1) - H(c @ TZ1))
        PX2Y1 = np.einsum('ab,ay->by', P, TY1)               # joint of X2 and Y1
        for y in range(ky1):
            py = PX2Y1[:, y].sum()
            if py > 0:
                c = PX2Y1[:, y] / py
                rhs += py * (H(c @ TY2) - H(c @ TZ2))
        worst = max(worst, abs(lhs - rhs))
    print(f"{n} random trials (seed {seed}): max |LHS - RHS| = {worst:.3e}")


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]))
