"""Sanity check (not a proof) of the 2026-12-11 golden-ceiling argument.

The proof is in lean/InfoTheory/PaperProofs/MacSwitchCgpGolden.lean. This script samples the
five-parameter relaxed slice functional and each piece of the proof's case split. It
confirms numerically that every sampled value lies below the bound the proof gives.
All quantities are in bits.

Usage: python3 cgp_golden_ceiling_check.py [N=2000000] [seed=0]
"""
import sys
import numpy as np

N = int(sys.argv[1]) if len(sys.argv) > 1 else 2_000_000
seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
rng = np.random.default_rng(seed)
LOGPHI = np.log2((1 + 5 ** 0.5) / 2)


def eta(x):
    x = np.asarray(x, float)
    out = np.zeros_like(x)
    m = x > 0
    out[m] = -x[m] * np.log2(x[m])
    return out


def K(x, y):
    return eta(x) + eta(y) - eta(x + y)


def A(x, y):  # x log2((x+y)/x) = x log2(x+y) + eta(x)
    return _xlog(x, x + y) + eta(x)


def _xlog(x, s):  # x*log2(s) with 0*log 0 = 0
    out = np.zeros_like(s)
    m = (x > 0) & (s > 0)
    out[m] = x[m] * np.log2(s[m])
    return out


def h(x):
    return eta(x) + eta(1 - x)


# Mix interior and near-boundary samples: Beta(0.3) piles mass near 0 and 1.
def u(n):
    return np.where(rng.random(n) < 0.5, rng.random(n), rng.beta(0.3, 0.3, n))


sig, al, be, ga, de = (u(N) for _ in range(5))
p0, p1 = (1 - sig) * (1 - al), (1 - sig) * al
q0, q1 = sig * (1 - de), sig * de
D = 0.5 * (h(p1 + q1) - h(sig))
phi_relax = K(p0 * (1 - be), q0 * (1 - ga)) + K(p1 * be, q1 * ga) + D
print(f"max relaxed slice functional : {phi_relax.max():.12f}  (log2 phi = {LOGPHI:.12f})")

# corner pieces of the proof
A00 = K(p0, q0) + D
A11 = K(p1, q1) + D
B01 = A(p0, q0) + A(q1, p1) + D
B10 = A(p1, q1) + A(q0, p0) + D
print(f"max piece A (y=y')           : {max(A00.max(), A11.max()):.12f}  <= log2 phi")
bB = (1 / 8) / np.log(2) + 0.5  # 1/8 nat + (log 2)/2 nat, in bits
print(f"max piece B (y!=y')          : {max(B01.max(), B10.max()):.12f}  <= {bB:.6f}")
# variational bound: relaxed functional <= max over the four corners
corner = np.maximum.reduce([A00, A11, B01, B10])
print(f"min(corner - relaxed)        : {(corner - phi_relax).min():.3e}  (>= 0 up to rounding)")
assert phi_relax.max() <= LOGPHI + 1e-12
assert (corner - phi_relax).min() >= -1e-12
assert max(B01.max(), B10.max()) <= bB + 1e-12
