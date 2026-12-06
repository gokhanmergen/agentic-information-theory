"""Exhaustive 3-letter Ahlswede-Han search over ALL deterministic description pairs.

U = f(X^3), V = g(Y^3) with f, g arbitrary set partitions of {0,1}^3 (Bell(8) = 4140
each, 17,139,600 ordered pairs).  Objective per letter:
    S_3(f,g) = (1/3) [ 2 H(Z^3,U,V) - H(U,V) ].
Prints the best pair and compares with min(SW, KM, KW_2, KW_3).
Usage: python3 det3_exhaustive.py [--random N]
Floating point; not interval certified.
"""
import sys
import numpy as np

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from km_bounds import basic, kw_m  # noqa: E402
from linear_ah_search import joint_pmf, SOURCES  # noqa: E402

M = 3
N = 1 << M


def set_partitions(n):
    """Restricted growth strings of length n."""
    out = []

    def rec(prefix, mx):
        if len(prefix) == n:
            out.append(tuple(prefix))
            return
        for c in range(mx + 2):
            rec(prefix + [c], max(mx, c))
    rec([0], 0)
    return np.array(out, dtype=np.int64)


PARTS = set_partitions(N)          # (4140, 8) labels in 0..7
X = np.repeat(np.arange(N), N)
Y = np.tile(np.arange(N), N)
Z = X ^ Y


def plogp_rows(W):
    with np.errstate(divide="ignore", invalid="ignore"):
        return -np.where(W > 0, W * np.log2(np.where(W > 0, W, 1)), 0.0).sum(axis=1)


def best_pair(T):
    p = joint_pmf(T, M).ravel()                 # (64,)
    G = PARTS[:, Y]                              # (P, 64) labels of V
    nP = len(PARTS)
    best = (np.inf, None)
    rows = np.arange(nP)[:, None]
    for i in range(nP):
        u = PARTS[i][X]                          # (64,)
        kuv = u[None, :] * N + G                 # (P, 64) in [0, 64)
        Wuv = np.zeros((nP, N * N))
        np.add.at(Wuv, (np.broadcast_to(rows, kuv.shape), kuv), p[None, :])
        kz = kuv * N + Z[None, :]
        Wz = np.zeros((nP, N * N * N))
        np.add.at(Wz, (np.broadcast_to(rows, kz.shape), kz), p[None, :])
        s = (2 * plogp_rows(Wz) - plogp_rows(Wuv)) / M
        j = int(np.argmin(s))
        if s[j] < best[0] - 1e-13:
            best = (float(s[j]), (i, j))
    return best


def fmt(part):
    groups = {}
    for x, c in enumerate(part):
        groups.setdefault(c, []).append(format(x, "03b")[::-1])
    return "{" + " | ".join(",".join(g) for g in groups.values()) + "}"


def report(name, T):
    b = basic(T)
    kw2, kw3 = kw_m(T, 2), kw_m(T, 3)
    ref = min(b["SW"], b["KM"], kw2, kw3)
    s, (i, j) = best_pair(T)
    print(f"{name}: SW={b['SW']:.7f} KM={b['KM']:.7f} KW2={kw2:.7f} KW3={kw3:.7f}")
    print(f"   best deterministic 3-letter AH = {s:.7f}  (best - min(SW,KM,KW2,KW3) = {s - ref:+.2e})")
    print(f"   f = {fmt(PARTS[i])}\n   g = {fmt(PARTS[j])}")
    return s - ref


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] == "--random":
        rng = np.random.default_rng(7)
        worst = 0.0
        for k in range(int(sys.argv[2])):
            while True:  # keep only sources outside the Csiszar-Korner SW-optimal region
                t = rng.dirichlet([1, 1, 1, 1])
                if (t[0]-t[2])*(t[1]-t[3]) < 0 and (t[0]-t[1])*(t[2]-t[3]) < 0:
                    break
            d = report(f"rand{k} t={np.round(t, 4)}", [[t[0], t[1]], [t[2], t[3]]])
            worst = min(worst, d)
        print("most negative (best - known) over random sources:", worst)
    else:
        for name, T in SOURCES.items():
            report(name, T)
