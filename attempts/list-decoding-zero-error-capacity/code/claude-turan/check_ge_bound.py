"""Numerical sanity check of Claim 2 (graph-entropy / posterior-resampling bound for k = 3).

For a trifferent code C (X ~ Unif(C)) and a memoryless ternary channel W, computes exactly
(floating point, all outputs u in [3]^n enumerated):
  LHS  = log2|C|
  RHS  = 1 + sum_i I(X_i;U_i) + sum_i E_U g(q_{U,i}),    g(q) = H(q) - sum_a q_a h(q_a)
  SL_i = I(X_i;U_i) + E_{U_i} g(q_{U_i})                 (single-letter version; Lemma A says
                                                           SL_i >= H(p_i) - 1)
and checks LHS <= RHS and sum_i SL_i >= sum_i H(p_i) - n.
Channels: symmetric W_rho (keep w.p. 1-rho, else uniform other symbol) and the
'3/2-channel' E (output uniform among the two symbols != input), which gives g = 0.

usage: python check_ge_bound.py CODEFILE [...]
Evidence only (floating point); Claim 2 itself is proved in the attempt file.
"""
import sys, itertools
import numpy as np


def H(q):
    q = q[q > 1e-300]
    return float(-(q * np.log2(q)).sum())


def h(t):
    return 0.0 if t <= 0 or t >= 1 else float(-(t * np.log2(t) + (1 - t) * np.log2(1 - t)))


def g(q):
    return H(q) - sum(qa * h(qa) for qa in q)


def chan(kind, rho=None):
    if kind == "E":
        return np.array([[0, .5, .5], [.5, 0, .5], [.5, .5, 0]])
    return np.array([[1 - rho if a == b else rho / 2 for b in range(3)] for a in range(3)])


def analyse(C, W):
    M, n = C.shape
    U = np.array(list(itertools.product(range(3), repeat=n)))  # all outputs
    # likelihood L[u, x] = prod_i W[x_i, u_i]
    L = np.ones((len(U), M))
    for i in range(n):
        L *= W[C[:, i]][:, U[:, i]].T
    PU = L.sum(1) / M
    keep = PU > 0
    U, L, PU = U[keep], L[keep], PU[keep]
    post = L / L.sum(1, keepdims=True)  # P(x|u)
    HXgU = float(-(PU[:, None] * np.where(post > 0, post * np.log2(np.where(post > 0, post, 1)), 0)).sum())
    RHS = 1.0; SL = 0.0; Hp = 0.0
    for i in range(n):
        p = np.bincount(C[:, i], minlength=3) / M
        Hp += H(p)
        # full posterior of X_i given U
        qi = np.stack([post[:, C[:, i] == a].sum(1) for a in range(3)], 1)
        Eg_full = float((PU * np.array([g(q) for q in qi])).sum())
        # single-letter
        pu = p @ W
        I_i = H(pu) - sum(p[a] * H(W[a]) for a in range(3))
        Eg_sl = sum(pu[v] * g(p * W[:, v] / pu[v]) for v in range(3) if pu[v] > 0)
        RHS += I_i + Eg_full
        SL += I_i + Eg_sl
    return np.log2(M), HXgU, RHS, SL, Hp - n, n * np.log2(1.5)


def load(path):
    ws = [w for line in open(path) for w in line.split('#', 1)[0].split()]
    return np.array([[int(c) for c in w] for w in ws])


def main():
    tet = np.array([[(a * x + b * y) % 3 for x, y in zip((1, 1, 1, 0), (0, 1, 2, 1))] for a in range(3) for b in range(3)])
    codes = [("tetracode", tet)] + [(p.split('/')[-1], load(p)) for p in sys.argv[1:]]
    for name, C in codes:
        for kind, rho in (("E", None), ("W", 0.1), ("W", 0.3), ("W", 0.5), ("W", 2 / 3)):
            LHS, HXgU, RHS, SL, Hpm, eli = analyse(C, chan(kind, rho))
            tag = "3/2-chan" if kind == "E" else f"W_rho={rho:.3f}"
            ok = LHS <= RHS + 1e-9 and SL >= Hpm - 1e-9
            print(f"{name:12s} n={C.shape[1]:2d} M={C.shape[0]:3d} {tag:12s} log2M={LHS:7.4f} RHS={RHS:8.4f} "
                  f"single-letter sum={SL:8.4f} sum H(p_i)-n={Hpm:7.4f} n*log2(3/2)={eli:7.4f} {'OK' if ok else 'FAIL'}")


if __name__ == "__main__":
    main()
