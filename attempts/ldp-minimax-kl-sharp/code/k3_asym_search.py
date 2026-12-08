"""k = 3: search over ALL (not necessarily permutation-invariant) staircase channels for one
whose fixed-privacy boundary constant C(Q) beats k-ary randomized response.

Staircase channel at k=3 (uninformative subsets dropped): outputs S in {0},{1},{2},{01},{02},{12},
Q(S|x) = mu_S * E^{[x in S]}.  Row-stochasticity forces  mu_x + sum_{P pair, P contains x} mu_P = c
for every x; we fix c = 1 (then rescale) and parametrise by the three pair weights
b = (b01, b02, b12) >= 0 with b01+b02 <= 1, b01+b12 <= 1, b02+b12 <= 1.  b = 0 is RR, b = 1/2 is SS_2.

C(Q) = max( vertex values V(Sigma_j), edge values V1 * sup_p sqrt(Sigma_cc(p)) ),
Sigma = (M(p)^{-1})_{ZZ}, M(p) = sum_S Q_S Q_S^T / (Q_S . p)   [2026-12-02 codex-scheduled, Claim 1].
Screening uses the product-prior lower bound  V(A^{-1}) >= V1 * sum_i A_ii^{-1/2}  (hypothesis file,
2026-12-06 section "Pairwise Fisher information"), valid for every channel.
Usage: python3 k3_asym_search.py E nrand seed
"""
import sys, json, itertools
import numpy as np
from vgeneral import solve_general

V1 = 0.3789746
SUBS = [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2)]


def channel(b, E):
    b01, b02, b12 = b
    a = [1 - b01 - b02, 1 - b01 - b12, 1 - b02 - b12]
    mu = np.array(a + [b01, b02, b12])
    Q = np.array([[mu[i] * (E if x in S else 1.0) for x in range(3)] for i, S in enumerate(SUBS)])
    Q = Q / Q.sum(axis=0)[None, :]          # all columns have the same sum by construction
    return Q[mu > 1e-15]


def Mmat(Q, p):
    q = Q @ p
    return (Q / q[:, None]).T @ Q


def vertex_sigma(Q, j):
    Mi = np.linalg.inv(Mmat(Q, np.eye(3)[j]))
    Z = [i for i in range(3) if i != j]
    return Mi[np.ix_(Z, Z)]


def edge_value(Q, c, ngrid=400):
    a, b = [i for i in range(3) if i != c]
    best = 0.0
    for t in (np.arange(1, ngrid) / ngrid):
        p = np.zeros(3); p[a] = t; p[b] = 1 - t
        best = max(best, np.linalg.inv(Mmat(Q, p))[c, c])
    return V1 * np.sqrt(best)


def lower_screen(Q):
    lb = 0.0
    for j in range(3):
        A = np.linalg.inv(vertex_sigma(Q, j))
        lb = max(lb, V1 * np.sum(np.diag(A) ** -0.5))
    return lb


def C_value(Q, G=20):
    vals = []
    for j in range(3):
        B, R, _ = solve_general(vertex_sigma(Q, j), G=G, rounds=25, outer=4, cstep=0.25)
        vals.append(B)
    edges = [edge_value(Q, c) for c in range(3)]
    return max(vals + edges), vals, edges


if __name__ == "__main__":
    E = float(sys.argv[1]); nrand = int(sys.argv[2]); seed = int(sys.argv[3])
    rng = np.random.default_rng(seed)
    Crr, vrr, err = C_value(channel((0, 0, 0), E))
    print("E=%g  C(RR)=%.7f vertices=%s edges=%s" % (E, Crr, np.round(vrr, 7), np.round(err, 6)), flush=True)
    recs = []
    # random asymmetric designs; scale of perturbation log-uniform
    cands = []
    for _ in range(nrand):
        s = np.exp(rng.uniform(np.log(1e-3), np.log(0.5)))
        b = rng.dirichlet(np.ones(3) * rng.choice([0.2, 1.0, 5.0])) * s * 3
        if max(b[0] + b[1], b[0] + b[2], b[1] + b[2]) <= 1:
            cands.append(b)
    # structured families: single pair query mixed with RR, two pairs
    for s in [0.02, 0.05, 0.1, 0.2, 0.3, 0.5]:
        cands += [np.array([0, 0, s]), np.array([s, s, 0]), np.array([0, 0.5 * s, s])]
    nscreen = 0
    for b in cands:
        Q = channel(b, E)
        lb = lower_screen(Q)
        if lb >= Crr:
            nscreen += 1
            recs.append(dict(b=b.tolist(), lb=lb, C=None))
            continue
        C, v, e = C_value(Q)
        recs.append(dict(b=b.tolist(), lb=lb, C=C, vert=v, edges=e))
        print("b=%s lb=%.6f C=%.7f ratio=%.6f" % (np.round(b, 4), lb, C, C / Crr), flush=True)
    best = min([r for r in recs if r["C"] is not None], key=lambda r: r["C"], default=None)
    print("screened out by lower bound: %d of %d" % (nscreen, len(cands)))
    if best:
        print("best asymmetric C/C(RR) = %.7f at b=%s" % (best["C"] / Crr, np.round(best["b"], 4)))
    json.dump(dict(E=E, Crr=Crr, vrr=vrr, recs=recs), open("data/k3_asym_E%g_seed%d.json" % (E, seed), "w"), indent=1)
