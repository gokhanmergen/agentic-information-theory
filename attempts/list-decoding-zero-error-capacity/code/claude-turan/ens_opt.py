"""Kill-Switch Test 1 for hypotheses/hypergraph-turan-container-zero-error-list-capacity.md.

Maximise E_ns(P) = -(1/m) log2 p_ns(P) over P in Delta([3]^m), where
p_ns(P) = sum_{x,y,z} P(x)P(y)P(z) prod_i t(x_i,y_i,z_i),  t(a,b,c) = 0 iff {a,b,c} = {0,1,2}.

Gradient: d p_ns / dP(x) = 3 G(x), G(x) = sum_{y,z} T(x,y,z) P(y) P(z).  G is computed by
forming Q = P (x) P on ([3]x[3])^m = [9]^m and applying the 3x9 matrix t along every mode
(cost O(m 9^m)), i.e. the tensor-product ("Fourier-free") structure of T.

Optimiser: exponentiated-gradient (mirror descent) on log p_ns with backtracking, optional
symmetrisation (translation by a random F_3-subspace K, i.e. P constant on cosets of K;
cyclic coordinate shifts), random restarts, then pruning + re-optimisation.  KKT residual
min_x G(x)/p_ns is reported: a local minimiser over the simplex has G(x) >= p_ns for all x.

All numbers printed here are floating-point EVIDENCE ONLY.  Exact/interval values of the
best P are produced by certify_ens.py.

usage: python ens_opt.py m restarts seed out.json [iters]
"""
import json, sys, time
import numpy as np

T3 = np.ones((3, 3, 3))
for a in range(3):
    for b in range(3):
        for c in range(3):
            if len({a, b, c}) == 3:
                T3[a, b, c] = 0.0
TM = T3.reshape(3, 9)


def grad(P, m):
    """Return (p_ns, G) with G as flat array of length 3^m."""
    Pt = P.reshape((3,) * m)
    Q = np.multiply.outer(Pt, Pt)  # axes x1..xm, y1..ym
    perm = [k for i in range(m) for k in (i, m + i)]
    Q = Q.transpose(perm).reshape((9,) * m)
    for k in range(m):
        Q = np.tensordot(TM, Q, axes=([1], [k]))  # new axis 0
        Q = np.moveaxis(Q, 0, k)
    G = Q.reshape(-1)
    return float(P @ G), G


def words(m):
    return np.array(np.unravel_index(np.arange(3 ** m), (3,) * m)).T  # row r = word, coord i


def translate_index(m, v):
    W = words(m)
    W2 = (W + v) % 3
    return np.ravel_multi_index(W2.T, (3,) * m)


def make_sym(m, rng, kind):
    """Return list of index permutations generating the symmetry group (averaging map)."""
    gens = []
    if kind in ("trans", "both"):
        k = rng.integers(1, max(2, min(3, m)))  # dim of K
        for _ in range(k):
            v = rng.integers(0, 3, size=m)
            if v.any():
                gens.append(("cyc", [translate_index(m, v), translate_index(m, 2 * v % 3)]))
    if kind in ("shift", "both"):
        W = words(m)
        rolls = [np.ravel_multi_index(np.roll(W, s, axis=1).T, (3,) * m) for s in range(1, m)]
        gens.append(("cyc", rolls))
    return gens


def symmetrise(P, gens):
    for _, perms in gens:
        P = (P + sum(P[p] for p in perms)) / (1 + len(perms))
    return P


def optimise(P, m, iters=3000, gens=None, eta=2.0, tol=1e-12):
    p, G = grad(P, m)
    for it in range(iters):
        Gn = G / p
        if gens:
            Gn = symmetrise(Gn, gens)
        step = eta
        while True:
            Pn = P * np.exp(-step * (Gn - 1.0))
            Pn /= Pn.sum()
            pn, Gnew = grad(Pn, m)
            if pn < p or step < 1e-6:
                break
            step *= 0.5
        if pn >= p:
            break
        rel = (p - pn) / p
        P, p, G = Pn, pn, Gnew
        eta = min(step * 1.5, 50.0)
        if rel < tol:
            break
    return P, p, G


def tetracode_word_set():
    # tetracode generator: (1,1,1,0),(0,1,2,1) over F_3
    g1 = np.array([1, 1, 1, 0]); g2 = np.array([0, 1, 2, 1])
    return [tuple((a * g1 + b * g2) % 3) for a in range(3) for b in range(3)]


def init_points(m, rng, n):
    N = 3 ** m
    out = []
    W = words(m)
    tet = set(tetracode_word_set())
    for r in range(n):
        kind = r % 6
        if kind == 0:
            P = rng.dirichlet(np.full(N, rng.choice([0.03, 0.1, 0.3, 1.0])))
        elif kind == 1:
            s = int(rng.integers(min(3, N - 1), min(N, 120)))
            P = np.zeros(N); P[rng.choice(N, s, replace=False)] = 1.0
        elif kind == 2 and m >= 4:
            # tetracode on a random 4-subset of coords, random weights elsewhere
            cs = rng.choice(m, 4, replace=False)
            mask = np.array([tuple(w[cs]) in tet for w in W])
            P = mask * rng.dirichlet(np.full(N, 0.5)) + 1e-9
        elif kind == 3:
            # random 2-symbol-subcube-avoiding-ish: weight exp(-beta*wt)
            beta = rng.uniform(0, 3)
            P = np.exp(-beta * (W == rng.integers(0, 3, m)).sum(1)) * rng.uniform(0.5, 1.5, N)
        else:
            P = rng.dirichlet(np.full(N, 0.2))
        P = P + 1e-12
        out.append(P / P.sum())
    return out


def main():
    m = int(sys.argv[1]); R = int(sys.argv[2]); seed = int(sys.argv[3]); out = sys.argv[4]
    iters = int(sys.argv[5]) if len(sys.argv) > 5 else 3000
    rng = np.random.default_rng(seed)
    best = (np.inf, None)
    results = []
    t0 = time.time()
    for r, P0 in enumerate(init_points(m, rng, R)):
        if r >= R // 2 and r % 3 == 0 and best[1] is not None:
            lam = rng.choice([0.05, 0.2, 0.5])
            P0 = (1 - lam) * best[1] + lam * rng.dirichlet(np.full(3 ** m, rng.choice([0.05, 0.3])))
        symkind = ["none", "none", "trans", "shift", "both", "none"][r % 6]
        gens = make_sym(m, rng, symkind) if symkind != "none" else None
        if gens:
            P0 = symmetrise(P0, gens)
        P, p, G = optimise(P0, m, iters, gens)
        # prune and re-optimise without symmetry
        P[P < 1e-7] = 0; P /= P.sum()
        P, p, G = optimise(P, m, iters, None)
        E = -np.log2(p) / m
        kkt = G.min() / p
        results.append((E, int((P > 1e-7).sum()), symkind, kkt))
        if p < best[0]:
            best = (p, P.copy())
            print(f"[{time.time()-t0:7.1f}s] r={r} sym={symkind} E={E:.6f} supp={(P>1e-7).sum()} kkt_min={kkt:.6f}", flush=True)
    p, P = best
    sup = np.nonzero(P > 1e-9)[0]
    Es = sorted([x[0] for x in results], reverse=True)
    json.dump({"m": m, "seed": seed, "restarts": R, "iters": iters, "best_E_float": -np.log2(p) / m,
               "support": [int(i) for i in sup], "weights": [float(P[i]) for i in sup],
               "top10_E": Es[:10],
               "hist": np.histogram(Es, bins=20)[0].tolist(), "hist_edges": np.histogram(Es, bins=20)[1].tolist()},
              open(out, "w"), indent=1)
    print("best E =", -np.log2(p) / m, "support", len(sup))


if __name__ == "__main__":
    main()
