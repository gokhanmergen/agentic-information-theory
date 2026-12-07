"""Two-coordinate SSCI: numerical checks for the row-measure reduction.

Attempt: attempts/courtade-kumar-qary/2026-12-07-claude-opus-5-5-two-coordinate-mixing.md

For a down-set A of [0,1]^2 (or of [q]^2) let mu be the law of the row mass h(x)=|A_x|.
Then Ent(T_rho^{(2)} 1_A) = J(mu), where
  J(mu) = int dmu(H) int_0^1 Phi(rho^2 1[y<H] + rho(1-rho)(H + S_mu(y)) + (1-rho)^2 p) dy - Phi(p),
  S_mu(y) = mu((y,1]),  p = mean(mu),  Phi(u) = u ln u.
The attempt proves:  (M) [J convex on {mu : mean p}]  ==>  SSCI on [q]^2 for every q.
This script (double precision, evidence only, not a certificate):
  identity : J(mu_A) equals the brute-force noisy entropy of random down-sets of [q]^2;
  midpoint : random midpoint-convexity tests of J at fixed mean (max excess should be <= ~1e-16);
  hessian  : finite-difference Hessian of J on grid measures restricted to the fixed-mean face;
  chain    : the full reduction chain on random down-sets, reporting each step's slack;
  concat   : the set form of (M) for ARBITRARY (not only down-) sets A1, A2 of [m]^2 with |A1|=|A2|:
             Ent(T 1_{A1 stacked over A2}) <= (Ent(T 1_{A1}) + Ent(T 1_{A2}))/2, the stack living in [2m]x[m].
Usage: python3 two_coordinate_mixing.py [identity|midpoint|hessian|chain|concat|all]   (numpy RNG seeds fixed below)
"""
import sys
import numpy as np


def Phi(u):
    u = np.asarray(u, float)
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.where(u > 0, u * np.log(np.where(u > 0, u, 1.0)), 0.0)


def G(p, r):
    """Comparator value: noisy entropy of rho 1_B + (1-rho) p, |B| = p."""
    return p * Phi(r + (1 - r) * p) + (1 - p) * Phi((1 - r) * p) - Phi(p)


def J(H, w, r):
    """Exact J(mu) for mu = sum_k w_k delta_{H_k} (any real heights in [0,1])."""
    H = np.asarray(H, float); w = np.asarray(w, float)
    p = float((H * w).sum()); s = r * (1 - r); c = (1 - r) ** 2 * p
    ys = np.unique(np.concatenate([[0.0, 1.0], H]))
    tot = 0.0
    for y0, y1 in zip(ys[:-1], ys[1:]):
        ym = 0.5 * (y0 + y1); S = w[H > ym].sum()
        tot += (y1 - y0) * (w * Phi(r * r * (ym < H) + s * (H + S) + c)).sum()
    return tot - float(Phi(p)), p


def brute_ent(A, r):
    p = A.mean(); a = 1 - r
    f = r * r * A + r * a * (A.mean(1, keepdims=True) + A.mean(0, keepdims=True)) + a * a * p
    return float((Phi(f) - Phi(p) * 0).mean() - Phi(p))


def random_downset(q, rng):
    h = np.sort(rng.integers(0, q + 1, q))[::-1]
    return (np.arange(q)[None, :] < h[:, None]).astype(float), h / q


def identity(rng):
    worst = 0.0
    for _ in range(2000):
        q = int(rng.integers(2, 13)); r = float(rng.uniform(0.01, 0.99))
        A, h = random_downset(q, rng)
        if A.sum() == 0:
            continue
        vals, cnt = np.unique(h, return_counts=True)
        worst = max(worst, abs(J(vals, cnt / q, r)[0] - brute_ent(A, r)))
    print(f"identity: max |J(mu_A) - Ent(T 1_A)| over 2000 random down-sets = {worst:.2e}")


def rand_measure(p, k, rng):
    """Random measure with mean exactly p: mixture of k two-atom mean-p measures (+ maybe delta_p)."""
    H, W = [], []
    for _ in range(k):
        if rng.random() < 0.2:
            H.append(p); W.append(rng.random()); continue
        a = rng.uniform(0, p) if rng.random() > 0.2 else 0.0
        b = rng.uniform(p, 1) if rng.random() > 0.2 else 1.0
        lam = (b - p) / (b - a); wt = rng.random()
        H += [a, b]; W += [wt * lam, wt * (1 - lam)]
    W = np.array(W)
    return np.array(H), W / W.sum()


def midpoint(rng, trials=40000):
    worst = -1.0; arg = None
    for _ in range(trials):
        r = float(rng.choice([0.001, 0.01, 0.1, 0.3, 0.5, 0.7, 0.9, 0.99, 0.999]))
        p = float(np.exp(rng.uniform(np.log(1e-3), 0)) if rng.random() < 0.5 else rng.uniform(0.01, 0.99))
        p = min(p, 0.999)
        H1, W1 = rand_measure(p, int(rng.integers(1, 4)), rng)
        H2, W2 = rand_measure(p, int(rng.integers(1, 4)), rng)
        lam = float(rng.uniform(0.05, 0.95))
        j1, _ = J(H1, W1, r); j2, _ = J(H2, W2, r)
        jm, _ = J(np.concatenate([H1, H2]), np.concatenate([lam * W1, (1 - lam) * W2]), r)
        d = jm - (lam * j1 + (1 - lam) * j2)
        if d > worst:
            worst, arg = d, (r, p)
    print(f"midpoint: {trials} trials, max J(mix) - mix(J) = {worst:.2e} at (rho,p)={arg}")


def hessian(rng, q=12, trials=40):
    grid = np.arange(q + 1) / q
    Bq = np.linalg.svd(np.vstack([np.ones(q + 1), grid]))[2][2:].T
    worst = np.inf
    for _ in range(trials):
        r = float(rng.choice([0.05, 0.3, 0.7, 0.95, 0.999]))
        w = 0.7 * rng.dirichlet(np.ones(q + 1) * float(rng.choice([0.3, 1.0, 3.0]))) + 0.3 / (q + 1)
        m = Bq.shape[1]; Hs = np.zeros((m, m)); e = 1e-4 * w.min()
        for i in range(m):
            for j in range(i, m):
                u, v = Bq[:, i], Bq[:, j]
                Hs[i, j] = Hs[j, i] = (J(grid, w + e * (u + v), r)[0] - J(grid, w + e * (u - v), r)[0]
                                       - J(grid, w - e * (u - v), r)[0] + J(grid, w - e * (u + v), r)[0]) / (4 * e * e)
        worst = min(worst, np.linalg.eigvalsh(Hs).min())
    print(f"hessian: q={q}, {trials} interior grid measures, min eigenvalue on fixed-mean face = {worst:.3e}")


def two_atom_split(H, w, p):
    """Write mu (mean p) as sum_k alpha_k mu_k, mu_k two-atom (or delta_p) with mean p. Returns list of (alpha,(a,b),(wa,wb))."""
    out = []
    below = [[h, x * (p - h)] for h, x in zip(H, w) if h < p - 1e-15]   # deficit mass
    above = [[h, x * (h - p)] for h, x in zip(H, w) if h > p + 1e-15]
    at = sum(x for h, x in zip(H, w) if abs(h - p) <= 1e-15)
    if at > 0:
        out.append((at, (p, p), (1.0, 0.0)))
    i = j = 0
    while i < len(below) and j < len(above):
        g = min(below[i][1], above[j][1]); a, b = below[i][0], above[j][0]
        ma, mb = g / (p - a), g / (b - p); al = ma + mb
        out.append((al, (a, b), (ma / al, mb / al)))
        below[i][1] -= g; above[j][1] -= g
        if below[i][1] <= 1e-18: i += 1
        if above[j][1] <= 1e-18: j += 1
    return out


def chain(rng, trials=3000):
    """J(mu) <= sum alpha J(L-shape) <= sum alpha beta J(rectangle | complement | cylinder) <= G(p)."""
    worst = [-np.inf] * 3
    for _ in range(trials):
        q = int(rng.integers(3, 40)); r = float(rng.uniform(0.005, 0.995))
        A, h = random_downset(q, rng)
        if A.sum() == 0 or A.sum() == q * q:
            continue
        vals, cnt = np.unique(h, return_counts=True); w = cnt / q; p = float((vals * w).sum())
        j0 = J(vals, w, r)[0]; step1 = 0.0; step2 = 0.0
        for al, (a, b), (wa, wb) in two_atom_split(vals, w, p):
            jL = J(np.array([a, b]), np.array([wa, wb]), r)[0]; step1 += al * jL
            # transposed (column) measure of the L-shape: a*delta_1 + (b-a)*delta_wb + (1-b)*delta_0
            cH = np.array([1.0, wb, 0.0]); cW = np.array([a, b - a, 1 - b])
            keep = cW > 0
            for be, (c1, c2), (x1, x2) in two_atom_split(cH[keep], cW[keep], p):
                step2 += al * be * J(np.array([c1, c2]), np.array([x1, x2]), r)[0]
        g = float(G(p, r))
        worst[0] = max(worst[0], j0 - step1); worst[1] = max(worst[1], step1 - step2); worst[2] = max(worst[2], (step2 - g) / g)
    print("chain on random down-sets of [q]^2, q<=39:")
    print(f"  max J(mu) - sum alpha J(L-shapes)            = {worst[0]:.2e}  (convexity step, should be <= ~1e-15)")
    print(f"  max sum J(L) - sum J(rect/compl/cylinder)    = {worst[1]:.2e}  (transposed convexity step)")
    print(f"  max (final bound - G(p)) / G(p)              = {worst[2]:.2e}  (product/complement SSCI, should be <= 0)")


def concat(rng, trials=100000):
    worst = -np.inf
    for _ in range(trials):
        m = int(rng.integers(2, 7)); r = float(rng.choice([0.05, 0.3, 0.5, 0.7, 0.9, 0.99])); k = int(rng.integers(1, m * m))
        def rs():
            A = np.zeros(m * m); A[rng.choice(m * m, k, replace=False)] = 1; return A.reshape(m, m)
        A1, A2 = rs(), rs()
        worst = max(worst, brute_ent(np.vstack([A1, A2]), r) - 0.5 * (brute_ent(A1, r) + brute_ent(A2, r)))
    print(f"concat: {trials} random equal-mass pairs of arbitrary subsets of [m]^2, m<=6: max excess = {worst:.2e}")


if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "all"
    rng = np.random.default_rng(20261207)
    if what in ("identity", "all"): identity(rng)
    if what in ("midpoint", "all"): midpoint(rng)
    if what in ("hessian", "all"): hessian(rng)
    if what in ("chain", "all"): chain(rng)
    if what in ("concat", "all"): concat(rng)
