"""Sanity checks for the F_q-linear 3/5 cap at (N,K,T,M) = (4,2,2,2).

Attempt: attempts/pir-coded-collusion-capacity/2026-12-06-claude-opus-5-5-lean-assembly-8-13-and-fq-linear-cap.md

For subspaces X_1..X_4 of F^L and pairwise independent columns g_1..g_4 of F^2, write
  a_n = dim X_n,  p_ij = dim(X_i cap X_j),  A = sum a_n,  P = sum_{i<j} p_ij,
  Sigma(X) = sum_n X_n (x) g_n  (inside F^L (x) F^2),  Rel(X) = A - dim Sigma(X).
The proof uses, for F_q-subspaces of F_q^L (q prime here):
  (T)  dim(X_i(x)g_i + X_j(x)g_j + X_k(x)g_k) = a_i + a_j + a_k - dim(X_i cap X_j cap X_k);
  (R)  Rel(X) >= sum_{j != n} p_nj - a_n            for every n.
Part 1 tests (T) and (R) on random F_q-subspaces (q = 3, 5).  Part 2 evaluates the same
quantities for the F_2-subspaces of F_4^2 used by the rate-8/13 scheme (template t = 0), where
(T) or (R) must fail, since that scheme beats 3/5.  This is a sanity check, not the proof.
Run: python3 fq_linear_three_fifths_check.py   (about 10 s, pure Python, seeded)
"""
import itertools
import random


def rank_mod(rows, p):
    rows = [list(r) for r in rows]
    r = 0
    ncols = len(rows[0]) if rows else 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [(x * inv) % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p:
                f = rows[i][c]
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def part1(p, L, trials, rng):
    # columns (1,0),(0,1),(1,1),(1,lam) with lam != 0,1 (any [4,2] MDS code over F_p up to scaling)
    lam = 2
    G = [(1, 0), (0, 1), (1, 1), (1, lam)]

    def lift(u, n):  # u (x) g_n flattened, length 2L
        return [(x * G[n][0]) % p for x in u] + [(x * G[n][1]) % p for x in u]

    bad_T = bad_R = 0
    for _ in range(trials):
        X = []
        for n in range(4):
            k = rng.randint(0, L)
            X.append([[rng.randrange(p) for _ in range(L)] for _ in range(k)])
        a = [rank_mod(B, p) if B else 0 for B in X]

        def dsum(idx):
            rows = [v for i in idx for v in X[i]]
            return rank_mod(rows, p) if rows else 0

        def lifted(idx):
            rows = [lift(v, i) for i in idx for v in X[i]]
            return rank_mod(rows, p) if rows else 0

        pr = {(i, j): a[i] + a[j] - dsum((i, j)) for i, j in itertools.combinations(range(4), 2)}
        # triple intersection via brute force over F_p^L (small L)
        def inter3(i, j, k):
            vecs = itertools.product(range(p), repeat=L)
            span = lambda B: rank_mod(B, p) if B else 0
            cnt = 0
            for v in vecs:
                v = list(v)
                if all(span(X[m] + [v]) == a[m] for m in (i, j, k)):
                    cnt += 1
            # cnt = p^dim
            d = 0
            while p ** d < cnt:
                d += 1
            return d
        for (i, j, k) in itertools.combinations(range(4), 3):
            if lifted((i, j, k)) != a[i] + a[j] + a[k] - inter3(i, j, k):
                bad_T += 1
        rel = sum(a) - lifted(range(4))
        for n in range(4):
            s = sum(pr[tuple(sorted((n, j)))] for j in range(4) if j != n)
            if rel < s - a[n]:
                bad_R += 1
    return bad_T, bad_R


# ---- Part 2: F_2-subspaces of F_4^2 from the 8/13 scheme --------------------------------
def fmul(x, y):
    a0, a1, b0, b1 = x & 1, (x >> 1) & 1, y & 1, (y >> 1) & 1
    return ((a0 * b0 + a1 * b1) % 2) + 2 * ((a0 * b1 + a1 * b0 + a1 * b1) % 2)


def bits(vec):  # F_4-vector -> F_2-vector
    out = []
    for x in vec:
        out += [x & 1, (x >> 1) & 1]
    return out


def part2():
    W, V = 2, 3
    G = [(1, 0), (0, 1), (1, 1), (1, W)]
    Vp = [[(1, 0), (0, 1)], [(1, 0), (0, W)], [(1, 1), (1, W)], [(W, 0), (1, 1)]]
    Up = [[(1, 0), (0, 1)], [(1, 0), (0, W)], [(1, 0), (W, V)], [(0, 1), (W, W)]]

    def stats(X):
        a = [rank_mod([bits(v) for v in B], 2) for B in X]
        dsum = lambda idx: rank_mod([bits(v) for i in idx for v in X[i]], 2)
        P = sum(a[i] + a[j] - dsum((i, j)) for i, j in itertools.combinations(range(4), 2))
        lift = lambda v, n: bits([fmul(x, G[n][0]) for x in v] + [fmul(x, G[n][1]) for x in v])
        span = rank_mod([lift(v, i) for i in range(4) for v in X[i]], 2)
        return sum(a), P, span
    Lp = 4  # F_2-dimension of F_4^2
    for name, X in (("V (desired)", Vp), ("U (interference)", Up)):
        A, P, span = stats(X)
        print(f"  {name}: A={A} P={P} dim Sigma={span} Rel={A - span}"
              f"  (R summed: 2P <= 5A-8L' ? {2 * P} <= {5 * A - 8 * Lp})")
    A, P, span = stats(Up)
    print(f"  interference bound 3A/4 - P/6 = {3 * A / 4 - P / 6:.3f} vs actual dim J = {span}")


if __name__ == "__main__":
    rng = random.Random(20261206)
    for p, L, trials in ((3, 3, 150), (3, 4, 60), (5, 2, 150), (7, 2, 100)):
        bT, bR = part1(p, L, trials, rng)
        print(f"F_{p}, L={L}, {trials} random 4-tuples: violations of (T) = {bT}, of (R) = {bR}")
    print("F_2-subspaces of F_4^2, rate-8/13 scheme, template 0:")
    part2()
