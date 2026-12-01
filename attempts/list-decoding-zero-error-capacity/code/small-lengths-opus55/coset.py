"""Search for trifferent codes that are unions of cosets of a linear minimal code L.

C = union_{v in V} (L + v).  WLOG 0 in V.  Conditions (translate-invariant):
  pair  {u,v}: P(v-u) and P(u-v), P(d) = for all a in L\0, b in L: {0,a,b+d} rainbow somewhere
  triple{u,v,w}: Q(v-u, w-u),       Q(d,e) = for all b,c in L: {0,b+d,c+e} rainbow somewhere
Usage: python3 coset.py n "colspec" [maxsize] [timelimit]
colspec: columns of the k x n generator, e.g. "10,01,11,12,11,..." (each column a k-digit string)
"""
import sys, time, itertools
import numpy as np

def setup(n, cols):
    k = len(cols[0])
    G = np.array([[int(c[r]) for c in cols] for r in range(k)], dtype=np.int64)  # k x n
    # make systematic: find pivot columns
    G = G % 3
    piv = []
    Gs = G.copy()
    r = 0
    for j in range(n):
        if r == k: break
        rows = [i for i in range(r, k) if Gs[i, j] % 3]
        if not rows: continue
        i = rows[0]
        Gs[[r, i]] = Gs[[i, r]]
        inv = 1 if Gs[r, j] == 1 else 2
        Gs[r] = (Gs[r] * inv) % 3
        for i2 in range(k):
            if i2 != r and Gs[i2, j]:
                Gs[i2] = (Gs[i2] - Gs[i2, j] * Gs[r]) % 3
        piv.append(j); r += 1
    assert r == k, "generator not full rank"
    L = np.array([(np.array(c) @ Gs) % 3 for c in itertools.product(range(3), repeat=k)], dtype=np.int64)
    free = [j for j in range(n) if j not in piv]
    R = np.array(list(itertools.product(range(3), repeat=n - k)), dtype=np.int64)
    reps = np.zeros((len(R), n), dtype=np.int64)
    reps[:, free] = R
    pw = 3 ** np.arange(n - k)[::-1]
    return Gs, piv, free, L, reps, pw

def canon_index(X, Gs, piv, free, pw):
    """X: (m,n) vectors -> index of canonical rep of X + L."""
    X = X % 3
    for r, p in enumerate(piv):
        X = (X - np.outer(X[:, p], Gs[r])) % 3
    return X[:, free] @ pw

def compute_P(L, reps):
    ok = np.ones(len(reps), dtype=bool)
    nz = [a for a in L if a.any()]
    for a in nz:
        target = (-a) % 3
        mask = a != 0
        for b in L:
            Y = (reps + b) % 3
            ok &= ((Y == target) & mask).any(axis=1)
    return ok

def Q_filter(L, d, E):
    """For a single vector d and array E of vectors: Q(d,e) for each e."""
    ok = np.ones(len(E), dtype=bool)
    for b in L:
        x = (b + d) % 3
        mask = x != 0
        target = (-x) % 3
        for c in L:
            Y = (E + c) % 3
            ok &= ((Y == target) & mask).any(axis=1)
            if not ok.any(): return ok
    return ok

def main():
    n = int(sys.argv[1]); cols = sys.argv[2].split(',')
    maxsize = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
    tlim = float(sys.argv[4]) if len(sys.argv) > 4 else 600
    Gs, piv, free, L, reps, pw = setup(n, cols)
    P = compute_P(L, reps)
    negidx = canon_index(-reps, Gs, piv, free, pw)
    PP = P & P[negidx]
    cand0 = np.nonzero(PP)[0]
    cand0 = cand0[cand0 != 0]
    print(f"n={n} |L|={len(L)} cosets={len(reps)} pair-compatible with 0: {len(cand0)}", flush=True)
    best = [[0]]
    t0 = time.time()
    nodes = [0]
    def dfs(V, cand):
        nodes[0] += 1
        if len(V) > len(best[0]):
            best[0] = list(V)
            print(f"  size {len(V)} cosets = {len(V)*len(L)} words, V={V}, t={time.time()-t0:.1f}", flush=True)
        if len(V) >= maxsize or time.time() - t0 > tlim: return
        if len(V) + len(cand) <= len(best[0]): return
        for idx in range(len(cand)):
            if len(V) + len(cand) - idx <= len(best[0]): return
            d = cand[idx]
            rest = cand[idx + 1:]
            if len(rest):
                E = reps[rest]
                # pair condition with d
                diff1 = canon_index(E - reps[d], Gs, piv, free, pw)
                diff2 = canon_index(reps[d] - E, Gs, piv, free, pw)
                keep = P[diff1] & P[diff2]
                rest = rest[keep]; E = E[keep]
                # triple conditions {u, d, e} for all u in V
                for u in V:
                    if not len(rest): break
                    keep = Q_filter(L, (reps[d] - reps[u]) % 3, (E - reps[u]) % 3)
                    rest = rest[keep]; E = E[keep]
            dfs(V + [d], rest)
            if len(best[0]) >= maxsize or time.time() - t0 > tlim: return
    dfs([0], cand0)
    print(f"best {len(best[0])} cosets ({len(best[0])*len(L)} words), nodes {nodes[0]}, time {time.time()-t0:.1f}")
    V = best[0]
    words = []
    for v in V:
        for a in L:
            words.append(tuple(int(t) for t in (a + reps[v]) % 3))
    print("CODE", " ".join("".join(map(str, w)) for w in words))

if __name__ == "__main__":
    main()
