#!/usr/bin/env python3
"""Independent re-implementation of R and N^(i) for a binary linear code,
straight from the definitions (no use of the D_i reduction in normbfs.c).

Method A (coset graph of C_0^(i)): build a generator matrix of C from the
input, compute a basis of the subcode C_0^(i) = {c in C : c_i = 0} by Gaussian
elimination, a parity-check matrix H0 of C_0^(i) (dimension n - k + 1 rows),
coset-leader weights w(y) for every syndrome y by BFS (numpy), pick any
c1 in C with c1_i = 1 and return N^(i) = max_y [ w(y) + w(y + H0 c1) ].
R is computed by a separate BFS on a parity-check matrix of C itself.

Method B (brute force, only for n <= 16): enumerate every x in F_2^n and
every codeword.

Input: lines of normbfs format (tag n r h_0 .. h_{n-1} m coords...). The code
is reconstructed as the kernel of the r x n matrix with columns h_j.
Output: tag i R N (method A) and, if n <= 16, a brute-force confirmation.
"""
import sys
import numpy as np


def rref_kernel(M):
    """kernel basis of binary matrix M (rows x n) as list of int-row arrays"""
    M = M.copy() % 2
    rows, n = M.shape
    piv = []
    r = 0
    for c in range(n):
        p = None
        for i in range(r, rows):
            if M[i, c]:
                p = i
                break
        if p is None:
            continue
        M[[r, p]] = M[[p, r]]
        for i in range(rows):
            if i != r and M[i, c]:
                M[i] ^= M[r]
        piv.append(c)
        r += 1
        if r == rows:
            break
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = np.zeros(n, dtype=np.uint8)
        v[f] = 1
        for i, c in enumerate(piv):
            if M[i, f]:
                v[c] = 1
        basis.append(v)
    return np.array(basis, dtype=np.uint8).reshape(len(basis), n)


def coset_weights(Hm):
    """BFS: w[s] = min weight of x with Hm x = s (s as int, bit t = row t)"""
    rr, n = Hm.shape
    cols = [int(sum(int(Hm[t, j]) << t for t in range(rr))) for j in range(n)]
    size = 1 << rr
    w = np.full(size, 255, dtype=np.uint8)
    w[0] = 0
    front = np.array([0], dtype=np.int64)
    d = 0
    while front.size:
        d += 1
        nxt = np.unique(np.concatenate([front ^ c for c in cols]))
        nxt = nxt[w[nxt] == 255]
        w[nxt] = d
        front = nxt
    assert (w != 255).all(), "parity-check matrix not full rank"
    return w


def syn(Hm, x):
    rr = Hm.shape[0]
    s = (Hm @ x) % 2
    return int(sum(int(s[t]) << t for t in range(rr)))


def analyse(n, r, h, coords):
    H = np.array([[(h[j] >> t) & 1 for j in range(n)] for t in range(r)], dtype=np.uint8)
    G = rref_kernel(H)  # generator matrix of C
    k = G.shape[0]
    assert k == n - r
    HC = rref_kernel(G)  # parity check of C (as kernel of G)
    R = int(coset_weights(HC).max())
    out = []
    for i in coords:
        # C_0^(i): kernel of [G^T restricted]... compute directly: combos of G rows with c_i = 0
        col = G[:, i]
        assert col.any(), "coordinate identically zero"
        p = int(np.nonzero(col)[0][0])
        c1 = G[p].copy()
        B0 = [G[q] ^ (c1 if G[q, i] else 0) for q in range(k) if q != p]
        B0 = np.array(B0, dtype=np.uint8).reshape(k - 1, n)
        H0 = rref_kernel(B0) if k > 1 else np.eye(n, dtype=np.uint8)
        w = coset_weights(H0)
        s1 = syn(H0, c1)
        idx = np.arange(w.size)
        N = int((w.astype(int) + w[idx ^ s1].astype(int)).max())
        out.append((i, R, N))
    bf = None
    if n <= 16:
        words = np.arange(1 << n, dtype=np.int64)
        cw = [0]
        for g in G:
            gi = int(sum(int(g[j]) << j for j in range(n)))
            cw = cw + [c ^ gi for c in cw]
        cw = np.array(cw, dtype=np.int64)
        pc = np.vectorize(lambda v: bin(v).count("1"))
        dist = None
        bf = []
        D = np.array([[bin(int(x ^ c)).count("1") for c in cw] for x in words]) if (1 << n) * len(cw) <= 4_000_000 else None
        if D is not None:
            Rb = int(D.min(axis=1).max())
            for i in coords:
                m1 = ((cw >> i) & 1).astype(bool)
                Nb = int((D[:, ~m1].min(axis=1) + D[:, m1].min(axis=1)).max())
                bf.append((i, Rb, Nb))
    return out, bf


if __name__ == "__main__":
    toks = sys.stdin.read().split()
    p = 0
    while p < len(toks):
        tag = toks[p]; n = int(toks[p + 1]); r = int(toks[p + 2]); p += 3
        h = list(map(int, toks[p:p + n])); p += n
        m = int(toks[p]); p += 1
        coords = list(map(int, toks[p:p + m])) if m else list(range(n)); p += m
        out, bf = analyse(n, r, h, coords)
        for (i, R, N) in out:
            print(f"{tag} {i} R={R} N={N} {'ok' if N <= 2 * R + 1 else 'BAD'}")
        if bf:
            for (i, R, N) in bf:
                print(f"{tag} {i} R={R} N={N} brute")
        sys.stdout.flush()
