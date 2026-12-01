#!/usr/bin/env python3
"""Exhaustive structural facts about the 15x16 seed (Balogh et al. / Yu eq. (44)).
  (a) C = A0 ∩ (1 - A0) has 12 words; E = A0 \\ C = {10, 17, 32}; B0 = 1 - B0 (complement-closed).
  (b) all 'bad' ordered pairs (a, a') in A0^2, i.e. a + a' - 1 in B0 - B0, with their difference vectors.
  (c) all 15-word partners of B0 and all 16-word partners of A0 (every clique of that size in the
      compatibility graph; plain Bron-Kerbosch on 64 vertices).
  (d) all signed coordinate permutations g (46080) with (g A0, B0) uniquely decodable."""
import itertools
A0 = (3, 4, 7, 10, 14, 17, 21, 27, 32, 36, 42, 49, 56, 59, 60)
B0 = (8, 9, 16, 18, 24, 29, 30, 31, 32, 33, 34, 39, 45, 47, 54, 55)
d, N = 6, 64
def tern(x): return sum(((x >> j) & 1) * 3 ** j for j in range(d))
def diffs(X): return {tern(a) - tern(b) for a in X for b in X}
def is_ud(X, Y): return not (diffs(X) & diffs(Y)) - {0}

def cliques(partner, size):
    Dp = diffs(partner) - {0}
    adj = [sum(1 << v for v in range(N) if v != u and tern(u) - tern(v) not in Dp) for u in range(N)]
    out = []
    def rec(R, P, k):
        if k == size: out.append(sorted(v for v in range(N) if R >> v & 1)); return
        while P and bin(P).count("1") + k >= size:
            v = P.bit_length() - 1
            rec(R | 1 << v, P & adj[v] & ((1 << v) - 1), k + 1)
            P &= ~(1 << v)
    rec(0, (1 << N) - 1, 0)
    return out

if __name__ == "__main__":
    assert is_ud(A0, B0)
    C = sorted(set(A0) & {63 - a for a in A0}); E = sorted(set(A0) - set(C))
    print("C =", C, "\nE =", E, "\nB0 complement-closed:", set(B0) == {63 - b for b in B0})
    DB = diffs(B0)
    bad = [(a, ap) for a in A0 for ap in A0 if tern(a) + tern(ap) - tern(63) in DB]
    print("bad ordered pairs (a, a'):", len(bad))
    print("  non-complementary ones:", [(a, ap) for a, ap in bad if a + ap != 63])
    print("15-word partners of B0:", cliques(B0, 15))
    print("16-word partners of A0:", cliques(A0, 16))
    ok = 0
    for perm in itertools.permutations(range(d)):
        for mask in range(N):
            g = lambda x: sum((((x ^ mask) >> perm[j]) & 1) << j for j in range(d))
            if is_ud([g(a) for a in A0], B0): ok += 1
    print("signed permutations g with (gA0, B0) UD:", ok)
