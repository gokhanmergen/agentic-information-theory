#!/usr/bin/env python3
"""Finite sanity check of the zero-error (= maximal-error) construction of Claim 4
for deterministic F_q-linear switching MACs.

Channel: user 1 (data) sends x in F_q^m, user 2 (controller) sends s in S;
the output is z = (s, L_s x) with L_s a surjective linear map F_q^m -> F_q^{d_s}.

Construction (length n, controller type counts `counts`, data dimension k):
  * draw G = (G_1, ..., G_n), G_t uniform in F_q^{m x k}  (fixed seed);
  * user-1 codebook {x(u) = (G_t u)_t : u in F_q^k};
  * user-2 codebook A = {y^n in T_Q : Phi_{y^n} : u -> (L_{y_t} G_t u)_t injective}.
The pair is zero-error by construction; the claim to test is that A is almost all of
T_Q: E_G |T_Q \\ A| / |T_Q| <= (q^k - 1) / q^D, with D = sum_t d_{y_t}.

What this script checks (exact integer arithmetic, no floating point in the checks):
  1. rank(Phi) = k  <=>  brute-force injectivity of u -> Phi(u) on all q^k messages;
  2. the output map (u, y^n) -> (y^n, Phi_{y^n}(u)) is injective on F_q^k x A
     (direct enumeration: the code pair is uniquely decodable = zero error);
  3. the empirical mean bad fraction over `trials` independent G's is <= the union bound.
It does NOT establish anything asymptotic; it only exercises the finite-n mechanism.

Only q prime is supported here (arithmetic mod q).
"""
import itertools
import math
import random
import sys
from fractions import Fraction


def rank_mod_q(rows, q):
    """Rank of a list of integer row vectors over F_q (q prime)."""
    M = [list(r) for r in rows]
    if not M:
        return 0
    ncols = len(M[0])
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(M)):
            if M[i][c] % q:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], q - 2, q)
        M[r] = [(v * inv) % q for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % q:
                f = M[i][c]
                M[i] = [(a - f * b) % q for a, b in zip(M[i], M[r])]
        r += 1
        if r == len(M):
            break
    return r


def matmul(A, B, q):
    return [[sum(A[i][l] * B[l][j] for l in range(len(B))) % q
             for j in range(len(B[0]))] for i in range(len(A))]


def type_class(counts):
    """All sequences over {0..|S|-1} with the given symbol counts."""
    out = []
    n = sum(counts)

    def rec(prefix, rem):
        if len(prefix) == n:
            out.append(tuple(prefix))
            return
        for s, c in enumerate(rem):
            if c:
                rem[s] -= 1
                prefix.append(s)
                rec(prefix, rem)
                prefix.pop()
                rem[s] += 1

    rec([], list(counts))
    return out


def phi_rows(G, L, y, q):
    """Rows of the D x k matrix of Phi_{y^n}: stack L_{y_t} G_t."""
    rows = []
    for t, s in enumerate(y):
        if L[s]:
            rows += matmul(L[s], G[t], q)
    return rows


def apply_rows(rows, u, q):
    return tuple(sum(a * b for a, b in zip(r, u)) % q for r in rows)


def run_example(name, q, m, L, counts, k, seed, trials):
    n = sum(counts)
    d = [len(Ls) for Ls in L]
    D = sum(c * d[s] for s, c in enumerate(counts))
    T = type_class(counts)
    msgs = list(itertools.product(range(q), repeat=k))
    rng = random.Random(seed)

    def draw_G():
        return [[[rng.randrange(q) for _ in range(k)] for _ in range(m)] for _ in range(n)]

    # --- one G: build the code pair and verify it exhaustively ---
    G = draw_G()
    A = []
    for y in T:
        rows = phi_rows(G, L, y, q)
        full = rank_mod_q(rows, q) == k if rows else (k == 0)
        images = {apply_rows(rows, u, q) for u in msgs} if rows else {()}
        brute_inj = len(images) == len(msgs)
        assert full == brute_inj, "rank test disagrees with brute force"
        if full:
            A.append(y)
    outputs = set()
    for y in A:
        rows = phi_rows(G, L, y, q)
        for u in msgs:
            outputs.add((y, apply_rows(rows, u, q)))
    assert len(outputs) == len(A) * len(msgs), "code pair is NOT uniquely decodable"
    bound = Fraction(q ** k - 1, q ** D)
    bad_frac = Fraction(len(T) - len(A), len(T))

    # --- many G's: empirical mean of the bad fraction vs the union bound ---
    tot_bad = 0
    for _ in range(trials):
        Gi = draw_G()
        for y in T:
            rows = phi_rows(Gi, L, y, q)
            if (rank_mod_q(rows, q) if rows else 0) < k:
                tot_bad += 1
    mean_bad = Fraction(tot_bad, trials * len(T))

    print(f"[{name}] q={q} m={m} n={n} counts={counts} k={k} D={D} seed={seed}")
    print(f"   |T_Q|={len(T)}  |A|={len(A)}  bad fraction (this G) = {float(bad_frac):.6f}")
    print(f"   zero-error check: {len(outputs)} distinct outputs = |A|*q^k = {len(A) * len(msgs)}  OK")
    print(f"   rates: R1 = k log2 q / n = {k * math.log2(q) / n:.4f},"
          f"  R2 = log2|A|/n = {math.log2(len(A)) / n:.4f},"
          f"  log2|T_Q|/n = {math.log2(len(T)) / n:.4f}")
    print(f"   mean bad fraction over {trials} G's = {float(mean_bad):.6f}"
          f"  <= union bound (q^k-1)/q^D = {float(bound):.6f} : {mean_bad <= bound}")
    return mean_bad <= bound


def main():
    ok = True
    # E1: Vanroose's noiseless binary switching MAC (s=0 erases, s=1 reveals x).
    ok &= run_example("E1 binary switching", q=2, m=1,
                      L=[[], [[1]]], counts=(4, 8), k=5, seed=1, trials=200)
    # E2: |X1| = 4 regular sd-MAC: s=0 erase, s=1 reveal x_1, s=2 reveal x_1+x_2, s=3 reveal x.
    ok &= run_example("E2 F_2^2, four controller symbols", q=2, m=2,
                      L=[[], [[1, 0]], [[1, 1]], [[1, 0], [0, 1]]],
                      counts=(2, 2, 2, 2), k=5, seed=2, trials=100)
    # E3: ternary switching MAC.
    ok &= run_example("E3 ternary switching", q=3, m=1,
                      L=[[], [[1]]], counts=(3, 7), k=4, seed=3, trials=100)
    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
