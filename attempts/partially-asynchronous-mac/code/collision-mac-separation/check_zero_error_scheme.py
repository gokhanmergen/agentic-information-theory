"""Brute-force / Monte-Carlo check of the explicit zero-error codes of Claims 5-6
for the noiseless collision MAC W_K, using EXACTLY the window semantics of the
frozen Lean definition `shiftedSym` (PartiallyAsynchronousMac.lean):
  window position i in [0, n+d):
    i < delta          -> enc(m_prev)[n - delta + i]
    i < delta + n      -> enc(m_curr)[i - delta]
    else               -> enc(m_next)[i - delta - n]
Collision MAC W_K: inputs {0 (idle), 1..K}; output
    0            if x1 = 0 and x2 = 0
    x1           if x1 != 0 and x2 = 0      (solo-1, symbols 1..K)
    K + x2       if x1 = 0 and x2 != 0      (solo-2, symbols K+1..2K)
    2K + 1       if x1 != 0 and x2 != 0     (collision)
Scheme A (Claim 5, both users):  N1 = n//2, N2 = n - N1, k_j = N_j - d.
    user 1: positions [0,N1) carry u[i mod k1] (u in {1..K}^k1), [N1,n) idle;
    user 2: positions [0,N1) idle, [N1,n) carry v[(i-N1) mod k2].
Scheme B (Claim 6, user 1 alone, user 2 always idle):
    user 1 codeword = (0, u_1..u_{n-1}), u in {1..K}^{n-1}.
The decoder never sees d1, d2.  Exhaustive where feasible, else seeded random.
"""
import itertools
import random
import sys

SEED = 20261202


def shifted(enc, mp, mc, mn, delta, n, d, i):
    if i < delta:
        return enc(mp)[n - delta + i]
    if i < delta + n:
        return enc(mc)[i - delta]
    return enc(mn)[i - delta - n]


def W(x1, x2, K):
    if x1 == 0 and x2 == 0:
        return 0
    if x2 == 0:
        return x1
    if x1 == 0:
        return K + x2
    return 2 * K + 1


def digits(m, K, k):
    out = []
    for _ in range(k):
        out.append(m % K + 1)
        m //= K
    return out


def undigits(u, K):
    m = 0
    for s in reversed(u):
        m = m * K + (s - 1)
    return m


def make_scheme_A(n, d, K):
    N1 = n // 2
    N2 = n - N1
    k1, k2 = N1 - d, N2 - d
    assert k1 >= 1 and k2 >= 1, "need d < n//2"

    def enc1(m):
        u = digits(m, K, k1)
        return [u[i % k1] for i in range(N1)] + [0] * N2

    def enc2(m):
        v = digits(m, K, k2)
        return [0] * N1 + [v[i % k2] for i in range(N2)]

    def dec(y):
        S1 = [t for t, s in enumerate(y) if 1 <= s <= K or s == 2 * K + 1]
        S2 = [t for t, s in enumerate(y) if K + 1 <= s <= 2 * K + 1]
        e1 = min(S1)                                  # = d1
        e2 = min(t for t in S2 if t >= N1) - N1       # = d2
        # user 1: run [e1, e1+N1); readable where y is solo-1
        u = [None] * k1
        for i in range(N1):
            s = y[e1 + i]
            if 1 <= s <= K:
                u[i % k1] = s
        # user 2: run [e2+N1, e2+n)
        v = [None] * k2
        for i in range(N2):
            s = y[e2 + N1 + i]
            if K + 1 <= s <= 2 * K:
                v[i % k2] = s - K
        if None in u or None in v:
            return None
        return undigits(u, K), undigits(v, K)

    return enc1, enc2, dec, K ** k1, K ** k2


def make_scheme_B(n, d, K):
    k = n - 1

    def enc1(m):
        return [0] + digits(m, K, k)

    def enc2(m):
        return [0] * n

    def dec(y):
        e1 = y.index(0)
        u = y[e1 + 1: e1 + n]
        if any(not (1 <= s <= K) for s in u):
            return None
        return undigits(u, K), 0

    return enc1, enc2, dec, K ** k, 1


def run(scheme, n, d, K, max_exhaustive=5000, samples=3000):
    enc1, enc2, dec, M1, M2 = scheme(n, d, K)
    rng = random.Random(SEED + 1000 * n + 10 * d + K)
    total = 0
    errors = 0
    combos = (M1 ** 3) * (M2 ** 3)
    exhaustive = combos <= max_exhaustive
    for d1 in range(d + 1):
        for d2 in range(d + 1):
            if exhaustive:
                it = itertools.product(range(M1), range(M1), range(M1),
                                       range(M2), range(M2), range(M2))
            else:
                it = ((rng.randrange(M1), rng.randrange(M1), rng.randrange(M1),
                       rng.randrange(M2), rng.randrange(M2), rng.randrange(M2))
                      for _ in range(samples))
            for (a, b, c, e, f, g) in it:
                y = [W(shifted(enc1, a, b, c, d1, n, d, i),
                       shifted(enc2, e, f, g, d2, n, d, i), K)
                     for i in range(n + d)]
                total += 1
                if dec(y) != (b, f):
                    errors += 1
    mode = "exhaustive" if exhaustive else f"random({samples}/delay pair)"
    print(f"  {scheme.__name__[5:]:9s} n={n:3d} d={d:2d} K={K} M1={M1} M2={M2} "
          f"{mode:24s} windows={total:8d} errors={errors}")
    return errors


if __name__ == "__main__":
    tot_err = 0
    print("Scheme A (both users, Claim 5):")
    for (n, d, K) in [(6, 1, 2), (7, 2, 2), (8, 2, 2), (8, 3, 2), (9, 3, 2),
                      (10, 4, 2), (6, 2, 3), (11, 4, 3), (12, 5, 2),
                      (20, 4, 3), (21, 9, 2), (30, 7, 4), (41, 19, 2)]:
        tot_err += run(make_scheme_A, n, d, K)
    print("Scheme B (user 1 alone, Claim 6):")
    for (n, d, K) in [(4, 3, 2), (5, 4, 2), (6, 5, 2), (7, 6, 2), (5, 3, 3),
                      (20, 19, 3), (30, 15, 4)]:
        tot_err += run(make_scheme_B, n, d, K)
    print("TOTAL DECODING ERRORS:", tot_err)
    sys.exit(0 if tot_err == 0 else 1)
