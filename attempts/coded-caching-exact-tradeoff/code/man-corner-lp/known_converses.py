"""Which MAN corner points (N >= K, M = tN/K) are already settled by the two
general converses of Yu, Maddah-Ali, Avestimehr, "Characterizing the rate-memory
tradeoff in cache networks within a factor of 2", IEEE T-IT 65(1), 2019
(arXiv:1702.04563v2), Theorems 2 and 4.  Both hold for arbitrary (coded)
placement.  Exact rational arithmetic throughout.

Usage:  python3 known_converses.py [Kmax] [Nmax]
"""
import sys
from fractions import Fraction as F


def man(K, t):
    return F(K - t, t + 1)


def thm2(N, K, M):
    """max over s, alpha of Yu et al. Theorem 2 (eqs. (11)-(12))."""
    best = F(0)
    for s in range(1, min(N, K) + 1):
        def lmin(a):
            for l in range(1, s + 1):
                if F(s * (s - 1) - l * (l - 1), 2) + a * s <= (N - l + 1) * l:
                    return l
            raise AssertionError
        cands = {F(0), F(1)}
        for l in range(1, s + 1):
            a = (F((N - l + 1) * l) - F(s * (s - 1) - l * (l - 1), 2)) / s
            if 0 <= a <= 1:
                cands.add(a)
        eps = F(1, 10 ** 12)
        for a in cands:
            for aa in (a, a + eps):
                if aa > 1:
                    continue
                l = lmin(aa)
                # the bound for piece l is linear in alpha; evaluate at a (closure)
                val = s - 1 + a - F(s * (s - 1) - l * (l - 1) + 2 * a * s, 2 * (N - l + 1)) * M
                best = max(best, val)
    return best


def thm4_cond(N, K, n):
    alpha = (N - 1) // (K - n)
    beta = N - alpha * (K - n)
    return F(beta) + F(alpha * (K - 2 * n - 1), 2) <= 0, alpha, beta


def thm4(N, K, M):
    best = F(0)
    for n in range(max(1, K - N + 1), K):
        ok, alpha, beta = thm4_cond(N, K, n)
        if ok:
            val = F(2 * K - n + 1, n + 1) - F(K * (K + 1), n * (n + 1)) * M / N
        else:
            val = F(2 * K - n + 1, n + 1) - F(2 * K * (K - n), n * (n + 1)) * M / (N - beta)
        best = max(best, val)
    return best


if __name__ == "__main__":
    Kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    Nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    for K in range(3, Kmax + 1):
        for t in range(1, K - 1):
            open_N = []
            for N in range(K, Nmax + 1):
                M = F(t * N, K)
                b = max(thm2(N, K, M), thm4(N, K, M), 1 - M / N)
                assert b <= man(K, t), (N, K, t, b)
                if b < man(K, t):
                    open_N.append((N, b))
            if open_N:
                desc = ", ".join(f"N={N}: LB={b} ({float(b):.4f})" for N, b in open_N[:6])
                more = f" ... ({len(open_N)} values of N <= {Nmax})" if len(open_N) > 6 else ""
                print(f"K={K} t={t} MAN={man(K,t)}: OPEN for {desc}{more}")
            else:
                print(f"K={K} t={t} MAN={man(K,t)}: settled for all K<=N<={Nmax}")
