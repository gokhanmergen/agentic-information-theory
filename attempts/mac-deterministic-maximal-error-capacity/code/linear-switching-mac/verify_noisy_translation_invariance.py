#!/usr/bin/env python3
"""Exact (rational) check of the two finite mechanisms behind Claim 3 on the
*noisy* binary switching MAC (a non-deterministic MAC):

    user 1 sends x in F_2, user 2 sends s in {0,1};
    s = 0 : output (0, *)            (user-1 symbol erased)
    s = 1 : output (1, x XOR N),     N ~ Bernoulli(p), p = 1/10   (BSC)

For a binary linear user-1 code x(u) = G u (G uniform n x k, fixed seed) and a fixed
controller sequence y^n, the strict-ML decoder (success iff the true message is the
UNIQUE maximiser of the likelihood; ties count as errors) has error probability
e(u, y^n) that is the same for every message u (translation invariance).  So, for
each fixed y^n, maximal error = average error for the linear code.

Checks (exact Fractions):
  1. for every y^n in a type class and every u in F_2^k: e(u, y^n) is independent of u;
  2. the averaging step: fraction of y^n in T_Q with e(., y^n) <= eps for this G.
Small n only; this illustrates the mechanism, not the asymptotics.
"""
import itertools
import random
from fractions import Fraction

P = Fraction(1, 10)


def type_class_binary(n, w):
    for supp in itertools.combinations(range(n), w):
        y = [0] * n
        for t in supp:
            y[t] = 1
        yield tuple(y)


def errors_for(G, y, k):
    """Exact strict-ML error probability for each message u, controller sequence y."""
    rows = [G[t] for t in range(len(y)) if y[t] == 1]
    w = len(rows)
    msgs = list(itertools.product((0, 1), repeat=k))
    cw = {u: tuple(sum(a * b for a, b in zip(r, u)) % 2 for r in rows) for u in msgs}
    err = {}
    for u in msgs:
        succ = Fraction(0)
        for z in itertools.product((0, 1), repeat=w):
            # likelihood of z under each message, via Hamming distance
            def lik(v):
                dist = sum(a != b for a, b in zip(z, cw[v]))
                return P ** dist * (1 - P) ** (w - dist)
            lu = lik(u)
            if all(lik(v) < lu for v in msgs if v != u):
                succ += lu
        err[u] = 1 - succ
    return err


def main():
    n, w, k, seed = 12, 9, 2, 7
    eps = Fraction(1, 4)
    rng = random.Random(seed)
    G = [[rng.randrange(2) for _ in range(k)] for _ in range(n)]
    T = list(type_class_binary(n, w))
    good = 0
    distinct_values = set()
    for y in T:
        err = errors_for(G, y, k)
        vals = set(err.values())
        assert len(vals) == 1, f"translation invariance FAILED at y={y}: {vals}"
        e = vals.pop()
        distinct_values.add(e)
        if e <= eps:
            good += 1
    print(f"noisy switching MAC, BSC p={P}: n={n}, controller weight w={w}, k={k}, seed={seed}")
    print(f"  checked |T_Q| = {len(T)} controller sequences x {2 ** k} messages:"
          f" per-message error is message-independent for every y^n  OK")
    print(f"  distinct per-y^n error values: {sorted(float(v) for v in distinct_values)}")
    print(f"  fraction of y^n in T_Q with max-error <= {eps}: {good}/{len(T)} = {good / len(T):.4f}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
