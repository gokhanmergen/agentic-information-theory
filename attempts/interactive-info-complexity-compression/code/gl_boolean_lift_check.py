"""Sanity check for the Goldreich-Levin step of the Boolean lift (attempt 2026-12-08,
claude-opus-5-5, Claim 3).  NOT a proof; the proof is Chebyshev + union bound.

For a hidden g in {0,1}^d, an oracle O(z) answers <g,z> correctly with probability
1/2 + eps' (fresh randomness per query, eps' = 1/12, the worst case allowed in Claim 3).
With t = ceil(log2(72 d + 1)) seeds and the *correct* guess of the t seed parities,
the decoder (majority over all 2^t - 1 nonempty subset sums) recovers g with
probability >= 1/2 by the proof.  We estimate this probability empirically.

Run:  python3 gl_boolean_lift_check.py   (seed fixed; ~seconds)
"""
import math
import random

def trial(d, eps, rng):
    g = [rng.randrange(2) for _ in range(d)]
    t = math.ceil(math.log2(72 * d + 1))
    seeds = [[rng.randrange(2) for _ in range(d)] for _ in range(t)]
    beta = [sum(gi * si for gi, si in zip(g, s)) % 2 for s in seeds]  # correct guess
    out = []
    for i in range(d):
        votes = 0
        m = 0
        for J in range(1, 2 ** t):
            z = [0] * d
            par = 0
            for j in range(t):
                if (J >> j) & 1:
                    z = [a ^ b for a, b in zip(z, seeds[j])]
                    par ^= beta[j]
            z[i] ^= 1
            truth = sum(gi * zi for gi, zi in zip(g, z)) % 2
            ans = truth if rng.random() < 0.5 + eps else 1 - truth
            votes += ans ^ par  # vote for g_i
            m += 1
        out.append(1 if 2 * votes > m else 0)
    return out == g

if __name__ == "__main__":
    rng = random.Random(20261208)
    for d in (2, 4, 8):
        n = 200
        ok = sum(trial(d, 1 / 12, rng) for _ in range(n))
        print(f"d={d}: decoded correctly in {ok}/{n} trials (proof guarantees >= 1/2)")
