"""Independent brute-force check of the concatenation rate of an inner code.

Usage: python3 check_pi.py FILE [FILE ...]
FILE: one codeword per line over {0,1,2,3}, optionally followed by a positive integer
multiplicity (default 1); '#' starts a comment. The distribution P puts mass
proportional to the multiplicity on each word.

Computes EXACTLY (rational arithmetic) pi(P) = Pr[4 i.i.d. draws X1..X4 ~ P are separated],
i.e. some coordinate t has {X1_t,X2_t,X3_t,X4_t} = {0,1,2,3}, by enumerating every ordered
4-tuple of words. Draws that coincide are never separated. Prints pi, the rate
R = log2(1/(1-pi)) / (3n) (random outer code + expurgation), and R minus the Xing-Yuan value.
"""
import sys, math
from fractions import Fraction
import numpy as np

XY = math.log2(1 / (1 - Fraction(1100 * 24, 16 ** 4))) / 15


def load(path):
    words, mult = [], []
    for line in open(path):
        line = line.split('#', 1)[0].split()
        if not line:
            continue
        words.append(line[0]); mult.append(int(line[1]) if len(line) > 1 else 1)
    return words, mult


def main():
    for path in sys.argv[1:]:
        words, mult = load(path)
        n = len(words[0])
        assert all(len(w) == n and set(w) <= set('0123') for w in words)
        assert len(set(words)) == len(words), 'repeated word: use multiplicities'
        A = np.array([[int(ch) for ch in w] for w in words], dtype=np.int64)
        m = np.array(mult, dtype=object)
        K = len(words)
        onehot = (1 << A)                       # symbol s -> bit s
        num = 0                                 # sum of m_a m_b m_c m_d over separated ordered tuples
        for a in range(K):
            for b in range(K):
                ab = onehot[a] | onehot[b]      # n-vector of symbol sets
                abc = ab[None, :] | onehot      # K x n
                # for each c, d: separated iff some coordinate has all 4 bits set
                for c in range(K):
                    full = (abc[c][None, :] | onehot) == 15     # K x n
                    sep = full.any(axis=1)
                    if sep.any():
                        num += int(mult[a] * mult[b] * mult[c]) * int(np.dot(sep.astype(np.int64), np.array(mult, dtype=np.int64)))
        tot = sum(mult) ** 4
        pi = Fraction(num, tot)
        R = math.log2(1 / (1 - pi)) / (3 * n)
        print(f'{path}: n={n} words={K} total_mult={sum(mult)} pi={pi} = {float(pi):.12f}  '
              f'R={R:.10f}  R-XY={R - XY:+.3e}')


if __name__ == '__main__':
    main()
