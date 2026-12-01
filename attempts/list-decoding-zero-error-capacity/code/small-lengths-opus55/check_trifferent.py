"""Independent brute-force checker for trifferent codes.

Usage: python3 check_trifferent.py FILE [FILE ...]
Each FILE contains codewords as strings over {0,1,2}, separated by whitespace;
lines starting with '#' are ignored. For each file, checks that all words have
the same length, are pairwise distinct, and that EVERY 3-subset of distinct words
has a coordinate in which the three symbols are pairwise distinct. Prints length,
size, and the number of triples checked. Exit status 1 on any failure.

Deliberately uses only the plain definition (no symmetry, no algebra):
the inner loop is a direct test over all coordinates, vectorised over the third word.
"""
import sys
import numpy as np


def load(path):
    words = []
    with open(path) as f:
        for line in f:
            line = line.split('#', 1)[0]
            words.extend(line.split())
    return words


def check(words):
    n = len(words[0])
    assert all(len(w) == n for w in words), "lengths differ"
    assert all(set(w) <= set("012") for w in words), "bad symbol"
    assert len(set(words)) == len(words), "repeated codeword"
    A = np.array([[int(ch) for ch in w] for w in words], dtype=np.int8)
    M = len(A)
    triples = 0
    for i in range(M):
        for j in range(i + 1, M):
            x, y = A[i], A[j]
            Z = A[j + 1:]
            # pairwise distinct at coordinate t: x!=y, x!=z, y!=z
            rainbow = (x != y)[None, :] & (Z != x[None, :]) & (Z != y[None, :])
            ok = rainbow.any(axis=1)
            triples += len(Z)
            if not ok.all():
                k = j + 1 + int(np.argmin(ok))
                return False, n, M, triples, (words[i], words[j], words[k])
    return True, n, M, triples, None


def main():
    bad = False
    for path in sys.argv[1:]:
        words = load(path)
        ok, n, M, t, wit = check(words)
        if ok:
            assert t == M * (M - 1) * (M - 2) // 6
            print(f"{path}: OK  length {n}, size {M}, all {t} triples trifferent")
        else:
            bad = True
            print(f"{path}: FAIL length {n}, size {M}; non-trifferent triple {wit}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
