# all binary linear codes of length n given by parity-check matrices in a canonical-ish form:
# H = [I_r | A]; enumerate all A (r x k) -> covers every code up to coordinate permutation.
import sys, itertools
n, r = int(sys.argv[1]), int(sys.argv[2])
k = n - r
cols = list(range(1, 1 << r))
# columns of A as a nondecreasing multiset of nonzero vectors (permutation of the last k coords)
cnt = 0
for A in itertools.combinations_with_replacement(cols, k):
    h = [1 << t for t in range(r)] + list(A)
    print(f"e{cnt} {n} {r} " + " ".join(map(str, h)) + " 0")
    cnt += 1
