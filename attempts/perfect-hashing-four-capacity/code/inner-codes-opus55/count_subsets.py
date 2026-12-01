"""Second, simpler check for uniform inner codes (distinct words, equal weights):
count separated 4-subsets S by a plain loop, then pi = 24 S / M^4 (ordered i.i.d. draws;
tuples with a repeated word are never separated).  Usage: python3 count_subsets.py FILE..."""
import sys, itertools, math
from fractions import Fraction
for path in sys.argv[1:]:
    W = [l.split('#')[0].split()[0] for l in open(path) if l.split('#')[0].strip()]
    n, M = len(W[0]), len(W)
    S = sum(1 for q in itertools.combinations(W, 4)
            if any(len({w[t] for w in q}) == 4 for t in range(n)))
    pi = Fraction(24 * S, M ** 4)
    print(f'{path}: n={n} M={M} separated 4-subsets S={S} of {math.comb(M,4)}; pi={pi}; '
          f'R={math.log2(1/(1-pi))/(3*n):.10f}')
