"""Print all codewords of the F3-linear code spanned by the given generator rows."""
import sys, itertools
rows = [[int(c) for c in r] for r in sys.argv[1:]]
n = len(rows[0])
for coef in itertools.product(range(3), repeat=len(rows)):
    print("".join(str(sum(c * r[i] for c, r in zip(coef, rows)) % 3) for i in range(n)))
