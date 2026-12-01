"""shorten.py FILE i j : keep words with symbol != j at coordinate i, then delete coordinate i."""
import sys
words = open(sys.argv[1]).read().split()
i, j = int(sys.argv[2]), sys.argv[3]
for w in words:
    if w[i] != j:
        print(w[:i] + w[i+1:])
