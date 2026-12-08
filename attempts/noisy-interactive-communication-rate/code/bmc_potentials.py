"""Max over reachable states S and one-round actions of the expected one-round increase of
candidate progress potentials (zero-error, noiseless BMC, uniform random tree, depth T):
  entropy potential  Phi = H(tau|x,state)+H(tau|y,state)   (reported as expected DROP)
  min-prefix         E min(k_A,k_B),  mean-prefix  E (k_A+k_B)/2
A converse 'rate <= 1' via any of these would need the maximum to be <= 1."""
import sys, math; from collections import Counter; from bmc_tree import build, splits
T = int(sys.argv[1]); Xs, Ys, P, TAU = build(T)
def H(c):
    n = sum(c.values()); return -sum(v / n * math.log2(v / n) for v in c.values())
def pots(S):
    rows, cols = {}, {}
    for p in S: rows.setdefault(p[0], []).append(TAU[p]); cols.setdefault(p[1], []).append(TAU[p])
    n = len(S)
    ent = sum(len(v) / n * H(Counter(v)) for v in rows.values()) + sum(len(v) / n * H(Counter(v)) for v in cols.values())
    def lcp(ts):
        k = 0
        while k < T and all(t[k] == ts[0][k] for t in ts): k += 1
        return k
    kr = {i: lcp(v) for i, v in rows.items()}; kc = {j: lcp(v) for j, v in cols.items()}
    return (-ent, sum(min(kr[i], kc[j]) for i, j in S) / n, sum(kr[i] + kc[j] for i, j in S) / (2 * n))
root = frozenset(P); seen = {root}; stack = [root]; best = [-9] * 3; arg = [None] * 3
while stack:
    S = stack.pop(); n = len(S); ph = pots(S)
    for act, S1, S0 in splits(S):
        p1, p0 = pots(S1), pots(S0)
        for q in range(3):
            d = len(S1) / n * p1[q] + len(S0) / n * p0[q] - ph[q]
            if d > best[q] + 1e-12: best[q] = d; arg[q] = (sorted(S), act)
        for c in (S0, S1):
            if c not in seen: seen.add(c); stack.append(c)
print(f"T={T} reachable states={len(seen)}")
for name, b, a in zip(("entropy drop", "min-prefix gain", "mean-prefix gain"), best, arg):
    print(f"  max expected {name}: {b:.6f}   at state {a[0]}  actions {a[1]}")
