"""Exact M_del(n,t) near the Plotkin end n = 2t+s, s in {2,3,4}, and a check of the
5-word construction {0^n, 1^n, 0^{m+1}1^m, 1^m 0^{m+1}, (01)^m 0} for n = 2m+1.

M_del(n,t) = max size of C in {0,1}^n with LCS(x,y) < n - t for all distinct x,y.
Method: plotkin_window_compat.c (bit-parallel LCS, Hyyro 2004; cross-checked against the
textbook DP for all pairs with n <= 9) lists the compatible pairs; networkx max_weight_clique
(exact branch and bound) gives the maximum clique.
Usage (from repo root):  python3 attempts/edit-distance-code-capacity/code/plotkin_window_table.py
Runtime: about 2-4 minutes, dominated by (13,5) and (12,4).
"""
import os, subprocess, sys
import networkx as nx

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "plotkin_window_compat.bin")
subprocess.run(["cc", "-O2", "-o", BIN, os.path.join(HERE, "plotkin_window_compat.c")], check=True)

def lcs(a, b):
    prev = [0] * (len(b) + 1)
    for x in a:
        cur = [0]
        for j, y in enumerate(b):
            cur.append(prev[j] + 1 if x == y else max(prev[j + 1], cur[j]))
        prev = cur
    return prev[-1]

def mdel(n, t):
    out = subprocess.run([BIN, str(n), str(t)], capture_output=True, text=True, check=True).stdout
    G = nx.Graph(); G.add_nodes_from(range(2 ** n))
    for line in out.splitlines():
        a, b = map(int, line.split()); G.add_edge(a, b)
    c, _ = nx.max_weight_clique(G, weight=None)
    words = ["".join(str((x >> i) & 1) for i in range(n)) for x in sorted(c)]
    # independent re-check of the witness with the DP LCS
    assert all(lcs(u, v) < n - t for i, u in enumerate(words) for v in words[i + 1:])
    return len(c), words

CASES = [(4, 1), (6, 2), (8, 3), (10, 4), (12, 5),          # s = 2  (Theorem: 4)
         (5, 1), (7, 2), (9, 3), (11, 4), (13, 5),          # s = 3
         (6, 1), (8, 2), (10, 3), (12, 4)]                  # s = 4
for n, t in CASES:
    k, w = mdel(n, t)
    print(f"n={n:2d} t={t} s=n-2t={n-2*t}  M_del={k}  witness={w}", flush=True)

for m in range(1, 41):
    n = 2 * m + 1
    W = ["0" * n, "1" * n, "0" * (m + 1) + "1" * m, "1" * m + "0" * (m + 1), "01" * m + "0"]
    assert len(set(W)) == 5 and all(len(x) == n for x in W)
    assert max(lcs(u, v) for i, u in enumerate(W) for v in W[i + 1:]) == m + 1
print("5-word odd construction: max pairwise LCS = m+1 for m = 1..40  OK")
