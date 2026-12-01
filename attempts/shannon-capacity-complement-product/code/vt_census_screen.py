"""Stage 1 screen of the Holt-Royle census of vertex-transitive graphs (n = 10..27).

For each VT graph G we compute alpha(G) (exact, networkx max clique of the complement)
and a numerical Lovasz theta(G).  Because G is vertex-transitive, theta(G) theta(Gbar) = n
(Lovasz 1979, Thm 8), so Theta(G) Theta(Gbar) < n can only be certified by a fitting matrix
of rank < theta on at least one side (two minrank bounds over the *same* field multiply to
>= n by the Hadamard-product argument).  A graph is a CANDIDATE iff some integer r satisfies
alpha(G) <= r < theta(G) - 1e-6.

Usage: python3 vt_census_screen.py <census_dir> <n> [<n> ...]  > out.tsv
census_dir contains n<N>/alltrans<N>_k=XX.gz (graph6 lines), from
https://zenodo.org/records/4010122  (Holt & Royle, arXiv:1811.09015).
"""
import gzip
import glob
import math
import os
import sys
from multiprocessing import Pool

import networkx as nx
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cplib import theta  # noqa: E402


def work(item):
    n, k, idx, g6 = item
    G = nx.from_graph6_bytes(g6.encode())
    A = nx.to_numpy_array(G, dtype=np.int64, nodelist=range(n))
    # alpha(G) = omega(complement)
    alpha = max(len(c) for c in nx.find_cliques(nx.complement(G))) if n else 0
    th = theta(A) if 0 < k < n - 1 else (1.0 if k == n - 1 else float(n))
    cand = math.ceil(th - 1e-6) - 1 >= alpha
    return (n, k, idx, alpha, th, cand, g6)


def items(cdir, n):
    for f in sorted(glob.glob(os.path.join(cdir, f"n{n}", f"alltrans{n}_k=*.gz"))):
        k = int(f.split("k=")[1].split(".")[0])
        with gzip.open(f, "rt") as fh:
            for i, line in enumerate(fh):
                line = line.strip()
                if line:
                    yield (n, k, i, line)


if __name__ == "__main__":
    cdir = sys.argv[1]
    ns = [int(x) for x in sys.argv[2:]]
    with Pool(9) as pool:
        for n in ns:
            for r in pool.imap_unordered(work, items(cdir, n), chunksize=8):
                n_, k, i, a, th, cand, g6 = r
                print(f"{n_}\t{k}\t{i}\t{a}\t{th:.6f}\t{int(cand)}\t{g6}", flush=True)
