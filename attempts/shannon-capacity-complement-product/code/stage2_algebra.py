"""Stage 2 (algebra only): for every stage-1 candidate VT graph, minimise rank over the coherent
(2-WL) algebra over R (commutative case), F_2 and F_3 (exhaustive if <= CAP coefficient vectors,
else CAP random samples).  Prints HIT if some rank < theta(G) - 1e-6.
Usage: python3 stage2_algebra.py screen.tsv [CAP]"""
import os, sys
from multiprocessing import Pool
import networkx as nx
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from algebra_search import best_rank_Fp, best_rank_real_commutative  # noqa: E402

CAP = int(sys.argv[2]) if len(sys.argv) > 2 else 150


def work(row):
    n, k, idx, alpha, th, g6 = row
    A = nx.to_numpy_array(nx.from_graph6_bytes(g6.encode()), dtype=np.int64, nodelist=range(n))
    res = {}
    try:
        rr = best_rank_real_commutative(A)
        res["R"] = int(rr[0]) if rr else None
    except Exception:
        res["R"] = None
    for p in (2, 3):
        (r, _), _ = best_rank_Fp(A, p, max_enum=CAP)
        res[f"F{p}"] = r
    best = min(v for v in res.values() if v is not None)
    return n, k, idx, alpha, th, best, res, g6


if __name__ == "__main__":
    rows = []
    for line in open(sys.argv[1]):
        f = line.rstrip("\n").split("\t")
        if f[5] == "1":
            rows.append((int(f[0]), int(f[1]), int(f[2]), int(f[3]), float(f[4]), f[6]))
    rows.sort()
    with Pool(8) as pool:
        for n, k, idx, a, th, best, res, g6 in pool.imap_unordered(work, rows, chunksize=4):
            tag = "HIT" if best < th - 1e-6 else "-"
            print(f"{tag}\t{n}\t{k}\t{idx}\t{a}\t{th:.4f}\t{best}\t{res}\t{g6}", flush=True)
