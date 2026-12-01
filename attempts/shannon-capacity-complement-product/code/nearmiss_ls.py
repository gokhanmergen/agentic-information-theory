"""Stage 3: C local search (ls_minrank.c) on the 'near-miss' VT graphs with n <= 23, i.e. those whose
best stage-2 algebra rank equals ceil(theta).  Target rank t = ceil(theta) - 1 over F_2, F_3, F_5
(skipped when q^t > 20000).  60000 iterations x 2 restarts each.
Usage: cc -O2 -o ls_minrank ls_minrank.c -lm && python3 nearmiss_ls.py stage2_alg.txt > nearmiss_ls.txt"""
import math, os, subprocess, sys
from multiprocessing import Pool
import networkx as nx
import numpy as np

BIN = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ls_minrank")


def ls(A, q, r, iters=60000, seed=1, restarts=2):
    n = len(A)
    inp = f"{n} {q} {r} {iters} {seed} {restarts}\n" + "\n".join(" ".join(map(str, row)) for row in A)
    out = subprocess.run([BIN], input=inp, capture_output=True, text=True).stdout
    return "FOUND" if out.startswith("FOUND") else out.strip()


def work(r):
    n, k, idx, a, th, g6 = r
    A = nx.to_numpy_array(nx.from_graph6_bytes(g6.encode()), dtype=int, nodelist=range(n))
    t = math.ceil(th - 1e-6) - 1
    out = [(q, ls(A, q, t, seed=idx + q)) for q in (2, 3, 5) if q ** t <= 20000]
    return n, k, idx, a, th, t, out


if __name__ == "__main__":
    rows = []
    for line in open(sys.argv[1]):
        f = line.rstrip("\n").split("\t")
        n, th, b = int(f[1]), float(f[5]), int(f[6])
        if n <= 23 and b <= math.ceil(th - 1e-6):
            rows.append((n, int(f[2]), int(f[3]), int(f[4]), th, f[8]))
    with Pool(9) as p:
        for o in p.imap_unordered(work, rows):
            print("HIT" if any(x[1] == "FOUND" for x in o[6]) else "-", *o, flush=True)
