"""Puncturing X24 (Holt-Royle alltrans24_k=07, index 54): F2-ranks of all principal submatrices of
(A+I) mod 2 on 20..23 vertices, and min theta(Xbar[W]) over all W with |W| = 22, 21."""
import itertools
from collections import Counter
from multiprocessing import Pool
import networkx as nx
import numpy as np
from cplib import complement, rank_mod_p, theta

X24 = "WsaCC@OIHHCSGWK?H@yGmOep@\\B???^AC]AEFPA_uOcAyCO"
A = nx.to_numpy_array(nx.from_graph6_bytes(X24.encode()), dtype=np.int64, nodelist=range(24))
n = 24
M = (A + np.eye(n, dtype=np.int64)) % 2
Ab = complement(A)


def th(D):
    W = [v for v in range(n) if v not in D]
    return theta(Ab[np.ix_(W, W)]), D


if __name__ == "__main__":
    B = []
    for row in M:
        if rank_mod_p(np.array(B + [row]), 2) > len(B):
            B.append(row)
    cw = (np.array(list(itertools.product(range(2), repeat=len(B)))) @ np.array(B)) % 2
    print("weight distribution of the F2 row space:", sorted(Counter(cw.sum(1).tolist()).items()))
    for m in (23, 22, 21, 20):
        print(m, dict(Counter(rank_mod_p(M[np.ix_(W, W)], 2) for W in
                              ([v for v in range(n) if v not in D] for D in itertools.combinations(range(n), n - m)))))
    for m in (22, 21):
        with Pool(4) as p:
            res = sorted(p.map(th, list(itertools.combinations(range(n), n - m))))
        print(m, "min theta(Xbar[W]) =", res[0], " need <", m / 8)
