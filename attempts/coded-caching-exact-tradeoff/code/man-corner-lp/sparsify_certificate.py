"""Find a sparse dual certificate for  R + a*M >= b  (given a, b) in the reduced
LP of caching_lp.py, by minimising (iteratively reweighted) total weight of the
elemental inequalities, then write it in the format of make_certificate.py.

Usage: python3 sparsify_certificate.py N K "d1;d2" a b out.json
"""
import json
import sys
from fractions import Fraction as Fr

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

from caching_lp import CachingLP
from make_certificate import exact_repair


def main():
    N, K = int(sys.argv[1]), int(sys.argv[2])
    D = [tuple(int(c) - 1 for c in s) for s in sys.argv[3].split(";")]
    a, b = Fr(sys.argv[4]), Fr(sys.argv[5])
    out = sys.argv[6]
    L = CachingLP(N, K, D)
    L.solve(1.0)  # builds A_ub, A_eq
    A = L.A_ub.tocsr()
    lab = L.ub_labels
    nI, nv = A.shape
    nE = L.A_eq.shape[0]
    # dual variables: y (nI, >=0), z (nE, free), w (nv-1 class nonneg, >=0)
    # stationarity on class vars and R:  -A^T y + Aeq^T z + [w;0] = e_R
    # cache multipliers sum = a ; value: sum_t z_t b_eq_t = b  (cache rows have b_ub = M)
    is_cache = np.array([l[0] == "cache" for l in lab])
    is_elem = np.array([l[0] == "elem" for l in lab])
    Aeq_rows = []
    blocks = sp.hstack([-A.T, sp.csr_matrix(L.A_eq.T), sp.vstack([sp.identity(nv - 1), sp.csr_matrix((1, nv - 1))])])
    rhs = np.zeros(nv); rhs[-1] = 1
    row_a = np.concatenate([is_cache.astype(float), np.zeros(nE), np.zeros(nv - 1)])
    row_b = np.concatenate([np.zeros(nI), L.b_eq, np.zeros(nv - 1)])
    Aeq = sp.vstack([blocks, sp.csr_matrix(row_a), sp.csr_matrix(row_b)]).tocsr()
    beq = np.concatenate([rhs, [float(a), float(b)]])
    bounds = [(0, None)] * nI + [(None, None)] * nE + [(0, None)] * (nv - 1)
    wts = np.concatenate([is_elem.astype(float), np.zeros(nE), np.ones(nv - 1)])
    best = None
    for it in range(6):
        res = linprog(wts, A_eq=Aeq, b_eq=beq, bounds=bounds, method="highs")
        assert res.status == 0, res.message
        x = res.x
        supp = int(((x[:nI] > 1e-9) & is_elem).sum())
        print(f"iter {it}: elemental support {supp}, total weight {x[:nI][is_elem].sum():.4f}")
        if best is None or supp < best[0]:
            best = (supp, x.copy())
        wts = np.concatenate([is_elem / (x[:nI] + 1e-3), np.zeros(nE), np.ones(nv - 1) / (x[nI + nE:] + 1e-3)])
    x = best[1]
    y, z, w = exact_repair(L, x[:nI], x[nI:nI + nE], np.concatenate([x[nI + nE:], [0.0]]), fix=(a, b))
    names = L.names
    setnames = lambda m: [names[i] for i in range(L.n) if (m >> i) & 1]
    cert = {"N": N, "K": K, "demands": ["".join(str(c + 1) for c in d) for d in D],
            "claim": {"R_coeff": "1", "M_coeff": str(a), "rhs": str(b)},
            "elemental": [], "nonneg": [], "cache": [], "rate": [], "file_entropy": []}
    for i, v in enumerate(y):
        if not v:
            continue
        kind = lab[i]
        if kind[0] == "elem":
            k_, ii, jj, Km = (int(t) for t in L.ineq_meta[kind[1]])
            if k_ == 1:
                cert["elemental"].append({"type": "H(i|rest)", "i": names[ii], "rest": setnames(Km), "weight": str(v)})
            else:
                cert["elemental"].append({"type": "I(i;j|K)", "i": names[ii], "j": names[jj], "K": setnames(Km), "weight": str(v)})
        elif kind[0] == "cache":
            cert["cache"].append({"Z": names[N + kind[1]], "weight": str(v)})
        elif kind[0] == "rate":
            cert["rate"].append({"X": names[N + K + kind[1]], "weight": str(v)})
    for c_, v in enumerate(w):
        if v:
            cert["nonneg"].append({"set": setnames(int(L.rep[c_])), "weight": str(v)})
    for t, v in enumerate(z):
        if v:
            cert["file_entropy"].append({"set": setnames(int(L.rep[L.eq_labels[t]])), "weight": str(v)})
    with open(out, "w") as f:
        json.dump(cert, f, indent=1)
    print("written", out, {k: len(v) for k, v in cert.items() if isinstance(v, list)})


if __name__ == "__main__":
    main()
