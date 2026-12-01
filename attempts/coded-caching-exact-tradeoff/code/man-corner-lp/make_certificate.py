"""Solve the symmetry-reduced Shannon LP at one (N, K, D, M), extract the dual
solution, convert it to exact rationals, check it exactly in the reduced
(class) space, and write a raw certificate (JSON) that check_certificate.py
verifies independently.

The certificate proves an inequality  R + a*M >= b  valid for every code
(the multiplier a is the total dual weight of the cache constraints).

Usage:
  python3 make_certificate.py N K M "d1;d2;..." out.json
  demands are 1-based strings, e.g. "1123" for d = (1,1,2,3).
"""
import json
import sys
from fractions import Fraction as Fr

import numpy as np

from caching_lp import CachingLP


def rationalize(x, den=10 ** 6):
    return Fr(x).limit_denominator(den)


def exact_repair(L, y, z, w, tol=1e-9, fix=None):
    """Exact rational dual on the numerical support: unknowns are the support
    multipliers y_S, all z, support w_S; equations are stationarity
    -A_ub^T y + A_eq^T z + w = c.  Free variables of the reduced row echelon
    form are fixed at their rationalised numerical values and pivots solved
    exactly; nonnegativity is then asserted."""
    nv = L.m + 1
    A = L.A_ub.tocsc()
    Sy = [i for i in range(len(y)) if y[i] > tol]
    Sw = [c for c in range(len(w)) if w[c] > tol]
    cols = []   # (kind, index, numeric value, column as dict row->Fraction)
    Acsr = L.A_ub.tocsr()
    for i in Sy:
        row = Acsr.getrow(i)
        cols.append(("y", i, y[i], {int(c): -Fr(v).limit_denominator(1000) for c, v in zip(row.indices, row.data)}))
    for t in range(L.A_eq.shape[0]):
        cols.append(("z", t, z[t], {int(c): Fr(L.A_eq[t, c]).limit_denominator(1000) for c in np.nonzero(L.A_eq[t])[0]}))
    for c in Sw:
        cols.append(("w", c, w[c], {c: Fr(1)}))
    ncol = len(cols)
    rows = [[Fr(0)] * (ncol + 1) for _ in range(nv)]
    for j, (_, _, _, col) in enumerate(cols):
        for r, v in col.items():
            rows[r][j] += v
    rows[nv - 1][ncol] = Fr(1)
    if fix is not None:   # also impose  sum(cache y) = a  and  z . b_eq = b
        a_, b_ = fix
        ra = [Fr(0)] * (ncol + 1)
        rb = [Fr(0)] * (ncol + 1)
        for j, (kind, idx, _, _) in enumerate(cols):
            if kind == "y" and L.ub_labels[idx][0] == "cache":
                ra[j] = Fr(1)
            if kind == "z":
                rb[j] = Fr(L.b_eq[idx]).limit_denominator(1000)
        ra[ncol], rb[ncol] = Fr(a_), Fr(b_)
        rows += [ra, rb]
        nv += 2
    # RREF
    piv = []
    r = 0
    for j in range(ncol):
        p = next((i for i in range(r, nv) if rows[i][j] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = 1 / rows[r][j]
        rows[r] = [v * inv for v in rows[r]]
        for i in range(nv):
            if i != r and rows[i][j] != 0:
                f = rows[i][j]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        piv.append(j)
        r += 1
    for i in range(r, nv):
        assert rows[i][ncol] == 0, "stationarity system inconsistent on this support"
    free = [j for j in range(ncol) if j not in piv]
    val = [None] * ncol
    for j in free:
        val[j] = Fr(cols[j][2]).limit_denominator(10 ** 4)
        if cols[j][0] != "z" and abs(val[j]) < Fr(1, 10 ** 8):
            val[j] = Fr(0)
    for i, j in enumerate(piv):
        val[j] = rows[i][ncol] - sum(rows[i][k] * val[k] for k in free)
    yq = [Fr(0)] * len(y)
    zq = [Fr(0)] * len(z)
    wq = [Fr(0)] * len(w)
    for (kind, idx, _, _), v in zip(cols, val):
        if kind == "y":
            assert v >= 0, ("negative multiplier", v)
            yq[idx] = v
        elif kind == "z":
            zq[idx] = v
        else:
            assert v >= 0
            wq[idx] = v
    return yq, zq, wq


def main():
    N, K = int(sys.argv[1]), int(sys.argv[2])
    M = Fr(sys.argv[3])
    D = [tuple(int(c) - 1 for c in s) for s in sys.argv[4].split(";")]
    out = sys.argv[5]
    L = CachingLP(N, K, D, verbose=True)
    R, res = L.solve(float(M))
    print("LP optimum R =", R)
    y = -res.ineqlin.marginals       # >= 0 multipliers of A_ub x <= b_ub
    z = res.eqlin.marginals          # free multipliers of A_eq x = b_eq
    w = res.lower.marginals          # >= 0 multipliers of x >= 0
    for den in (10 ** 3, 10 ** 4, 10 ** 6):
        yq = [rationalize(v, den) if v > 1e-10 else Fr(0) for v in y]
        zq = [rationalize(v, den) for v in z]
        wq = [rationalize(v, den) if v > 1e-10 else Fr(0) for v in w]
        # exact stationarity:  c = -A_ub^T y + A_eq^T z + w
        nv = L.m + 1
        lhs = [Fr(0)] * nv
        A = L.A_ub.tocoo()
        for r_, c_, v_ in zip(A.row, A.col, A.data):
            if yq[r_]:
                lhs[c_] -= yq[r_] * Fr(v_).limit_denominator(1000)
        for t, row in enumerate(L.A_eq):
            for c_ in np.nonzero(row)[0]:
                lhs[c_] += zq[t] * Fr(row[c_]).limit_denominator(1000)
        for c_ in range(nv):
            lhs[c_] += wq[c_]
        target = [Fr(0)] * nv
        target[nv - 1] = Fr(1)
        if lhs == target:
            break
    else:
        print("plain rationalisation failed; solving exactly on the dual support")
        yq, zq, wq = exact_repair(L, y, z, w)
    lab = L.ub_labels
    a = sum((yq[i] for i in range(len(yq)) if lab[i][0] == "cache"), Fr(0))
    b = sum((zq[t] * Fr(L.b_eq[t]).limit_denominator(1000) for t in range(len(zq))), Fr(0))
    print(f"certified (class space): R + {a} M >= {b};  at M={M}: R >= {b - a * M}")
    names = L.names

    def setnames(mask):
        return [names[i] for i in range(L.n) if (mask >> i) & 1]

    cert = {
        "N": N, "K": K,
        "demands": ["".join(str(x + 1) for x in d) for d in D],
        "claim": {"R_coeff": "1", "M_coeff": str(a), "rhs": str(b)},
        "elemental": [], "nonneg": [], "cache": [], "rate": [], "file_entropy": [],
    }
    for i, v in enumerate(yq):
        if not v:
            continue
        kind = lab[i]
        if kind[0] == "elem":
            k_, ii, jj, Km = (int(x) for x in L.ineq_meta[kind[1]])
            if k_ == 1:
                cert["elemental"].append({"type": "H(i|rest)", "i": names[ii],
                                          "rest": setnames(Km), "weight": str(v)})
            else:
                cert["elemental"].append({"type": "I(i;j|K)", "i": names[ii], "j": names[jj],
                                          "K": setnames(Km), "weight": str(v)})
        elif kind[0] == "cache":
            cert["cache"].append({"Z": names[N + kind[1]], "weight": str(v)})
        elif kind[0] == "rate":
            cert["rate"].append({"X": names[N + K + kind[1]], "weight": str(v)})
    for c_, v in enumerate(wq[:-1]):
        if v:
            cert["nonneg"].append({"set": setnames(int(L.rep[c_])), "weight": str(v)})
    for t, v in enumerate(zq):
        if v:
            cert["file_entropy"].append({"set": setnames(int(L.rep[L.eq_labels[t]])),
                                         "weight": str(v)})
    with open(out, "w") as f:
        json.dump(cert, f, indent=1)
    print("support sizes:", {k: len(v) for k, v in cert.items() if isinstance(v, list)})
    print("written", out)


if __name__ == "__main__":
    main()
