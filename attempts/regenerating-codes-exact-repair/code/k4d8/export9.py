"""Exact rational Shannon dual certificate extraction for (n,k,n-1) LPs built by
build_hybrid9.cpp (128-bit orbit masks).  Usage:
    python3 export9.py PREFIX WA WB RHS OUT.json
Writes a certificate whose terms are explicit elemental inequalities on the
ORIGINAL labelled variables (masks, not orbit ids), checked by verify9.py."""
import json, sys, time, struct
from fractions import Fraction
from math import gcd
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

def exact_rational_solve(rows, ncols, b):
    """Sparse Gauss-Jordan over Q. rows: list of dict col->int; returns u or None."""
    R = [({c: Fraction(v) for c, v in r.items() if v}, Fraction(bi)) for r, bi in zip(rows, b)]
    piv_of = {}
    done = []
    for (r, bi) in R:
        r = dict(r)
        # reduce by existing pivots
        changed = True
        for c in list(r.keys()):
            pass
        for (pc, (pr, pb)) in list(piv_of.items()):
            if pc in r and r[pc] != 0:
                f = r[pc]
                for c2, v2 in pr.items():
                    nv = r.get(c2, 0) - f * v2
                    if nv: r[c2] = nv
                    else: r.pop(c2, None)
                bi = bi - f * pb
        if not r:
            if bi != 0: return None
            continue
        pc = min(r.keys())
        s = r[pc]
        r = {c: v / s for c, v in r.items()}; bi = bi / s
        # eliminate pc from existing pivot rows
        for qc, (qr, qb) in list(piv_of.items()):
            if pc in qr:
                f = qr[pc]
                for c2, v2 in r.items():
                    nv = qr.get(c2, 0) - f * v2
                    if nv: qr[c2] = nv
                    else: qr.pop(c2, None)
                piv_of[qc] = (qr, qb - f * bi)
        piv_of[pc] = (r, bi)
    u = [Fraction(0)] * ncols
    for pc, (r, bi) in piv_of.items():
        u[pc] = bi
    return u

def main(prefix, wa, wb, rhs, out):
    t0 = time.time()
    n, k, nk, ns, empty_id, full_id, node_id, edge_id, nm = map(int, open(prefix + "_meta.txt").read().split())
    raw = np.fromfile(prefix + "_orbits.bin", dtype=np.uint64).reshape(-1, 2)
    orbits = [int(lo) | (int(hi) << 64) for lo, hi in raw]
    ineqs = np.fromfile(prefix + "_ineqs.bin", dtype=np.int32).reshape(-1, 4)
    monos = np.fromfile(prefix + "_monos.bin", dtype=np.int32).reshape(-1, 2)
    wit = open(prefix + "_witness.bin", "rb").read(); assert len(wit) == ns * 24
    rs, rm = np.arange(ns), np.arange(ns, ns + nm)
    rows = np.concatenate([rs, rs, rs, rs, rm, rm])
    cols = np.concatenate([ineqs[:, 0], ineqs[:, 3], ineqs[:, 1], ineqs[:, 2], monos[:, 0], monos[:, 1]])
    data = np.concatenate([np.ones(2 * ns), -np.ones(2 * ns), np.ones(nm), -np.ones(nm)])
    A_ub = coo_matrix((data, (rows, cols)), shape=(ns + nm, nk)).tocsc()
    c = np.zeros(nk); c[node_id] = wa; c[edge_id] = wb
    bnd = [(0.0, 1.0)] * nk; bnd[empty_id] = (0, 0); bnd[full_id] = (1, 1)
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(ns + nm), bounds=bnd, method="highs-ipm")
    print("primal", res.fun, time.time() - t0, flush=True)
    assert abs(res.fun - rhs) < 1e-6
    slack = -(A_ub @ res.x)
    keep = [j for j in range(nk) if j != empty_id]
    rmap = {o: i for i, o in enumerate(keep)}
    beq = np.zeros(len(keep)); beq[rmap[node_id]] = -wa; beq[rmap[edge_id]] = -wb; beq[rmap[full_id]] = rhs
    A_eq = A_ub.T.tocsc()[keep, :]
    cand = np.where(slack <= 1e-6)[0]
    print("candidate cols", len(cand), flush=True)
    rd = linprog(np.ones(len(cand)), A_eq=A_eq[:, cand].tocsc(), b_eq=beq, bounds=(0, None), method="highs-ds")
    assert rd.success, rd.message
    loc = np.where(rd.x > 1e-10)[0]; supp = cand[loc]
    print("dual support", len(supp), time.time() - t0, flush=True)
    sub = A_eq[:, supp].tocsr()
    rows_l, b_l = [], []
    for i in range(sub.shape[0]):
        st, en = sub.indptr[i], sub.indptr[i + 1]
        if st == en and beq[i] == 0: continue
        rows_l.append({int(j): int(round(v)) for j, v in zip(sub.indices[st:en], sub.data[st:en])})
        b_l.append(int(round(beq[i])))
    u = None
    for D in (10**2, 10**4, 10**6):
        cand_u = [Fraction(float(rd.x[i])).limit_denominator(D) for i in loc]
        if all(sum(v * cand_u[j] for j, v in r.items()) == bi for r, bi in zip(rows_l, b_l)):
            u = cand_u; break
    if u is None:
        print("exact solve", len(rows_l), "x", len(supp), flush=True)
        u = exact_rational_solve(rows_l, len(supp), b_l)
        assert u is not None
    assert all(q >= 0 for q in u), "negative exact dual"
    den = 1
    for q in u: den = den * q.denominator // gcd(den, q.denominator)
    sys.path.insert(0, __import__("os").path.dirname(__file__))
    from verify9 import make_ops
    close, canon, _, _ = make_ops(n, k)
    terms_sub, terms_mono = [], []
    for q, r in zip(u, supp):
        if q == 0: continue
        w = int(q * den)
        if r < ns:
            lo, hi, a, b = struct.unpack_from("<QQii", wit, int(r) * 24)
            terms_sub.append([w, str(lo | (hi << 64)), a, b])
        else:
            m0, m1 = monos[r - ns]
            X, tgt = orbits[m0], canon(orbits[m1])
            v = next(v for v in range(n * n) if not (X >> v & 1) and canon(X | 1 << v) == tgt)
            terms_mono.append([w, str(X), v])
    json.dump({"n": n, "k": k, "w_alpha": wa, "w_beta": wb, "rhs": rhs, "denominator": den,
               "sub": terms_sub, "mono": terms_mono}, open(out, "w"))
    print("wrote", out, len(terms_sub), len(terms_mono), "den", den, time.time() - t0)

if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5])
