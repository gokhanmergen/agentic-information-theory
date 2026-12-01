"""Haemers-type minrank upper bound for the Sperner capacity, exhaustive over GF(p), p prime.

Usage: python3 kov_minrank.py BOUNDS.json OUT.json [p1 p2 ...]     (default primes 2 3)

For a digraph D on [n] (arc (u,v) = "u distinguishable from v"), a matrix M over a field with
  M_vv != 0 for all v,   M_uv = 0 whenever (u, v) is an arc,   M_uv arbitrary otherwise,
gives C(D) <= rank M: on a Sperner code S in V^k every ordered pair x != y has a coordinate
with (x_i, y_i) an arc, so the submatrix of the k-fold tensor power indexed by S is diagonal
with nonzero diagonal, |S| <= (rank M)^k.  Rows may be scaled, so WLOG M_vv = 1.

For every class whose cheap bounds (kov_bounds.py) leave a gap and whose lower bound lo is an
integer, search all such M over GF(p) for one of rank <= lo.  Batched Gaussian elimination
mod p in numpy.  Writes, per class, the certificate found (or none).
"""
import json, sys
import numpy as np


def pairs(n):
    return [(u, v) for u in range(n) for v in range(n) if u != v]


def batched_rank_mod_p(M, p):
    """M: (B, n, n) int64 array mod p. Returns ranks (B,)."""
    M = M.copy() % p
    B, n, _ = M.shape
    rank = np.zeros(B, dtype=np.int64)
    inv = np.zeros(p, dtype=np.int64)
    for a in range(1, p):
        inv[a] = pow(a, p - 2, p)
    rows_done = np.zeros((B, n), dtype=bool)
    ar = np.arange(B)
    for col in range(n):
        cand = (M[:, :, col] != 0) & ~rows_done
        has = cand.any(axis=1)
        piv = np.argmax(cand, axis=1)
        idx = ar[has]
        pr = piv[has]
        prow = M[idx, pr, :] * inv[M[idx, pr, col]][:, None] % p
        M[idx, pr, :] = prow
        f = M[idx, :, col].copy()
        f[np.arange(len(idx)), pr] = 0
        M[idx] = (M[idx] - f[:, :, None] * prow[:, None, :]) % p
        rows_done[idx, pr] = True
        rank[idx] += 1
    return rank


def search(n, E, p, target, chunk=1 << 18):
    free = [(u, v) for (u, v) in pairs(n) if (u, v) not in E]
    F = len(free)
    total = p ** F
    base = np.eye(n, dtype=np.int64)
    for start in range(0, total, chunk):
        codes = np.arange(start, min(total, start + chunk), dtype=np.int64)
        M = np.broadcast_to(base, (len(codes), n, n)).copy()
        c = codes.copy()
        for (u, v) in free:
            M[:, u, v] = c % p
            c //= p
        r = batched_rank_mod_p(M, p)
        hit = np.nonzero(r <= target)[0]
        if len(hit):
            return M[hit[0]].tolist(), int(r[hit[0]])
    return None, None


if __name__ == "__main__":
    R = json.load(open(sys.argv[1]))
    primes = [int(a) for a in sys.argv[3:]] or [2, 3]
    out = []
    for r in R:
        if r["up"] <= r["lo"] + 1e-9 or abs(r["lo"] - round(r["lo"])) > 1e-9:
            continue
        n, mask, lo = r["n"], r["mask"], int(round(r["lo"]))
        E = {pq for k, pq in enumerate(pairs(n)) if mask >> k & 1}
        rec = dict(n=n, mask=mask, lo=lo, up=r["up"], cert=None)
        for p in primes:
            M, rk = search(n, E, p, lo)
            if M is not None:
                rec["cert"] = dict(p=p, M=M, rank=rk)
                break
        out.append(rec)
        print(n, mask, lo, r["up"], "->", "settled over GF(%d)" % rec["cert"]["p"] if rec["cert"] else "OPEN", flush=True)
    json.dump(out, open(sys.argv[2], "w"))
    print("integer-lower-bound gap classes:", len(out), " settled:", sum(o["cert"] is not None for o in out))
