"""Self-contained exact rational Shannon dual certificate exporter & verifier
for (n, k, d = n-1) regenerating codes (specifically (7, 5, 6) and (6, 5, 5)).
"""
import json
import os
import struct
import sys
import time
from fractions import Fraction
from itertools import permutations
from math import gcd
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog


class ExactVerifier:
    """Zero-dependency exact verifier for (n, k, n-1) S_n-symmetrized certificates."""
    def __init__(self, n, k):
        self.n = n
        self.k = k
        self.nvars = n * n
        self.full_mask = (1 << self.nvars) - 1
        self.node_bits = (1 << n) - 1
        self.edge_idx = {}
        self.out_mask = [0] * n
        self.in_mask = [0] * n
        idx = n
        for j in range(n):
            for i in range(n):
                if i != j:
                    self.edge_idx[(j, i)] = idx
                    self.out_mask[j] |= (1 << idx)
                    self.in_mask[i] |= (1 << idx)
                    idx += 1
        self.sub_perms = {}
        for u in range(k):
            plist = []
            for pU in permutations(range(u)):
                for pR in permutations(range(u, n)):
                    p = list(pU) + list(pR)
                    vm = [0] * self.nvars
                    for i in range(n):
                        vm[i] = p[i]
                    for (j, i), e in self.edge_idx.items():
                        vm[e] = self.edge_idx[(p[j], p[i])]
                    plist.append(vm)
            self.sub_perms[u] = plist
        self.canon_cache = {0: 0, self.full_mask: self.full_mask}

    def close(self, mask):
        while True:
            prev = mask
            for j in range(self.n):
                if (mask >> j) & 1:
                    mask |= self.out_mask[j]
            for i in range(self.n):
                if not ((mask >> i) & 1) and (mask & self.in_mask[i]) == self.in_mask[i]:
                    mask |= (1 << i)
            if (mask & self.node_bits).bit_count() >= self.k:
                return self.full_mask
            if mask == prev:
                return mask

    def apply_perm(self, mask, vm):
        out = 0
        m = mask
        while m:
            lsb = m & -m
            b = lsb.bit_length() - 1
            out |= (1 << vm[b])
            m ^= lsb
        return out

    def canonical(self, mask):
        mask = self.close(mask)
        if mask in self.canon_cache:
            return self.canon_cache[mask]
        nm = mask & self.node_bits
        u = nm.bit_count()
        p = [0] * self.n
        idx_in, idx_out = 0, u
        for i in range(self.n):
            if (nm >> i) & 1:
                p[i] = idx_in; idx_in += 1
            else:
                p[i] = idx_out; idx_out += 1
        vm0 = [0] * self.nvars
        for i in range(self.n):
            vm0[i] = p[i]
        for (j, i), e in self.edge_idx.items():
            vm0[e] = self.edge_idx[(p[j], p[i])]
        std_m = self.apply_perm(mask, vm0)
        if std_m in self.canon_cache:
            self.canon_cache[mask] = self.canon_cache[std_m]
            return self.canon_cache[std_m]
        best = std_m
        for vm in self.sub_perms[u]:
            pm = self.apply_perm(std_m, vm)
            if pm < best:
                best = pm
        self.canon_cache[std_m] = best
        self.canon_cache[mask] = best
        return best

    def verify_cert(self, cert):
        assert cert["n"] == self.n and cert["k"] == self.k and cert["d"] == self.n - 1
        D = cert["denom"]
        assert D >= 1
        bal = {}
        def add(c, v):
            bal[c] = bal.get(c, Fraction(0)) + v

        node_c = self.canonical(1 << 0)
        edge_c = self.canonical(1 << self.edge_idx[(0, 1)])
        add(node_c, Fraction(cert["w_alpha"]))
        add(edge_c, Fraction(cert["w_beta"]))

        for item in cert["submodularity"]:
            w = Fraction(item["weight"], D)
            assert w > 0
            X, a, b = item["X"], item["a"], item["b"]
            assert 0 <= a < self.nvars and 0 <= b < self.nvars and a != b
            cX = self.canonical(X)
            c1 = self.canonical(X | (1 << a))
            c2 = self.canonical(X | (1 << b))
            c12 = self.canonical(X | (1 << a) | (1 << b))
            add(cX, w); add(c12, w); add(c1, -w); add(c2, -w)

        for item in cert["monotonicity"]:
            w = Fraction(item["weight"], D)
            assert w > 0
            X, Y = item["X"], item["Y"]
            assert (X & Y) == X, "Monotonicity witness does not satisfy X subseteq Y"
            cX = self.canonical(X)
            cY = self.canonical(Y)
            add(cX, w); add(cY, -w)

        # Check exact 0/1 residual on every orbit except empty and full!
        for c, val in bal.items():
            if c == 0:
                continue
            elif c == self.full_mask:
                assert val == Fraction(cert["rhs"]), f"Full orbit mismatch: {val} != {cert['rhs']}"
            else:
                assert val == Fraction(0), f"Nonzero residual on orbit {c}: {val}"
        assert bal.get(self.full_mask, Fraction(0)) == Fraction(cert["rhs"])
        return True


def exact_rational_solve(A_int, b_int):
    """Exact Gaussian elimination over Q for A u = b (finding basic nonnegative solution)."""
    m, n = A_int.shape
    aug = [[Fraction(int(A_int[i, j])) for j in range(n)] + [Fraction(int(b_int[i]))] for i in range(m)]
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if aug[i][c] != 0:
                piv = i; break
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        sc = aug[r][c]
        aug[r] = [v / sc for v in aug[r]]
        for i in range(m):
            if i != r and aug[i][c] != 0:
                f = aug[i][c]
                aug[i] = [aug[i][j] - f * aug[r][j] for j in range(n + 1)]
        pivots.append((r, c))
        r += 1
        if r == m:
            break
    for i in range(r, m):
        if aug[i][n] != 0:
            return None
    u = [Fraction(0)] * n
    for rr, cc in pivots:
        u[cc] = aug[rr][n]
    return u


def export_cert(prefix, w_alpha, w_beta, target_rhs, label, out_dir):
    t0 = time.time()
    vals = [int(x) for x in open(prefix + "_meta.txt").read().split()]
    n, k, n_orb, n_ineq, empty_id, full_id, node_id, edge_id, n_mono = vals
    orbits = np.fromfile(prefix + "_orbits.bin", dtype=np.uint64)
    ineqs = np.fromfile(prefix + "_ineqs.bin", dtype=np.int32).reshape(-1, 4)
    monos = np.fromfile(prefix + "_monos.bin", dtype=np.int32).reshape(-1, 2)
    wit_bytes = open(prefix + "_witness.bin", "rb").read()
    assert len(wit_bytes) == n_ineq * 16
    ns, nm, nk = n_ineq, n_mono, n_orb

    rs, rm = np.arange(ns, dtype=np.int32), np.arange(ns, ns + nm, dtype=np.int32)
    rows = np.concatenate([rs, rs, rs, rs, rm, rm])
    cols = np.concatenate([ineqs[:,0], ineqs[:,3], ineqs[:,1], ineqs[:,2], monos[:,0], monos[:,1]])
    data = np.concatenate([np.ones(ns), np.ones(ns), -np.ones(ns), -np.ones(ns), np.ones(nm), -np.ones(nm)])
    A_ub = coo_matrix((data, (rows, cols)), shape=(ns + nm, nk)).tocsc()

    c_p = np.zeros(nk)
    c_p[node_id] = float(w_alpha)
    c_p[edge_id] = float(w_beta)
    bounds_p = [(0.0, 1.0)] * nk
    bounds_p[empty_id] = (0.0, 0.0)
    bounds_p[full_id] = (1.0, 1.0)
    res_p = linprog(c_p, A_ub=A_ub, b_ub=np.zeros(ns + nm), bounds=bounds_p, method="highs-ipm")
    assert res_p.success and abs(res_p.fun - target_rhs) < 1e-6, f"Primal failed: {res_p.fun} vs {target_rhs}"
    print(f"  Primal solved in {time.time()-t0:.1f}s: fun={res_p.fun:.8f}", flush=True)

    AT = A_ub.T.tocsc()
    keep_rows = [j for j in range(nk) if j != empty_id]
    row_map = {orig: new_i for new_i, orig in enumerate(keep_rows)}
    b_eq = np.zeros(len(keep_rows))
    b_eq[row_map[node_id]] = -float(w_alpha)
    b_eq[row_map[edge_id]] = -float(w_beta)
    b_eq[row_map[full_id]] = float(target_rhs)
    A_eq = AT[keep_rows, :].tocsc()

    # Smart candidate column selection: weight columns by (1 + 5*E + 20*T) to force a
    # SPARSE, low-E, low-T basic dual vertex!
    margs = -res_p.ineqlin.marginals
    slacks = -(A_ub @ res_p.x)

    # Compute (E, T) complexity of each orbit
    edge_idx = {}
    e_i = n
    for j in range(n):
        for i in range(n):
            if i != j:
                edge_idx[(j, i)] = e_i; e_i += 1
    orb_w = np.zeros(nk, dtype=float)
    full_m = (1 << (n * n)) - 1
    for oid, m in enumerate(orbits):
        mm = int(m)
        if mm == full_m or mm == 0:
            orb_w[oid] = 0.0
            continue
        t_c = e_c = 0
        for i in range(n):
            has = False
            for j in range(n):
                if j != i and ((mm >> edge_idx[(j, i)]) & 1) and not ((mm >> j) & 1):
                    has = True; e_c += 1
            if has: t_c += 1
        orb_w[oid] = 1.0 + 3.0 * e_c + 12.0 * t_c

    col_w = np.ones(ns + nm, dtype=float)
    col_w[:ns] = 1.0 + np.maximum.reduce([orb_w[ineqs[:,0]], orb_w[ineqs[:,1]], orb_w[ineqs[:,2]], orb_w[ineqs[:,3]]])
    col_w[ns:] = 1.0 + np.maximum(orb_w[monos[:,0]], orb_w[monos[:,1]])

    cand_lists = [
        ("slacks<=1e-5", np.where(slacks <= 1e-5)[0]),
        ("slacks<=1e-4", np.where(slacks <= 1e-4)[0]),
    ]
    res_d = None
    cand_cols = None
    for tag, cols_c in cand_lists:
        if len(cols_c) == 0:
            continue
        if len(cols_c) > 50000:
            pos = np.where(margs > 1e-10)[0]
            order = np.argsort(slacks[cols_c])[:40000]
            cols_c = np.unique(np.concatenate([pos, cols_c[order]]))
        t1 = time.time()
        print(f"  Trying E+T-weighted dual on {tag} ({len(cols_c)} cols)...", flush=True)
        res_try = linprog(col_w[cols_c], A_eq=A_eq[:, cols_c].tocsc(), b_eq=b_eq, bounds=(0.0, None), method="highs-ds")
        if res_try.success:
            nnz = int((res_try.x > 1e-9).sum())
            print(f"  Weighted dual succeeded on {tag} in {time.time()-t1:.1f}s! nnz={nnz}", flush=True)
            res_d = res_try
            cand_cols = cols_c
            # Prune to support + 2 IRLS rounds if needed
            for r_irls in range(3):
                if nnz <= 350:
                    break
                w_irls = col_w[cols_c] / (res_d.x + 1e-2)
                res_try2 = linprog(w_irls, A_eq=A_eq[:, cols_c].tocsc(), b_eq=b_eq, bounds=(0.0, None), method="highs-ds")
                if res_try2.success and int((res_try2.x > 1e-9).sum()) < nnz:
                    res_d = res_try2
                    nnz = int((res_d.x > 1e-9).sum())
                    print(f"    IRLS round {r_irls+1}: nnz={nnz}", flush=True)
                else:
                    break
            break
    assert res_d is not None and res_d.success, f"L1 dual failed for {label}"

    supp_local = np.where(res_d.x > 1e-9)[0]
    supp_sub = cand_cols[supp_local]

    def check_exact(u_cand):
        if any(q < 0 for q in u_cand):
            return False
        bal = [Fraction(0)] * nk
        bal[node_id] += Fraction(w_alpha)
        bal[edge_id] += Fraction(w_beta)
        for q, r_sub in zip(u_cand, supp_sub):
            if q == 0: continue
            if r_sub < ns:
                oX, o1, o2, o12 = ineqs[int(r_sub)]
                bal[oX] += q; bal[o12] += q; bal[o1] -= q; bal[o2] -= q
            else:
                m0, m1 = monos[int(r_sub - ns)]
                bal[m0] += q; bal[m1] -= q
        for j in range(nk):
            if j == empty_id: continue
            elif j == full_id:
                if bal[j] != Fraction(target_rhs): return False
            else:
                if bal[j] != Fraction(0): return False
        return True

    u_exact = None
    for max_den in [100, 10000, 1000000]:
        u_try = [Fraction(float(res_d.x[i])).limit_denominator(max_den) for i in supp_local]
        if check_exact(u_try):
            u_exact = u_try
            break
    if u_exact is None:
        print(f"  Snapping failed; running exact Gaussian elimination over Q on {len(supp_sub)} cols...", flush=True)
        A_dense = A_eq[:, supp_sub].toarray()
        active_rows = [i for i in range(len(keep_rows)) if b_eq[i] != 0 or np.any(A_dense[i] != 0)]
        u_exact = exact_rational_solve(np.round(A_dense[active_rows]).astype(int), np.round(b_eq[active_rows]).astype(int))
        assert u_exact is not None and check_exact(u_exact), f"Exact solve failed for {label}"

    den = 1
    for q in u_exact:
        if q > 0:
            den = den * q.denominator // gcd(den, q.denominator)

    V = ExactVerifier(n, k)
    sub_list, mono_list = [], []
    for q, r_sub in zip(u_exact, supp_sub):
        if q == 0: continue
        w_int = int(q * den)
        if r_sub < ns:
            X_mask, a, b = struct.unpack_from("<Qii", wit_bytes, int(r_sub) * 16)
            sub_list.append({"weight": w_int, "X": int(X_mask), "a": int(a), "b": int(b)})
        else:
            m0, m1 = int(monos[int(r_sub - ns), 0]), int(monos[int(r_sub - ns), 1])
            X_mask = int(orbits[m0])
            target_canon = V.canonical(int(orbits[m1]))
            found_Y = None
            for v in range(V.nvars):
                if not ((X_mask >> v) & 1):
                    Y_cand = V.close(X_mask | (1 << v))
                    if V.canonical(Y_cand) == target_canon:
                        found_Y = Y_cand; break
            assert found_Y is not None and (X_mask & found_Y) == X_mask
            mono_list.append({"weight": w_int, "X": X_mask, "Y": int(found_Y)})

    os.makedirs(out_dir, exist_ok=True)
    cert = {
        "label": label, "n": n, "k": k, "d": n - 1,
        "w_alpha": w_alpha, "w_beta": w_beta, "rhs": target_rhs, "denom": den,
        "submodularity": sub_list, "monotonicity": mono_list,
    }
    assert V.verify_cert(cert), f"Independent exact verification failed for {label}!"
    out_path = os.path.join(out_dir, f"{label}.json")
    with open(out_path, "w") as f:
        json.dump(cert, f, indent=2)
    print(f"VERIFIED & EXPORTED {label} [{time.time()-t0:.1f}s]: {w_alpha}a + {w_beta}b >= {target_rhs} (D={den}, {len(sub_list)} sub + {len(mono_list)} mono)", flush=True)


if __name__ == "__main__":
    prefix, wa, wb, rhs, label, out_dir = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5], sys.argv[6]
    export_cert(prefix, wa, wb, rhs, label, out_dir)
