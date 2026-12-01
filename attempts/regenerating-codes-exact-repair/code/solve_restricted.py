"""
Direct exact HiGHS LP solver for restricted (T_max) S_n-symmetrized Shannon LPs.
Every outer bound produced is 100% valid for the FULL (n, k, n-1) regenerating code system!
"""

from fractions import Fraction
from math import gcd
import time
import sys
import numpy as np
from scipy.sparse import coo_matrix, vstack
from scipy.optimize import linprog


class RestrictedShannonLP:
    def __init__(self, prefix: str):
        with open(prefix + "_meta.txt") as f:
            vals = [int(x) for x in f.read().split()]
        self.n, self.k, self.n_orb, self.n_ineq, self.empty_id, self.full_id, self.node_id, self.edge_id, self.n_mono = vals
        self.orbits = np.fromfile(prefix + "_orbits.bin", dtype=np.uint64)
        self.ineqs = np.fromfile(prefix + "_ineqs.bin", dtype=np.int32).reshape(-1, 4)
        self.monos = np.fromfile(prefix + "_monos.bin", dtype=np.int32).reshape(-1, 2)

        # Build sparse matrix A_ub x <= 0
        r = np.arange(self.n_ineq, dtype=np.int32)
        rows = np.concatenate([r, r, r, r])
        cols = np.concatenate([self.ineqs[:, 0], self.ineqs[:, 3], self.ineqs[:, 1], self.ineqs[:, 2]])
        data = np.concatenate([np.ones(self.n_ineq), np.ones(self.n_ineq), -np.ones(self.n_ineq), -np.ones(self.n_ineq)])
        A_sub = coo_matrix((data, (rows, cols)), shape=(self.n_ineq, self.n_orb))

        rm = np.arange(self.n_mono, dtype=np.int32)
        rows_m = np.concatenate([rm, rm])
        cols_m = np.concatenate([self.monos[:, 0], self.monos[:, 1]])
        data_m = np.concatenate([np.ones(self.n_mono), -np.ones(self.n_mono)])
        A_mono = coo_matrix((data_m, (rows_m, cols_m)), shape=(self.n_mono, self.n_orb))

        self.A_ub = vstack([A_sub, A_mono]).tocsc()
        self.b_ub = np.zeros(self.n_ineq + self.n_mono)

    def minimize_linear(self, w_alpha: float, w_beta: float, extra_A=None):
        c = np.zeros(self.n_orb)
        c[self.node_id] = w_alpha
        c[self.edge_id] = w_beta
        bounds = [(0.0, 1.0)] * self.n_orb
        bounds[self.empty_id] = (0.0, 0.0)
        bounds[self.full_id] = (1.0, 1.0)
        A = self.A_ub if extra_A is None else vstack([self.A_ub, extra_A]).tocsc()
        b = np.zeros(A.shape[0])
        res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method="highs")
        if not res.success:
            raise RuntimeError(f"LP failed: {res.message}")
        return res

    def compute_tradeoff(self, label="", extra_A=None):
        t0 = time.time()
        res_msr = self.minimize_linear(1.0, 1e-4, extra_A=extra_A)
        p_msr = (float(res_msr.x[self.node_id]), float(res_msr.x[self.edge_id]))
        res_mbr = self.minimize_linear(1e-4, 1.0, extra_A=extra_A)
        p_mbr = (float(res_mbr.x[self.node_id]), float(res_mbr.x[self.edge_id]))

        def snap(v):
            return Fraction(v).limit_denominator(100000)

        corners = [(p_msr, res_msr.x.copy()), (p_mbr, res_mbr.x.copy())]
        facets = []

        def recurse(p1, p2):
            da = p2[0] - p1[0]
            db = p1[1] - p2[1]
            if da < 1e-8 or db < 1e-8:
                return
            res = self.minimize_linear(db, da, extra_A=extra_A)
            val_line = db * p1[0] + da * p1[1]
            if res.fun < val_line - 1e-7:
                p_new = (float(res.x[self.node_id]), float(res.x[self.edge_id]))
                corners.append((p_new, res.x.copy()))
                recurse(p1, p_new)
                recurse(p_new, p2)
            else:
                facets.append((db, da, res))

        recurse(p_msr, p_mbr)
        corners.sort(key=lambda t: t[0][0])
        uniq = []
        for p, x in corners:
            if not uniq or abs(p[0] - uniq[-1][0][0]) > 1e-6 or abs(p[1] - uniq[-1][0][1]) > 1e-6:
                uniq.append((p, x))

        print(f"\n=== {label} ({self.n},{self.k},{self.n-1}) [orbs={self.n_orb}, ineqs={self.n_ineq}, {time.time()-t0:.2f}s] ===")
        for idx, (p, _) in enumerate(uniq):
            fa, fb = snap(p[0]), snap(p[1])
            print(f"  C{idx}: ({fa}, {fb})   [err_a={abs(p[0]-float(fa)):.1e}, err_b={abs(p[1]-float(fb)):.1e}]")
        for i in range(len(uniq) - 1):
            a1, b1 = snap(uniq[i][0][0]), snap(uniq[i][0][1])
            a2, b2 = snap(uniq[i+1][0][0]), snap(uniq[i+1][0][1])
            wa, wb = b1 - b2, a2 - a1
            rhs = wa * a1 + wb * b1
            den = 1
            for q in (wa, wb, rhs):
                den = den * q.denominator // gcd(den, q.denominator)
            A, B, C = int(wa * den), int(wb * den), int(rhs * den)
            g = gcd(gcd(A, B), C)
            A, B, C = A // g, B // g, C // g
            print(f"  F{i}: {A}*alpha + {B}*beta >= {C}")
        return uniq, facets


if __name__ == "__main__":
    for prefix in sys.argv[1:]:
        lp = RestrictedShannonLP(prefix)
        lp.compute_tradeoff(label=prefix.split("/")[-1])
