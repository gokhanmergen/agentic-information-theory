r"""
Exact symmetry-reduced Shannon polymatroid LP solver for (n, k, d = n - 1)
exact-repair regenerating codes.

Ground set V has n^2 variables:
  - W_0, ..., W_{n-1}  (node contents, bits 0 .. n-1)
  - S_{j -> i} for j != i  (helper j's message to repair failed node i)

Functional dependencies:
  - W_j -> S_{j -> i} for all i != j
  - {S_{j -> i} : j != i} -> W_i for all i
  - Any k distinct W_i determine the entire file (all of V), with h(V) = 1.

Because h(X) = h(cl(X)) and h(V \ {a}) = h(V) for every a in V (when k <= n - 1),
full polymatroidality on 2^V with these functional dependencies is 100% equivalent to
elemental submodularity on closed sets X in L \ {V}:
  h(cl(X u {a})) + h(cl(X u {b})) >= h(cl(X u {a, b})) + h(X)
for all distinct a, b in V \ X.
"""

from itertools import permutations, product
from fractions import Fraction
import time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog


class RegenSystem:
    def __init__(self, n: int, k: int):
        assert 2 <= k <= n - 1
        self.n = n
        self.k = k
        self.d = n - 1
        self.nvars = n * n
        self.full_mask = (1 << self.nvars) - 1

        # Variable indexing:
        # W_i -> i
        # S_{j -> i} (j != i) -> edge_idx[(j, i)]
        self.edge_idx = {}
        self.idx_to_edge = {}
        idx = n
        for j in range(n):
            for i in range(n):
                if i != j:
                    self.edge_idx[(j, i)] = idx
                    self.idx_to_edge[idx] = (j, i)
                    idx += 1

        # Precompute outgoing edges mask from each node j, incoming edges mask to each node i
        self.out_mask = [0] * n
        self.in_mask = [0] * n
        for (j, i), b in self.edge_idx.items():
            self.out_mask[j] |= (1 << b)
            self.in_mask[i] |= (1 << b)

        # Precompute S_n permutations on variable indices
        self.perms = []
        for p in permutations(range(n)):
            var_map = [0] * self.nvars
            for i in range(n):
                var_map[i] = p[i]
            for (j, i), b in self.edge_idx.items():
                var_map[b] = self.edge_idx[(p[j], p[i])]
            self.perms.append(tuple(var_map))

    def close(self, mask: int) -> int:
        n, k = self.n, self.k
        node_bits = (1 << n) - 1
        while True:
            prev = mask
            # W_j in X => add all S_{j -> i}
            for j in range(n):
                if (mask >> j) & 1:
                    mask |= self.out_mask[j]
            # all S_{j -> i} in X => add W_i
            for i in range(n):
                if not ((mask >> i) & 1):
                    if (mask & self.in_mask[i]) == self.in_mask[i]:
                        mask |= (1 << i)
            if (mask & node_bits).bit_count() >= k:
                return self.full_mask
            if mask == prev:
                return mask

    def apply_perm(self, mask: int, var_map) -> int:
        out = 0
        m = mask
        while m:
            lsb = m & -m
            b = lsb.bit_length() - 1
            out |= (1 << var_map[b])
            m ^= lsb
        return out

    def canonical(self, mask: int) -> int:
        # Only need perms that map the node set U to {0, ..., |U|-1}
        best = None
        for vm in self.perms:
            pm = self.apply_perm(mask, vm)
            if best is None or pm < best:
                best = pm
        return best

    def build_orbits_and_constraints(self):
        t0 = time.time()
        n, k = self.n, self.k
        # Enumerate closed sets with U = {0, ..., u-1} for u = 0 .. k-1
        # Wait: every closed set != V is S_n-equivalent to one with U = {0, ..., u-1}!
        # Let's canonicalize under S_u x S_{n-u} (which preserves U = {0..u-1})!
        # Wait: since U is preserved by the permutation that maps U to {0..u-1},
        # two closed sets with U = {0..u-1} are S_n-equivalent iff they are
        # (S_u x S_{n-u})-equivalent!
        orbits = []  # list of canonical masks
        orbit_id = {}  # canonical mask -> id

        # Add empty set (id 0) and full set (will add at end)
        def add_orbit(m):
            if m not in orbit_id:
                orbit_id[m] = len(orbits)
                orbits.append(m)

        # Precompute subgroup perms preserving {0..u-1}
        for u in range(k):
            U_set = set(range(u))
            nonU = list(range(u, n))
            # Base mask: nodes 0..u-1 and all their outgoing edges
            base = 0
            for j in range(u):
                base |= (1 << j) | self.out_mask[j]

            # Subgroup permutations preserving {0..u-1}
            sub_perms = []
            for pU in permutations(range(u)):
                for pR in permutations(range(u, n)):
                    p = pU + pR
                    vm = [0] * self.nvars
                    for i in range(n):
                        vm[i] = p[i]
                    for (j, i), b in self.edge_idx.items():
                        vm[b] = self.edge_idx[(p[j], p[i])]
                    sub_perms.append(tuple(vm))

            # For each target i in 0..n-1, free helpers are j in nonU \ {i}.
            # If i in U: any subset of free helpers is valid.
            # If i not in U: any PROPER subset of free helpers is valid (else W_i would be forced).
            target_choices = []
            for i in range(n):
                helpers = [j for j in nonU if j != i]
                bits = [self.edge_idx[(j, i)] for j in helpers]
                limit = (1 << len(bits)) if i < u else ((1 << len(bits)) - 1)
                masks_i = []
                for sub in range(limit):
                    mm = 0
                    for idx_b, b in enumerate(bits):
                        if (sub >> idx_b) & 1:
                            mm |= (1 << b)
                    masks_i.append(mm)
                target_choices.append(masks_i)

            seen_u = set()
            for comb in product(*target_choices):
                m = base
                for mm in comb:
                    m |= mm
                if m in seen_u:
                    continue
                # Find canonical representative in this orbit and mark all images seen
                best = m
                imgs = []
                for vm in sub_perms:
                    pm = self.apply_perm(m, vm)
                    imgs.append(pm)
                    if pm < best:
                        best = pm
                for pm in imgs:
                    seen_u.add(pm)
                add_orbit(best)

        add_orbit(self.full_mask)
        self.orbits = orbits
        self.orbit_id = orbit_id

        # Build fast lookup for canonicalizing ANY closed mask:
        # Map node_mask -> a perm mapping its set bits to {0..u-1}, then apply sub_perms!
        self.canon_cache = {}
        self.sub_perms_by_u = {}
        for u in range(k):
            sp = []
            for pU in permutations(range(u)):
                for pR in permutations(range(u, n)):
                    p = pU + pR
                    vm = [0] * self.nvars
                    for i in range(n):
                        vm[i] = p[i]
                    for (j, i), b in self.edge_idx.items():
                        vm[b] = self.edge_idx[(p[j], p[i])]
                    sp.append(tuple(vm))
            self.sub_perms_by_u[u] = sp

        node_bits = (1 << n) - 1
        self.node_to_std_perm = {}
        for nm in range(1 << n):
            u = nm.bit_count()
            if u < k:
                in_U = [i for i in range(n) if (nm >> i) & 1]
                out_U = [i for i in range(n) if not ((nm >> i) & 1)]
                # p maps old index -> new index so in_U -> 0..u-1
                p = [0] * n
                for idx_new, old in enumerate(in_U):
                    p[old] = idx_new
                for idx_new, old in enumerate(out_U):
                    p[old] = u + idx_new
                vm = [0] * self.nvars
                for i in range(n):
                    vm[i] = p[i]
                for (j, i), b in self.edge_idx.items():
                    vm[b] = self.edge_idx[(p[j], p[i])]
                self.node_to_std_perm[nm] = tuple(vm)

        def get_orbit_id(closed_mask: int) -> int:
            if closed_mask == self.full_mask:
                return self.orbit_id[self.full_mask]
            if closed_mask in self.canon_cache:
                return self.canon_cache[closed_mask]
            nm = closed_mask & node_bits
            std_m = self.apply_perm(closed_mask, self.node_to_std_perm[nm])
            if std_m in self.canon_cache:
                oid = self.canon_cache[std_m]
                self.canon_cache[closed_mask] = oid
                return oid
            u = nm.bit_count()
            best = std_m
            for vm in self.sub_perms_by_u[u]:
                pm = self.apply_perm(std_m, vm)
                if pm < best:
                    best = pm
            oid = self.orbit_id[best]
            self.canon_cache[std_m] = oid
            self.canon_cache[closed_mask] = oid
            return oid

        self.get_orbit_id = get_orbit_id

        # Now generate all unique elemental submodularity inequalities:
        # h(cl(X u {a})) + h(cl(X u {b})) - h(cl(X u {a, b})) - h(X) >= 0
        # i.e. -h(cl(X u {a})) - h(cl(X u {b})) + h(cl(X u {a, b})) + h(X) <= 0
        ineq_set = set()
        ineq_list = []  # store (iX, iXa, iXb, iXab) representing h(iXa)+h(iXb)-h(iXab)-h(iX) >= 0
        ineq_witness = []  # store (X_mask, a, b) for exact proof certificates!

        for oid_X, X in enumerate(orbits):
            if X == self.full_mask:
                continue
            absent = [v for v in range(self.nvars) if not ((X >> v) & 1)]
            # Precompute cl(X u {v}) for v in absent
            cl_v = [self.close(X | (1 << v)) for v in absent]
            oid_v = [get_orbit_id(cm) for cm in cl_v]
            m_abs = len(absent)
            for idx1 in range(m_abs):
                c1 = cl_v[idx1]
                o1 = oid_v[idx1]
                for idx2 in range(idx1 + 1, m_abs):
                    c2 = cl_v[idx2]
                    if c1 == c2:
                        continue
                    o2 = oid_v[idx2]
                    c12 = self.close(c1 | c2)
                    o12 = get_orbit_id(c12)
                    if o12 == o1 or o12 == o2:
                        continue
                    # Canonical key for the linear row:
                    # coeff of o1 (+1), o2 (+1), o12 (-1), oid_X (-1)
                    key = (oid_X, min(o1, o2), max(o1, o2), o12)
                    if key not in ineq_set:
                        ineq_set.add(key)
                        ineq_list.append(key)
                        ineq_witness.append((X, absent[idx1], absent[idx2]))

        self.ineqs = ineq_list
        self.ineq_witness = ineq_witness
        self.empty_id = self.orbit_id[0]
        self.full_id = self.orbit_id[self.full_mask]
        self.node_id = get_orbit_id(self.close(1 << 0))
        self.edge_id = get_orbit_id(self.close(1 << self.edge_idx[(0, 1)]))
        t1 = time.time()
        print(f"({n},{k},{n-1}): {len(orbits)} orbits, {len(ineq_list)} unique elemental ineqs (built in {t1-t0:.2f}s)")
        return orbits, ineq_list

    def build_lp_matrix(self):
        # Variables: x[0..N_orb-1] = h(orbit), with x[empty_id] = 0, x[full_id] = 1
        # Constraints: -h(o1) - h(o2) + h(o12) + h(oX) <= 0
        n_ineq = len(self.ineqs)
        n_orb = len(self.orbits)
        rows = []
        cols = []
        vals = []
        for r, (oX, o1, o2, o12) in enumerate(self.ineqs):
            # Combine duplicate column indices if any (e.g. o1 == o2)
            d = {}
            d[oX] = d.get(oX, 0.0) + 1.0
            d[o12] = d.get(o12, 0.0) + 1.0
            d[o1] = d.get(o1, 0.0) - 1.0
            d[o2] = d.get(o2, 0.0) - 1.0
            for c, v in d.items():
                if v != 0.0:
                    rows.append(r)
                    cols.append(c)
                    vals.append(v)
        self.A_ub = coo_matrix((vals, (rows, cols)), shape=(n_ineq, n_orb)).tocsc()
        self.b_ub = np.zeros(n_ineq)

    def minimize_linear(self, w_alpha: float, w_beta: float):
        """Minimize w_alpha * h(W_0) + w_beta * h(S_{0->1}) subject to Shannon polymatroid constraints."""
        n_orb = len(self.orbits)
        c = np.zeros(n_orb)
        c[self.node_id] = w_alpha
        c[self.edge_id] = w_beta
        bounds = [(0.0, 1.0)] * n_orb
        bounds[self.empty_id] = (0.0, 0.0)
        bounds[self.full_id] = (1.0, 1.0)
        res = linprog(c, A_ub=self.A_ub, b_ub=self.b_ub, bounds=bounds, method="highs")
        return res

    def compute_tradeoff_corners(self):
        """Find all extreme points of the 2D projection (alpha, beta) of R_Shannon using Benson-type / gift-wrapping algorithm."""
        # Start with MSR (min alpha, then min beta at MSR) and MBR (min beta, then min alpha at MBR)
        res_a = self.minimize_linear(1.0, 1e-5)
        p_msr = (res_a.x[self.node_id], res_a.x[self.edge_id])
        # Refine min beta at alpha = p_msr[0]
        res_b = self.minimize_linear(1e-5, 1.0)
        p_mbr = (res_b.x[self.node_id], res_b.x[self.edge_id])

        def snap(val):
            return Fraction(val).limit_denominator(100000)

        print(f"  MSR approx: alpha={snap(p_msr[0])} ({p_msr[0]:.8f}), beta={snap(p_msr[1])} ({p_msr[1]:.8f})")
        print(f"  MBR approx: alpha={snap(p_mbr[0])} ({p_mbr[0]:.8f}), beta={snap(p_mbr[1])} ({p_mbr[1]:.8f})")

        corners = [p_msr, p_mbr]
        facets = []

        def recurse(p1, p2):
            # Normal vector pointing inward (positive weights):
            # Line from p1=(a1, b1) (smaller alpha, larger beta) to p2=(a2, b2) (larger alpha, smaller beta)
            da = p2[0] - p1[0]
            db = p1[1] - p2[1]
            if da < 1e-9 or db < 1e-9:
                return
            # Minimize db * alpha + da * beta
            res = self.minimize_linear(db, da)
            val_line = db * p1[0] + da * p1[1]
            if res.fun < val_line - 1e-8:
                p_new = (res.x[self.node_id], res.x[self.edge_id])
                corners.append(p_new)
                recurse(p1, p_new)
                recurse(p_new, p2)
            else:
                facets.append((db, da, res.fun, res))

        recurse(p_msr, p_mbr)
        corners = sorted(corners, key=lambda p: p[0])
        # Deduplicate close corners
        uniq = []
        for p in corners:
            if not uniq or abs(p[0] - uniq[-1][0]) > 1e-7 or abs(p[1] - uniq[-1][1]) > 1e-7:
                uniq.append(p)
        print(f"  Found {len(uniq)} corner points:")
        for idx, (a, b) in enumerate(uniq):
            fa, fb = snap(a), snap(b)
            print(f"    C{idx}: (alpha, beta) = ({fa}, {fb})  ~ ({a:.10f}, {b:.10f})")
        print(f"  Facets between consecutive corners:")
        for i in range(len(uniq) - 1):
            a1, b1 = snap(uniq[i][0]), snap(uniq[i][1])
            a2, b2 = snap(uniq[i+1][0]), snap(uniq[i+1][1])
            # Line: (b1 - b2) * alpha + (a2 - a1) * beta >= (b1 - b2)*a1 + (a2 - a1)*b1
            wa = b1 - b2
            wb = a2 - a1
            rhs = wa * a1 + wb * b1
            # Clear denominators and gcd
            from math import gcd
            from functools import reduce
            den = 1
            for q in (wa, wb, rhs):
                den = den * q.denominator // gcd(den, q.denominator)
            A = int(wa * den)
            B = int(wb * den)
            C = int(rhs * den)
            g = gcd(gcd(A, B), C)
            A, B, C = A // g, B // g, C // g
            print(f"    F{i}: {A}*alpha + {B}*beta >= {C}")
        return uniq, facets


if __name__ == "__main__":
    sys433 = RegenSystem(4, 3)
    sys433.build_orbits_and_constraints()
    sys433.build_lp_matrix()
    sys433.compute_tradeoff_corners()
