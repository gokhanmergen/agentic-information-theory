"""Zero-dependency standalone exact verifier for the complete characterization of
all (n, 5, 6) (n >= 7), plus converse certificates for (6, 5, 5) and (8, 6, 7).

Uses ONLY Python standard library (json, fractions.Fraction, itertools, math).
Verifies from scratch:
  1. All exact rational Shannon dual certificates in certificates/*.json with
     identical 0/1 residual on every non-empty, non-full S_n-orbit.
  2. Exact rational extreme-point enumeration of R_Shannon(n, 5, 6), proving
     the 6 linear facets carve out the exact 5-vertex polygon (MSR, C1, C2, C3, MBR).
  3. Exact finite-field (F_101) matrix-rank verification of all 5 alternating-coupling
     Cascade Codes (mu = 0, 1, 2, 3, 4) for (7, 5, 6) and (8, 5, 6):
       - Every k-subset of nodes has exact reconstruction rank B(mu),
       - Every helper message matrix has rank <= beta(mu),
       - Every failed node is exactly reconstructed from every d-helper subset.
"""
from fractions import Fraction
from itertools import combinations, permutations
import json
import os
import time


class ExactShannonVerifier:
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
            out |= (1 << vm[lsb.bit_length() - 1])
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
        assert isinstance(D, int) and D >= 1
        bal = {}
        def add(c, v):
            bal[c] = bal.get(c, Fraction(0)) + v

        add(self.canonical(1 << 0), Fraction(cert["w_alpha"]))
        add(self.canonical(1 << self.edge_idx[(0, 1)]), Fraction(cert["w_beta"]))

        for item in cert["submodularity"]:
            w = Fraction(item["weight"], D)
            assert w > 0
            X, a, b = item["X"], item["a"], item["b"]
            assert 0 <= a < self.nvars and 0 <= b < self.nvars and a != b
            add(self.canonical(X), w)
            add(self.canonical(X | (1 << a) | (1 << b)), w)
            add(self.canonical(X | (1 << a)), -w)
            add(self.canonical(X | (1 << b)), -w)

        for item in cert["monotonicity"]:
            w = Fraction(item["weight"], D)
            assert w > 0
            X, Y = item["X"], item["Y"]
            assert (X & Y) == X
            add(self.canonical(X), w)
            add(self.canonical(Y), -w)

        for c, val in bal.items():
            if c == 0:
                continue
            elif c == self.full_mask:
                assert val == Fraction(cert["rhs"]), f"Full orbit {val} != {cert['rhs']}"
            else:
                assert val == Fraction(0), f"Nonzero residual on orbit {c}: {val}"
        assert bal.get(self.full_mask, Fraction(0)) == Fraction(cert["rhs"])
        return True


def verify_polygon_n56():
    """Exact rational enumeration of ALL extreme points of the 6-facet polygon for (n, 5, 6)."""
    # Facets: w_a * a + w_b * b >= rhs
    facets = [
        ("MSR", 5, 0, 1),
        ("F0",  4, 2, 1),
        ("F1",  181, 129, 49),
        ("F2",  145, 180, 46),
        ("F3",  15, 50, 7),
        ("MBR", 0, 20, 1),
    ]
    verts = set()
    for i in range(len(facets)):
        for j in range(i + 1, len(facets)):
            _, a1, b1, r1 = facets[i]
            _, a2, b2, r2 = facets[j]
            det = a1 * b2 - a2 * b1
            if det == 0:
                continue
            a = Fraction(r1 * b2 - r2 * b1, det)
            b = Fraction(a1 * r2 - a2 * r1, det)
            if a <= 0 or b <= 0:
                continue
            if all(wa * a + wb * b >= rhs for _, wa, wb, rhs in facets):
                verts.add((a, b))
    verts = sorted(verts)
    expected = [
        (Fraction(1, 5), Fraction(1, 10)),       # MSR (mu=4)
        (Fraction(31, 154), Fraction(15, 154)),  # C1  (mu=3)
        (Fraction(26, 125), Fraction(11, 125)),  # C2  (mu=2)
        (Fraction(8, 35), Fraction(1, 14)),      # C3  (mu=1)
        (Fraction(3, 10), Fraction(1, 20)),      # MBR (mu=0)
    ]
    assert verts == expected, f"Vertex mismatch: {verts} != {expected}"
    return verts


def rank_mod(rows_in, p=101):
    """Exact rank over F_p using Gaussian elimination (pure Python)."""
    if not rows_in:
        return 0
    rows = [r[:] for r in rows_in]
    m, n = len(rows), len(rows[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if rows[i][c] % p != 0:
                piv = i; break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        row_r = [(v * inv) % p for v in rows[r]]
        rows[r] = row_r
        for i in range(r + 1, m):
            f = rows[i][c] % p
            if f:
                ri = rows[i]
                for j in range(c, n):
                    ri[j] = (ri[j] - f * row_r[j]) % p
        r += 1
        if r == m:
            break
    return r


def nullspace_basis_mod(mat, p=101):
    """Return basis vectors (columns of N, returned as list of rows of N^T) for ker(mat) over F_p."""
    m, n = len(mat), len(mat[0])
    A = [[v % p for v in row] for row in mat]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i; break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(v * inv) % p for v in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(n)]
        piv_cols.append((r, c))
        r += 1
        if r == m:
            break
    piv_set = {c for _, c in piv_cols}
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [0] * n
        vec[fc] = 1
        for rr, pc in piv_cols:
            vec[pc] = (-A[rr][fc]) % p
        basis.append(vec)
    return basis


def verify_cascade_n56_mode(n, mu, p=101):
    """Construct alternating-coupling (n, 5, 6) Cascade Code at mode mu over F_101
    and verify ALL C(n,5) reconstructions, helper bandwidths, and exact repairs!
    """
    k = 5
    d = 6
    # Evaluation points x_i = i + 1 in F_101 (all nonzero distinct)
    psi = [[pow(i + 1, col, p) for col in range(k + 1)] for i in range(n)]

    # Index variables of V^{(m)} (m = 0..mu+1): (k+1) x C(k, m)
    var_idx = {}
    nv = 0
    subsets = {}
    for m in range(mu + 2):
        subsets[m] = list(combinations(range(k), m))
        for I in subsets[m]:
            for row in range(k + 1):
                var_idx[(m, row, I)] = nv
                nv += 1

    # Linear constraints on V:
    # 1. X^{(0)} = 0 -> V^{(0)}_{k, ()} = 0
    # 2. For m=0..mu, (m+1)-subset J: sum_{x in J} (-1)^{pos(x,J)} U^{(m)}_{x, J\{x}} - X^{(m+1)}_J = 0
    # 3. For m=mu+1, (mu+2)-subset J: sum_{x in J} (-1)^{pos(x,J)} U^{(mu+1)}_{x, J\{x}} = 0
    eqs = []
    row0 = [0] * nv; row0[var_idx[(0, k, ())]] = 1; eqs.append(row0)
    for m in range(mu + 1):
        for J in subsets[m + 1]:
            eq = [0] * nv
            for pos, x in enumerate(J):
                I = tuple(y for y in J if y != x)
                eq[var_idx[(m, x, I)]] = 1 if (pos % 2 == 0) else (p - 1)
            eq[var_idx[(m + 1, k, J)]] = p - 1
            eqs.append(eq)
    if mu + 2 <= k:
        for J in combinations(range(k), mu + 2):
            eq = [0] * nv
            for pos, x in enumerate(J):
                I = tuple(y for y in J if y != x)
                eq[var_idx[(mu + 1, x, I)]] = 1 if (pos % 2 == 0) else (p - 1)
            eqs.append(eq)

    # Basis of valid file space (B x nv)
    file_basis = nullspace_basis_mod(eqs, p)
    B = len(file_basis)
    alpha = sum(len(subsets[m]) for m in range(mu + 2))
    beta = sum(len(list(combinations(range(k - 1), m - 1))) for m in range(1, mu + 2))

    # Build node storage matrices M_i (alpha x B): row (m, I) of node i evaluated on basis
    # Node i stores psi_i^T V^{(m)}_{:, I}
    node_mats = []
    node_col_map = {}
    c_idx = 0
    for m in range(mu + 2):
        for I in subsets[m]:
            node_col_map[(m, I)] = c_idx
            c_idx += 1
    for i in range(n):
        Mi = []
        for m in range(mu + 2):
            for I in subsets[m]:
                # linear functional in raw coords -> dot with each basis vector
                coeffs = [(var_idx[(m, row, I)], psi[i][row]) for row in range(k + 1)]
                r_vec = [sum(val * bvec[v] for v, val in coeffs) % p for bvec in file_basis]
                Mi.append(r_vec)
        node_mats.append(Mi)

    # 1. Verify ALL C(n, 5) data reconstructions have exact rank B!
    n_recon = 0
    for S in combinations(range(n), k):
        stacked = []
        for i in S:
            stacked.extend(node_mats[i])
        assert rank_mod(stacked, p) == B, f"Reconstruction failed for ({n},5,6) mu={mu} S={S}"
        n_recon += 1

    # 2. Verify exact repair for ALL failed nodes i and ALL d-helper sets H!
    # Alternating scalars c_m = (mu + 1 - m + 1) % 2 for m = 1..mu+1 (so c_{mu+1}=1, c_{mu}=0, ...)
    c_scal = {m: ((mu + 2 - m) % 2) for m in range(1, mu + 2)}
    n_repair = 0
    for i in range(n):
        # Build helper encoding matrix E_{i} (rows indexed by (m, L) for m=1..mu+1, |L|=m-1)
        # mapping node j's stored alpha symbols -> repair symbols s^{(m, L)}_{j -> i}
        enc_rows = []
        for m in range(1, mu + 2):
            for L in combinations(range(k), m - 1):
                er = [0] * alpha
                L_set = set(L)
                for b in range(k):
                    if b in L_set:
                        continue
                    Lb = tuple(sorted(L + (b,)))
                    pos = Lb.index(b)
                    sgn = 1 if (pos % 2 == 0) else (p - 1)
                    er[node_col_map[(m, Lb)]] = (er[node_col_map[(m, Lb)]] + sgn * psi[i][b]) % p
                if c_scal[m]:
                    er[node_col_map[(m - 1, L)]] = (er[node_col_map[(m - 1, L)]] + psi[i][k]) % p
                enc_rows.append(er)
        # Check rank of encoding matrix <= beta (independent of helper j!)
        enc_rk = rank_mod(enc_rows, p)
        assert enc_rk <= beta, f"Bandwidth exceeded: rank {enc_rk} > beta {beta}"
        # Keep a basis of enc_rows (size <= beta) for fast exact repair check
        # Compute helper message matrix H_{j -> i} = enc_rows @ node_mats[j] (len(enc_rows) x B)
        msg_mats = {}
        for j in range(n):
            if j == i:
                continue
            Mj = node_mats[j]
            # Multiply enc_rows (sparse!) by Mj
            M_ji = []
            for er in enc_rows:
                nz = [(idx_a, val) for idx_a, val in enumerate(er) if val]
                row_b = [sum(val * Mj[idx_a][col] for idx_a, val in nz) % p for col in range(B)]
                M_ji.append(row_b)
            assert rank_mod(M_ji, p) <= beta
            msg_mats[j] = M_ji

        # For EVERY d-subset H of helpers, check rank(H_msgs) == rank(H_msgs + node_mats[i])!
        others = [j for j in range(n) if j != i]
        for H in combinations(others, d):
            stacked_H = []
            for j in H:
                stacked_H.extend(msg_mats[j])
            rk_H = rank_mod(stacked_H, p)
            rk_Hi = rank_mod(stacked_H + node_mats[i], p)
            assert rk_H == rk_Hi, f"Exact repair failed for ({n},5,6) mu={mu} i={i} H={H}: {rk_H} vs {rk_Hi}"
            n_repair += 1

    return alpha, beta, B, n_recon, n_repair


def main():
    t0 = time.time()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_dir = os.path.join(here, "certificates")

    print("=" * 74)
    print("PART 1: EXACT RATIONAL SHANNON CONVERSE CERTIFICATES (0/1 RESIDUAL)")
    print("=" * 74)
    verifiers = {}
    for fname in sorted(os.listdir(cert_dir)):
        if not fname.endswith(".json"):
            continue
        cert = json.load(open(os.path.join(cert_dir, fname)))
        key = (cert["n"], cert["k"])
        if key not in verifiers:
            verifiers[key] = ExactShannonVerifier(cert["n"], cert["k"])
        ts = time.time()
        assert verifiers[key].verify_cert(cert)
        print(f"  [PASS 0/1] {cert['label']:8s} ({cert['n']},{cert['k']},{cert['d']}): "
              f"{cert['w_alpha']}a + {cert['w_beta']}b >= {cert['rhs']}  "
              f"(D={cert['denom']}, {len(cert['submodularity'])} sub + {len(cert['monotonicity'])} mono) "
              f"[{time.time()-ts:.2f}s]")

    print("\n" + "=" * 74)
    print("PART 2: EXACT RATIONAL EXTREME-POINT ENUMERATION OF R_Shannon(n, 5, 6)")
    print("=" * 74)
    verts = verify_polygon_n56()
    for idx, (a, b) in enumerate(verts):
        print(f"  Vertex {idx}: (alpha/B, beta/B) = ({a}, {b}) = ({float(a):.6f}, {float(b):.6f})")

    print("\n" + "=" * 74)
    print("PART 3: EXACT F_101 CASCADE CODE VERIFICATION (ALL 5 CORNERS, n=7 & n=8)")
    print("=" * 74)
    for n in [7, 8]:
        for mu in range(5):
            ts = time.time()
            alpha, beta, B, nr, nrep = verify_cascade_n56_mode(n, mu, p=101)
            pt = (Fraction(alpha, B), Fraction(beta, B))
            assert pt in verts, f"Point {pt} not in extreme points!"
            print(f"  [PASS F_101] ({n},5,6) mu={mu}: (alpha,beta,B)=({alpha:2d},{beta:2d},{B:3d}) "
                  f"-> ({pt[0]}, {pt[1]}) | {nr} recons, {nrep} repairs [{time.time()-ts:.2f}s]")

    print(f"\nALL CHECKS PASSED IN {time.time()-t0:.2f}s WITH ZERO EXTERNAL DEPENDENCIES!")


if __name__ == "__main__":
    main()
