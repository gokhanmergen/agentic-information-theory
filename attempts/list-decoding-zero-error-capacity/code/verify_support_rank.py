"""Exact integer and rational verification for support-rank bounds on trifferent codes.

Verifies:
1. Unconditional multilinear support-rank bound on |C cap (C - u)| (Theorem 1),
   including the even/odd parity refinement and subspace rank r_S refinement,
   across all 613 nonempty trifferent subsets of F_3^2 and the tetracode F_3^4,
   plus explicit larger trifferent codes (T3_6, T5_10, L9_27, T10_30, T11_34).
2. Unconditional support-graph incidence rank bound rank_{F_3}(M_S) <= min(2^w, 2 m(r_S, floor(w/2)))
   and polynomial-to-incidence matrix identity (Theorem 2), plus exact w=2 component check.
3. Deterministic sharpness construction achieving |C cap (C - u)| = 3 * C(w, floor((w-1)/2))
   for w = 1, 2, 3, 4, 5 (brute-force trifference check over all triples).
4. Exact rational interval-arithmetic certificates for affine-dimension and affine-density
   rate bounds (Theorem 3) and universal entropic Ruzsa distance barriers (Theorem 4).
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt
from pathlib import Path


# ---------------------------------------------------------------------------
# Exact rational interval arithmetic for ln(x) and M_3(delta)
# ---------------------------------------------------------------------------

def log_bounds_unit(x: Fraction, terms: int = 30) -> tuple[Fraction, Fraction]:
    """Rigorous rational enclosure of ln(x) for x in [1, 2] via atanh series.

    For x >= 1, let y = (x - 1) / (x + 1) in [0, 1/3].
    Then ln(x) = 2 * sum_{k=0}^{infty} y^{2k+1} / (2k+1).
    Truncating after k = terms - 1 leaves a positive remainder bounded above by
      2 * y^{2*terms+1} / ((2*terms + 1) * (1 - y^2)).
    """
    assert Fraction(1) <= x <= Fraction(2), f"Expected x in [1,2], got {x}"
    if x == 1:
        return Fraction(0), Fraction(0)
    y = (x - 1) / (x + 1)
    y2 = y * y
    low = Fraction(0)
    ypow = y
    for k in range(terms):
        low += Fraction(2) * ypow / (2 * k + 1)
        ypow *= y2
    rem = Fraction(2) * ypow / ((2 * terms + 1) * (1 - y2))
    return low, low + rem


def log_bounds(x: Fraction, terms: int = 30) -> tuple[Fraction, Fraction]:
    """Rigorous rational enclosure of ln(x) for any rational x >= 1."""
    assert x >= 1, f"Expected x >= 1, got {x}"
    doublings = 0
    while x > 2:
        x /= 2
        doublings += 1
    lo, hi = log_bounds_unit(x, terms)
    if doublings == 0:
        return lo, hi
    l2_lo, l2_hi = log_bounds_unit(Fraction(2), terms)
    return lo + doublings * l2_lo, hi + doublings * l2_hi


def sqrt_bounds(x: Fraction, scale: int = 10**14) -> tuple[Fraction, Fraction]:
    """Rigorous rational enclosure of sqrt(x) for rational x >= 0."""
    assert x >= 0
    root_floor = isqrt(x.numerator * scale * scale // x.denominator)
    lo = Fraction(root_floor, scale)
    hi = Fraction(root_floor + 1, scale)
    assert lo * lo <= x <= hi * hi
    return lo, hi


def H3_bounds(t: Fraction) -> tuple[Fraction, Fraction]:
    """Rigorous enclosure of H_3(t) = (t ln(2/t) + (1-t) ln(1/(1-t))) / ln(3) for t in (0, 2/3]."""
    assert 0 < t <= Fraction(2, 3)
    l1_lo, l1_hi = log_bounds(Fraction(2) / t)
    l2_lo, l2_hi = log_bounds(Fraction(1) / (1 - t))
    l3_lo, l3_hi = log_bounds(Fraction(3))
    num_lo = t * l1_lo + (1 - t) * l2_lo
    num_hi = t * l1_hi + (1 - t) * l2_hi
    return num_lo / l3_hi, num_hi / l3_lo


def M3_bounds(delta: Fraction) -> tuple[Fraction, Fraction]:
    """Rigorous enclosure of ternary first-LP bound M_3(delta) for delta in (0, 2/3).

    M_3(delta) = H_3((2 - delta - 2 sqrt(2 delta (1 - delta))) / 3).
    Note H_3(t) is strictly increasing on (0, 2/3].
    """
    assert 0 < delta < Fraction(2, 3)
    r_lo, r_hi = sqrt_bounds(2 * delta * (1 - delta))
    arg_lo = (2 - delta - 2 * r_hi) / 3
    arg_hi = (2 - delta - 2 * r_lo) / 3
    assert 0 < arg_lo <= arg_hi <= Fraction(2, 3)
    return H3_bounds(arg_lo)[0], H3_bounds(arg_hi)[1]


# ---------------------------------------------------------------------------
# Exact GF(3) linear algebra and trifference helpers
# ---------------------------------------------------------------------------

def is_trifferent(words) -> bool:
    """Brute-force check of the defining trifference predicate on all 3-subsets."""
    for a, b, c in combinations(words, 3):
        if not any(x != y and y != z and x != z for x, y, z in zip(a, b, c)):
            return False
    return True


def gf3_rank(mat: list[list[int]]) -> int:
    """Exact rank over GF(3) via Gaussian elimination."""
    if not mat:
        return 0
    M = [[x % 3 for x in row] for row in mat]
    rows, cols = len(M), len(M[0])
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = 1 if M[r][c] == 1 else 2
        M[r] = [(x * inv) % 3 for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [(M[i][j] - f * M[r][j]) % 3 for j in range(cols)]
        r += 1
    return r


def monomial_count(r: int, d: int) -> int:
    """m(r, d) = #{e in {0,1,2}^r : sum(e) <= d} via exact DP."""
    dp = [0] * (d + 1)
    dp[0] = 1
    for _ in range(r):
        ndp = [0] * (d + 1)
        for s in range(d + 1):
            if dp[s]:
                for e in (0, 1, 2):
                    if s + e <= d:
                        ndp[s + e] += dp[s]
        dp = ndp
    return sum(dp)


def affine_basis_and_forms(C: list[tuple[int, ...]]):
    """Return affine dimension k and a basis matrix (rows = basis vectors of span(C - C[0]))."""
    if len(C) <= 1:
        return 0, []
    origin = C[0]
    diffs = [[(x[i] - origin[i]) % 3 for i in range(len(origin))] for x in C[1:]]
    # Extract linearly independent rows over GF(3)
    basis = []
    reduced = []
    for v in diffs:
        cur = list(v)
        for piv_col, brow in reduced:
            if cur[piv_col] != 0:
                f = cur[piv_col]
                cur = [(cur[j] - f * brow[j]) % 3 for j in range(len(cur))]
        piv = next((j for j, val in enumerate(cur) if val != 0), None)
        if piv is not None:
            inv = 1 if cur[piv] == 1 else 2
            brow = [(val * inv) % 3 for val in cur]
            reduced.append((piv, brow))
            basis.append(v)
    return len(basis), basis


def verify_code_theorems_1_2(C: list[tuple[int, ...]], check_exact_matrices: bool = True) -> dict:
    """Verify Theorems 1 and 2 on a given trifferent code C."""
    n = len(C[0])
    M = len(C)
    k, basis = affine_basis_and_forms(C)
    # Column i of basis matrix gives the coordinate linear form ell_i|_V in F_3^k.
    # For a coordinate subset S, r_S = rank over GF(3) of the |S| x k submatrix.
    def r_sub(S):
        if k == 0 or not S:
            return 0
        mat = [[basis[row][col] for row in range(k)] for col in S]
        return gf3_rank(mat)

    Cset = set(C)
    diff_members = defaultdict(list)
    for x in C:
        for y in C:
            if x == y:
                continue
            u = tuple((y[i] - x[i]) % 3 for i in range(n))
            diff_members[u].append(x)

    t1_checks = 0
    for u, B in diff_members.items():
        S = tuple(i for i in range(n) if u[i] != 0)
        w = len(S)
        rS = r_sub(S)
        m_bound = monomial_count(rS, w // 2)
        if w % 2 == 0:
            assert len(B) <= 2**w
            assert len(B) <= 2 * m_bound
        else:
            assert 2 * len(B) <= 3 * (2**w)
            assert len(B) <= 3 * m_bound
        if check_exact_matrices:
            K = []
            for x in B:
                row = []
                for z in B:
                    val = 1
                    for i in S:
                        inv_u = 1 if u[i] == 1 else 2
                        val = (val * (1 + (z[i] - x[i]) * inv_u)) % 3
                    row.append(val)
                K.append(row)
            rk = gf3_rank(K)
            if w % 2 == 0:
                assert rk == len(B), f"Expected full rank for even w={w}"
            else:
                assert 3 * rk >= 2 * len(B), f"Expected rank >= 2|B|/3 for odd w={w}"
            assert rk <= 2**w
            assert rk <= 2 * m_bound
        t1_checks += 1

    # Theorem 2: support graph G_S and incidence matrix M_S
    by_supp = defaultdict(list)
    for i in range(M):
        for j in range(i + 1, M):
            S = tuple(t for t in range(n) if C[i][t] != C[j][t])
            by_supp[S].append((i, j))

    t2_checks = 0
    for S, edges in by_supp.items():
        w = len(S)
        rS = r_sub(S)
        m_bound = monomial_count(rS, w // 2)
        sign_j = 1 if (w % 2 == 0) else 2
        inc = []
        for i, j in edges:
            row = [0] * M
            row[i] = 1
            row[j] = sign_j
            inc.append(row)
        if check_exact_matrices:
            poly = []
            for i, j in edges:
                row = []
                for z in range(M):
                    val = 1
                    for t in S:
                        diff = (C[j][t] - C[i][t]) % 3
                        inv_d = 1 if diff == 1 else 2
                        val = (val * (1 + (C[z][t] - C[i][t]) * inv_d)) % 3
                    row.append(val)
                poly.append(row)
            assert poly == inc, f"Polynomial matrix != incidence matrix on S={S}"
        rk = gf3_rank(inc)
        assert rk <= 2**w
        assert rk <= 2 * m_bound
        # Check connected components & N_S - c_S <= rk
        adj = defaultdict(set)
        verts = set()
        for i, j in edges:
            adj[i].add(j)
            adj[j].add(i)
            verts.add(i)
            verts.add(j)
        visited = set()
        comps = 0
        for v in verts:
            if v not in visited:
                comps += 1
                stack = [v]
                while stack:
                    cur = stack.pop()
                    if cur in visited:
                        continue
                    visited.add(cur)
                    stack.extend(adj[cur] - visited)
        assert len(verts) - comps <= rk <= 2**w
        assert comps <= 2**w
        assert len(verts) <= 2**(w + 1)
        if w == 2:
            assert len(edges) <= 5
        t2_checks += 1

    return {"t1_checks": t1_checks, "t2_checks": t2_checks}


def check_finite_codes():
    """Run Theorems 1 & 2 on all 613 nonempty trifferent subsets of F_3^2 and tetracode, plus larger codes."""
    square = list(product(range(3), repeat=2))
    tetra = [(a, b, (a + b) % 3, (a + 2 * b) % 3) for a in range(3) for b in range(3)]

    subset_count = 0
    total_t1 = 0
    total_t2 = 0
    for parent in (square, tetra):
        for sz in range(1, len(parent) + 1):
            for sub in combinations(parent, sz):
                if is_trifferent(sub):
                    subset_count += 1
                    stats = verify_code_theorems_1_2(list(sub), check_exact_matrices=True)
                    total_t1 += stats["t1_checks"]
                    total_t2 += stats["t2_checks"]
    assert subset_count == 613, f"Expected 613 nonempty trifferent subsets, got {subset_count}"
    print(f"[OK] Exhaustive 613 nonempty trifferent subsets of F_3^2 and tetracode: "
          f"{total_t1} Theorem-1 checks, {total_t2} Theorem-2 matrix identities & rank checks.")

    # Exhaustive w=2 component edge-to-rank ratio check
    best_num, best_den = 0, 1
    for sz in range(2, 5):
        for sub in combinations(square, sz):
            if not is_trifferent(sub):
                continue
            edges = [(i, j) for i in range(sz) for j in range(i + 1, sz)
                     if sub[i][0] != sub[j][0] and sub[i][1] != sub[j][1]]
            if not edges:
                continue
            inc = []
            for i, j in edges:
                row = [0] * sz
                row[i] = 1
                row[j] = 1
                inc.append(row)
            rk = gf3_rank(inc)
            if len(edges) * best_den > best_num * rk:
                best_num, best_den = len(edges), rk
    assert best_num == 4 and best_den == 3
    assert (4 * best_num) // best_den == 5
    print("[OK] Exhaustive w=2 check: max |E(H)|/rank(M_H) = 4/3, certifying |E_S| <= 5 and P_2(C) <= 5 C(n,2).")

    # Explicit larger trifferent codes
    t3_6 = [(0,0,0), (1,1,1), (2,2,2), (0,1,2), (1,2,0), (2,0,1)]
    t5_10 = [
        (0,1,1,2,1), (0,2,2,1,2),
        (1,0,1,1,2), (2,0,2,2,1),
        (1,2,0,2,1), (2,1,0,1,2),
        (1,1,2,0,1), (2,2,1,0,2),
        (0,0,0,1,0), (2,2,1,2,0),
    ]
    assert is_trifferent(t3_6) and is_trifferent(t5_10)
    G9 = [
        (0,0,0,0,1,1,1,1,1),
        (0,1,1,1,0,0,0,1,2),
        (1,0,1,2,0,1,2,2,2),
    ]
    l9_27 = [
        tuple((a * G9[0][i] + b * G9[1][i] + c * G9[2][i]) % 3 for i in range(9))
        for a in range(3) for b in range(3) for c in range(3)
    ]
    assert is_trifferent(l9_27)

    code_dir = Path(__file__).resolve().parent / "small-lengths-opus55" / "codes"
    t10_30 = [tuple(int(ch) for ch in line.strip())
              for line in (code_dir / "T10_30.txt").read_text().splitlines() if line.strip()]
    t11_34 = [tuple(int(ch) for ch in line.strip())
              for line in (code_dir / "T11_34.txt").read_text().splitlines() if line.strip()]
    assert len(t10_30) == 30 and len(t11_34) == 34

    for name, code in [("T3_6", t3_6), ("T5_10", t5_10), ("L9_27", l9_27),
                       ("T10_30", t10_30), ("T11_34", t11_34)]:
        st = verify_code_theorems_1_2(code, check_exact_matrices=True)
        print(f"[OK] {name} (n={len(code[0])}, M={len(code)}): "
              f"{st['t1_checks']} diff checks, {st['t2_checks']} support-graph matrix checks.")

    return t5_10


def check_sharpness_construction(t5_10):
    """Verify deterministic sharpness construction for w = 1, 2, 3, 4, 5."""
    suffix_table = {
        1: (0, [()]),
        2: (0, [()]),
        3: (1, [(0,), (1,), (2,)]),
        4: (2, [(0,0), (0,1), (1,2), (2,2)]),
        5: (5, t5_10),
    }
    for w, (m, suffixes) in suffix_table.items():
        k = (w - 1) // 2
        A = [x for x in product((0, 1), repeat=w) if sum(x) == k]
        assert len(A) == comb(w, k) <= len(suffixes)
        C = []
        for idx, a in enumerate(A):
            s = suffixes[idx]
            for c in range(3):
                C.append(tuple((a[i] + c) % 3 for i in range(w)) + s)
        assert is_trifferent(C), f"Sharpness code failed trifference at w={w}"
        Cset = set(C)
        u = (1,) * w + (0,) * m
        overlap = sum(1 for x in C if tuple((x[i] + u[i]) % 3 for i in range(w + m)) in Cset)
        assert overlap == 3 * comb(w, k)
        # Also verify exact rank of M_S for S = (0, ..., w-1)
        sign_j = 1 if (w % 2 == 0) else 2
        inc = []
        for i in range(len(C)):
            for j in range(i + 1, len(C)):
                if all(C[i][t] != C[j][t] for t in range(w)) and C[i][w:] == C[j][w:]:
                    row = [0] * len(C)
                    row[i] = 1
                    row[j] = sign_j
                    inc.append(row)
        rk = gf3_rank(inc)
        expected_rk = (3 if w % 2 == 0 else 2) * comb(w, k)
        assert rk == expected_rk, f"Expected rank {expected_rk}, got {rk}"
        print(f"[OK] Sharpness w={w}, m={m}, n={w+m}: |C cap (C-u)| = {overlap} = 3*C({w},{k}), "
              f"rank(M_S) = {rk} <= 2^{w} = {2**w}")


def check_theorem_3_and_4():
    """Exact rational interval-arithmetic certificates for Theorems 3 and 4."""
    l2_lo, l2_hi = log_bounds(Fraction(2))
    l3_lo, l3_hi = log_bounds(Fraction(3))
    l32_lo, l32_hi = log_bounds(Fraction(3, 2))
    # Elias ternary rate R_E = ln(3/2) / ln(3) = 1 - ln(2)/ln(3)
    R_E_lo = l32_lo / l3_hi
    R_E_hi = l32_hi / l3_lo
    R_E_bits_lo = l32_lo / l2_hi
    R_E_bits_hi = l32_hi / l2_lo

    # 1. Enclose delta_Elias (M_3(delta_Elias) = R_E)
    dE_lo = Fraction(3444197, 10**7)
    dE_hi = Fraction(3444198, 10**7)
    assert M3_bounds(dE_lo)[0] > R_E_hi
    assert M3_bounds(dE_hi)[1] < R_E_lo
    print(f"[OK] delta_Elias in ({float(dE_lo):.7f}, {float(dE_hi):.7f})")

    # 2. Enclose kappa* = 2 R_E - delta_Elias * (ln 2 / ln 3) and sigma* = ln(3/2) - delta_Elias * ln 2
    kappa_star_lo = 2 * R_E_lo - dE_hi * l2_hi / l3_lo
    kappa_star_hi = 2 * R_E_hi - dE_lo * l2_lo / l3_hi
    assert Fraction(520835, 10**6) < kappa_star_lo < kappa_star_hi < Fraction(520837, 10**6)
    assert kappa_star_lo > Fraction(1, 2)

    sigma_star_lo = l32_lo - dE_hi * l2_hi
    sigma_star_hi = l32_hi - dE_lo * l2_lo
    assert Fraction(166731, 10**6) < sigma_star_lo < sigma_star_hi < Fraction(166733, 10**6)
    assert sigma_star_lo > Fraction(1, 6)
    print(f"[OK] kappa* in (0.520835, 0.520837) > 1/2; sigma* in (0.166731, 0.166733) > 1/6.")

    # 3. Certified affine-dimension rows: (kappa, R_ternary, delta, bits_ub)
    # Condition: (2 R_ternary - kappa) ln(3) > delta ln(2)  AND  M_3(delta) < R_ternary  AND  R_ternary * log_2(3) < bits_ub
    dim_rows = [
        (Fraction(13, 25), Fraction(3688, 10000), Fraction(3447, 10000), Fraction(5846, 10000)),  # kappa = 0.52 (< Elias 0.58496)
        (Fraction(1, 2),   Fraction(3604, 10000), Fraction(3497, 10000), Fraction(5713, 10000)),  # kappa = 0.50
        (Fraction(2, 5),   Fraction(3185, 10000), Fraction(3754, 10000), Fraction(5049, 10000)),  # kappa = 0.40
        (Fraction(3, 10),  Fraction(2768, 10000), Fraction(4017, 10000), Fraction(4388, 10000)),  # kappa = 0.30
    ]
    for kappa, R_t, delta, bits_ub in dim_rows:
        assert (2 * R_t - kappa) * l3_lo > delta * l2_hi, f"Dim condition failed at kappa={kappa}"
        assert M3_bounds(delta)[1] < R_t, f"M3 failed at kappa={kappa}"
        assert R_t * l3_hi / l2_lo < bits_ub, f"Bits conversion failed at kappa={kappa}"
        print(f"[OK] Affine dim k/n <= {kappa}: R_bits < {float(bits_ub):.4f} (via delta={delta})")
    assert Fraction(5846, 10000) < R_E_bits_lo

    # 4. Certified affine-density rows: (sigma, R_ternary, delta, bits_ub)
    # Condition: R_ternary ln(3) - sigma > delta ln(2)  AND  M_3(delta) < R_ternary  AND  R_ternary * log_2(3) < bits_ub
    density_rows = [
        (Fraction(1, 6),   Fraction(36905, 100000), Fraction(34445, 100000), Fraction(58495, 100000)), # sigma = 1/6 (< Elias 0.5849625)
        (Fraction(1, 10),  Fraction(3252, 10000),   Fraction(37115, 100000), Fraction(5155, 10000)),   # sigma = 1/10
        (Fraction(1, 20),  Fraction(2926, 10000),   Fraction(39158, 100000), Fraction(4638, 10000)),   # sigma = 1/20 (vs 0.571 in Dec 6)
        (Fraction(1, 100), Fraction(2667, 10000),   Fraction(40821, 100000), Fraction(4228, 10000)),   # sigma = 1/100 (vs 0.444 in Dec 6)
    ]
    for sigma, R_t, delta, bits_ub in density_rows:
        assert R_t * l3_lo - sigma > delta * l2_hi, f"Density condition failed at sigma={sigma}"
        assert M3_bounds(delta)[1] < R_t, f"M3 failed at sigma={sigma}"
        assert R_t * l3_hi / l2_lo < bits_ub, f"Bits conversion failed at sigma={sigma}"
        print(f"[OK] Affine density defect sigma <= {sigma}: R_bits < {float(bits_ub):.5f} (via delta={delta})")
    assert Fraction(58495, 100000) < R_E_bits_lo

    # 5. Theorem 4(a) PURE Theorem 1 certificate: single rational inequality!
    # At eta = 1196/10000 nats, for ANY L, S >= 0 with L + S <= eta:
    #   R_q ln(3) - S = ln(3/2) - (L + S) >= ln(3/2) - eta > delta * ln(2)
    #   and R_q = (ln(3/2) - L)/ln(3) >= (ln(3/2) - eta)/ln(3) > M_3(delta).
    eta_pure = Fraction(1196, 10000)
    delta_pure = Fraction(41241, 100000)
    assert l32_lo - eta_pure > delta_pure * l2_hi
    assert M3_bounds(delta_pure)[1] < (l32_lo - eta_pure) / l3_hi
    assert (eta_pure / 2) / l2_hi > Fraction(8627, 100000)
    print(f"[OK] Theorem 4 (pure Theorem 1): 2 d[X; U_H]/n >= {float(eta_pure):.4f} nats "
          f"=> d[X; U_H]/n >= 0.0598 nats (> 0.08627 bits).")

    # 6. Theorem 4(a) HYBRID certificate: eta = 121/1000 = 0.121 nats => d[X; U_H]/n >= 0.0605 nats (> 0.08728 bits)
    # Split S in [0, eta] into:
    #   - S in [58/10000, eta]: pure Theorem 1 applies!
    #     L <= eta - 58/10000 = 1152/10000 => R_q >= (ln(3/2) - 1152/10000)/ln(3),
    #     while R_q ln(3) - S >= ln(3/2) - eta > delta_hi * ln(2) and M_3(delta_hi) < R_q.
    #   - S in [0, 58/10000]: split into subintervals [S_lo, S_hi] using 2026-12-06 k-variable bound!
    #     On [S_lo, S_hi], L <= eta - S_lo => R_q >= (ln(3/2) - (eta - S_lo))/ln(3), and S <= S_hi.
    #     Check (R_q + S_hi/ln(3)) * ln(3/(1+t+t^2)) + (delta/2) ln(t) > 2 S_hi  AND  M_3(delta) < R_q.
    eta_hyb = Fraction(121, 1000)
    S_cut = Fraction(52, 10000)
    # High-S piece [S_cut, eta_hyb]
    delta_hi = Fraction(41039, 100000)
    assert l32_lo - eta_hyb > delta_hi * l2_hi
    Rq_hi_lo = (l32_lo - (eta_hyb - S_cut)) / l3_hi
    assert M3_bounds(delta_hi)[1] < Rq_hi_lo

    # Low-S pieces covering [0, S_cut] = [0, 0.0052] via 2026-12-06 Claim 2
    # Remember: R_q A_t + (delta/2) ln(t) + S (A_t/ln(3) - 2) is increasing in R_q and decreasing in S (since 0 < A_t < ln 3).
    low_pieces = [
        (Fraction(0, 10000),  Fraction(20, 10000), Fraction(4133, 10000), Fraction(73, 100)),
        (Fraction(20, 10000), Fraction(38, 10000), Fraction(4122, 10000), Fraction(71, 100)),
        (Fraction(38, 10000), Fraction(52, 10000), Fraction(4111, 10000), Fraction(70, 100)),
    ]
    assert low_pieces[0][0] == 0 and low_pieces[-1][1] == S_cut
    for idx in range(len(low_pieces) - 1):
        assert low_pieces[idx][1] == low_pieces[idx + 1][0]
    for S_lo, S_hi, delta_p, t_p in low_pieces:
        Rq_p_lo = (l32_lo - (eta_hyb - S_lo)) / l3_hi
        A_lo, A_hi = log_bounds(Fraction(3) / (1 + t_p + t_p * t_p))
        assert 0 < A_lo <= A_hi < l3_lo  # ensures A_t/ln(3) - 2 < 0 so decreasing in S
        _, mlogt_hi = log_bounds(Fraction(1) / t_p)
        # Lower bound on R_q * A_t + S * (A_t/ln(3) - 2) - (delta/2)*(-ln t)
        lhs_lo = Rq_p_lo * A_lo + S_hi * (A_lo / l3_hi - 2)
        rhs_hi = (delta_p / 2) * mlogt_hi
        assert lhs_lo > rhs_hi, f"Low-S piece [{S_lo}, {S_hi}] failed condition"
        assert M3_bounds(delta_p)[1] < Rq_p_lo, f"Low-S piece [{S_lo}, {S_hi}] failed M3"
    assert (eta_hyb / 2) / l2_hi > Fraction(8728, 100000)
    print(f"[OK] Theorem 4 (hybrid): 2 d[X; U_H]/n >= {float(eta_hyb):.4f} nats "
          f"=> d[X; U_H]/n >= 0.0605 nats (> 0.08728 bits).")

    # 7. Coset-covering examples at Elias rate:
    # At kappa = 1/2: R_E - beta <= R_bits(1/2) < 0.5713 => beta > R_E_bits_lo - 0.5713 > 0.0136 bits/coord
    assert R_E_bits_lo - Fraction(5713, 10000) > Fraction(136, 10000)
    # At kappa = 2/5: beta > R_E_bits_lo - 0.5049 > 0.0800 bits/coord
    assert R_E_bits_lo - Fraction(5049, 10000) > Fraction(800, 10000)
    print("[OK] Theorem 4(b) coset-covering trade-offs certified.")


def main():
    t5_10 = check_finite_codes()
    check_sharpness_construction(t5_10)
    check_theorem_3_and_4()
    print("\nALL VERIFICATIONS PASSED WITH EXIT CODE 0.")


if __name__ == "__main__":
    main()
