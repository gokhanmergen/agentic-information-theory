#!/usr/bin/env python3
"""Generate parity-check matrices for all abelian group codes in F_2[G]
for non-cyclic odd-order abelian groups G (100% transitive!)."""

import itertools
import math
import sys


def gf2e_mul(a: int, b: int, mod_poly: int, deg: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & (1 << deg):
            a ^= mod_poly
        b >>= 1
    return res


def gf2e_pow(a: int, exp: int, mod_poly: int, deg: int) -> int:
    res = 1
    while exp:
        if exp & 1:
            res = gf2e_mul(res, a, mod_poly, deg)
        a = gf2e_mul(a, a, mod_poly, deg)
        exp >>= 1
    return res


def find_primitive_poly(deg: int) -> int:
    # Known primitive polynomials over F_2 for small degrees
    known = {
        1: 0b11,
        2: 0b111,
        3: 0b1011,
        4: 0b10011,
        5: 0b100101,
        6: 0b1000011,
        8: 0b100011101,
        12: 0b1000001010011,
    }
    if deg in known:
        return known[deg]
    raise ValueError(f"Unsupported deg {deg}")


def gf2_rank(cols):
    basis = {}
    for v in cols:
        x = v
        while x:
            b = x.bit_length() - 1
            if b in basis:
                x ^= basis[b]
            else:
                basis[b] = x
                break
    return len(basis)


def has_d_le_4_transitive(cols):
    # Transitive: check if 0-th column participates in a wt <= 4 codeword
    n = len(cols)
    h0 = cols[0]
    if h0 == 0:
        return True
    cset = set(cols[1:])
    if h0 in cset:
        return True
    for i in range(1, n):
        t = h0 ^ cols[i]
        if t in cset and t != cols[i]:
            return True
    for i in range(1, n):
        t1 = h0 ^ cols[i]
        for j in range(i + 1, n):
            t2 = t1 ^ cols[j]
            if t2 in cset and t2 != cols[i] and t2 != cols[j]:
                return True
    return False


def generate_group_codes(name, dims, r_min, r_max, out_lines):
    n = 1
    for m in dims:
        n *= m
    M = 1
    for m in dims:
        M = math.lcm(M, m)
    # ord_M(2)
    e = 1
    while (pow(2, e, M) != 1):
        e += 1
    mod_poly = find_primitive_poly(e)
    # primitive M-th root of unity in F_{2^e}
    # x = 2 is primitive element of F_{2^e}*
    order_mult = (1 << e) - 1
    assert order_mult % M == 0
    zeta = gf2e_pow(2, order_mult // M, mod_poly, e)
    assert gf2e_pow(zeta, M, mod_poly, e) == 1

    elems = list(itertools.product(*(range(m) for m in dims)))
    # Frobenius orbits u -> 2u mod dims
    visited = set()
    orbits = []
    for u in elems:
        if u in visited:
            continue
        orb = []
        cur = u
        while cur not in visited:
            visited.add(cur)
            orb.append(cur)
            cur = tuple((2 * cur[j]) % dims[j] for j in range(len(dims)))
        orbits.append(orb)

    # For each orbit, build an explicit full-rank d_orb x n parity-check block over F_2!
    # The values chi_u(g) in F_{2^e} span a d_orb-dimensional F_2-subspace of F_{2^e}.
    orbit_blocks = []
    for orb in orbits:
        u = orb[0]
        d_orb = len(orb)
        raw = []
        for g in elems:
            exp = sum(g[j] * u[j] * (M // dims[j]) for j in range(len(dims))) % M
            raw.append(gf2e_pow(zeta, exp, mod_poly, e))
        # Find a basis of the F_2-span of raw (dim = d_orb) and express each raw[i] in that basis!
        basis_vecs = []
        pivs = []
        for v in raw:
            x = v
            for b, p in zip(basis_vecs, pivs):
                if (x >> p) & 1:
                    x ^= b
            if x:
                p = x.bit_length() - 1
                basis_vecs.append(x)
                pivs.append(p)
                if len(basis_vecs) == d_orb:
                    break
        assert len(basis_vecs) == d_orb
        # Wait: express raw[i] in terms of basis_vecs via RREF!
        # Better: build e x d_orb matrix with columns = basis_vecs, find coordinates of each raw[i]!
        # Since basis_vecs are triangularized on pivs (ordered top-down), just pick the d_orb pivot bits?
        # Wait: even simpler! Keep the d_orb coordinates at positions pivs? No, check rank!
        # Let's reduce basis_vecs to RREF so bit pivs[k] is 1 ONLY in basis_vecs[k]!
        for k in range(d_orb):
            for j in range(k):
                if (basis_vecs[j] >> pivs[k]) & 1:
                    basis_vecs[j] ^= basis_vecs[k]
        # Now for any v in span(basis_vecs), its k-th coordinate is simply (v >> pivs[k]) & 1!
        block = []
        for v in raw:
            c = 0
            for k in range(d_orb):
                if (v >> pivs[k]) & 1:
                    c |= 1 << k
            block.append(c)
        assert gf2_rank(block) == d_orb
        orbit_blocks.append((d_orb, block))

    degs = [d for d, _ in orbit_blocks]
    m_orbs = len(orbit_blocks)
    print(f"Group {name} (n={n}, M={M}, e={e}): {m_orbs} orbits, degs={sorted(degs)}")

    # Enumerate subsets with r in [r_min, min(r_max, n - 6)]
    cnt_total = 0
    cnt_d5 = 0

    def dfs(idx, cur_r, chosen):
        nonlocal cnt_total, cnt_d5
        if cur_r > min(r_max, n - 6):
            return
        if idx == m_orbs:
            if cur_r >= r_min:
                cnt_total += 1
                cols = [0] * n
                shift = 0
                for oid in chosen:
                    d_o, blk = orbit_blocks[oid]
                    for j in range(n):
                        cols[j] |= blk[j] << shift
                    shift += d_o
                if not has_d_le_4_transitive(cols):
                    cnt_d5 += 1
                    col_str = " ".join(f"{c:x}" for c in cols)
                    out_lines.append(f"{name}_m{len(chosen)} {n} {cur_r} {col_str}\n")
            return
        dfs(idx + 1, cur_r, chosen)
        if cur_r + degs[idx] <= min(r_max, n - 6):
            chosen.append(idx)
            dfs(idx + 1, cur_r + degs[idx], chosen)
            chosen.pop()

    dfs(0, 0, [])
    print(f"  -> {cnt_total} ideals in [{r_min}, {min(r_max, n-6)}], {cnt_d5} with d >= 5")


def main():
    out_lines = []
    generate_group_codes("Z5xZ5", (5, 5), 11, 19, out_lines)
    generate_group_codes("Z3xZ9", (3, 9), 11, 21, out_lines)
    generate_group_codes("Z3xZ3xZ3", (3, 3, 3), 11, 21, out_lines)
    generate_group_codes("Z3xZ15", (3, 15), 11, 21, out_lines)
    out_path = "attempts/normality-binary-linear-codes/code/abelian_codes.txt"
    with open(out_path, "w") as f:
        f.writelines(out_lines)
    print(f"Wrote {len(out_lines)} abelian group codes (d>=5) to {out_path}")


if __name__ == "__main__":
    main()
