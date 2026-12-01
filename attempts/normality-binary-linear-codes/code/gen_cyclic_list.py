#!/usr/bin/env python3
"""Generate all inequivalent binary cyclic codes of odd length 19 <= n <= 63,
redundancy 11 <= r <= 28, dimension k >= 6, minimum distance d >= 5."""

import math
import random
import sys


def poly_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def poly_mod(a: int, b: int) -> int:
    db = b.bit_length() - 1
    while a.bit_length() - 1 >= db:
        a ^= b << (a.bit_length() - 1 - db)
    return a


def poly_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, poly_mod(a, b)
    return a


def poly_div(a: int, b: int):
    q = 0
    db = b.bit_length() - 1
    while a.bit_length() - 1 >= db:
        s = a.bit_length() - 1 - db
        q ^= 1 << s
        a ^= b << s
    return q, a


def factor_xn_minus_1(n: int):
    f = (1 << n) ^ 1
    factors = []
    h = 2
    d = 1
    curr = f
    rng = random.Random(12345)
    while curr != 1:
        h = poly_mod(poly_mul(h, h), curr)
        g = poly_gcd(h ^ 2, curr)
        if g != 1:
            stack = [g]
            while stack:
                p = stack.pop()
                deg = p.bit_length() - 1
                if deg == d:
                    factors.append(p)
                else:
                    while True:
                        a = rng.randrange(2, 1 << deg)
                        tr = a
                        cur = a
                        for _ in range(d - 1):
                            cur = poly_mod(poly_mul(cur, cur), p)
                            tr ^= cur
                        s = poly_gcd(tr, p)
                        if s != 1 and s != p:
                            q, rem = poly_div(p, s)
                            assert rem == 0
                            stack.append(s)
                            stack.append(q)
                            break
            curr, rem = poly_div(curr, g)
            assert rem == 0
        d += 1
    # Verify product == x^n - 1
    prod = 1
    for p in factors:
        prod = poly_mul(prod, p)
    assert prod == f
    return sorted(factors)


def compute_d_up_to_4(n: int, g: int) -> int:
    r = g.bit_length() - 1
    cols = []
    cur = 1
    for _ in range(n):
        cols.append(cur)
        cur <<= 1
        if cur & (1 << r):
            cur ^= g
    h0 = cols[0]
    cset = set(cols[1:])
    if h0 in cset:
        return 2
    for i in range(1, n):
        t = h0 ^ cols[i]
        if t in cset and t != cols[i]:
            return 3
    for i in range(1, n):
        t1 = h0 ^ cols[i]
        for j in range(i + 1, n):
            t2 = t1 ^ cols[j]
            if t2 in cset and t2 != cols[i] and t2 != cols[j]:
                return 4
    return 5  # >= 5


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "odd"
    out_path = sys.argv[2] if len(sys.argv) > 2 else "cyclic_codes_odd.txt"
    r_max = int(sys.argv[3]) if len(sys.argv) > 3 else 28

    rows = []
    if mode == "odd":
        for n in range(19, 64, 2):
            facs = factor_xn_minus_1(n)
            m = len(facs)
            degs = [p.bit_length() - 1 for p in facs]
            xn1 = (1 << n) ^ 1
            perms = []
            for a in range(1, n):
                if math.gcd(a, n) != 1:
                    continue
                perm = []
                for p in facs:
                    val = 0
                    for bit in range(p.bit_length()):
                        if (p >> bit) & 1:
                            val ^= 1 << ((bit * a) % n)
                    q = poly_gcd(val, xn1)
                    perm.append(facs.index(q))
                perms.append(perm)

            seen = set()
            for mask in range(1, 1 << m):
                r = sum(degs[i] for i in range(m) if (mask >> i) & 1)
                if not (11 <= r <= min(r_max, n - 6)):
                    continue
                best = mask
                for perm in perms:
                    nm = 0
                    for i in range(m):
                        if (mask >> i) & 1:
                            nm |= 1 << perm[i]
                    if nm < best:
                        best = nm
                if best in seen:
                    continue
                seen.add(best)
                g = 1
                for i in range(m):
                    if (best >> i) & 1:
                        g = poly_mul(g, facs[i])
                assert g.bit_length() - 1 == r
                assert poly_mod(xn1, g) == 0
                if compute_d_up_to_4(n, g) >= 5:
                    rows.append((r, n, g))
    elif mode == "even":
        for n in range(20, 65, 2):
            m = n
            e = 0
            while m % 2 == 0:
                m //= 2
                e += 1
            mult = 1 << e
            facs = factor_odd(m) if False else factor_xn_minus_1(m)
            degs = [p.bit_length() - 1 for p in facs]
            # multiplier equivalence for a coprime to n (also coprime to m)
            xm1 = (1 << m) ^ 1
            perms = []
            for a in range(1, m):
                if math.gcd(a, m) != 1:
                    continue
                perm = []
                for p in facs:
                    val = 0
                    for bit in range(p.bit_length()):
                        if (p >> bit) & 1:
                            val ^= 1 << ((bit * a) % m)
                    q = poly_gcd(val, xm1)
                    perm.append(facs.index(q))
                perms.append(perm)

            seen = set()
            exps = [0] * len(facs)

            def dfs(idx, cur_r, cur_g):
                if cur_r > min(r_max, n - 6):
                    return
                if idx == len(facs):
                    if cur_r >= 11:
                        tup = tuple(exps)
                        best = tup
                        for perm in perms:
                            nt = tuple(tup[perm[i]] for i in range(len(facs)))
                            if nt < best:
                                best = nt
                        if best in seen:
                            return
                        seen.add(best)
                        if compute_d_up_to_4(n, cur_g) >= 5:
                            rows.append((cur_r, n, cur_g))
                    return
                g = cur_g
                for pwr in range(mult + 1):
                    exps[idx] = pwr
                    dfs(idx + 1, cur_r + pwr * degs[idx], g)
                    g = poly_mul(g, facs[idx])

            dfs(0, 0, 1)

    rows.sort()
    with open(out_path, "w") as f:
        for r, n, g in rows:
            f.write(f"{n} {r} {g:x}\n")
    print(f"Wrote {len(rows)} codes to {out_path}")


if __name__ == "__main__":
    main()
