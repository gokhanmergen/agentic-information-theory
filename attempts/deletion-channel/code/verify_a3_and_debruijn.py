#!/usr/bin/env python3
"""Exact and high-precision verification for deletion-channel attempt:
1. Exact finite-n interval-square identity for E[A_3(Y) | X=x] and exact minimizer classification.
2. Exact verification of Delta_3(r) formula for multinomial run-count entropy.
3. High-precision verification of deletion-channel I-MMSE and cascade de Bruijn identities.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
import math


def verify_a3_identity_and_minimizers():
    # Check exact matrix decomposition c_{a,b} = sum_{u<=a, v>=b, v-u>=2} alpha_{u,v}
    for n in range(3, 13):
        for d in (Fraction(1, 5), Fraction(3, 7), Fraction(4, 5)):
            p = 1 - d
            for a in range(1, n + 1):
                for b in range(a + 1, n + 1):
                    g = b - a
                    c_direct = (
                        p**2 * d ** (g - 1) * (1 - d ** (n - b))
                        + p**2 * d ** (g - 1) * (1 - d ** (a - 1))
                        + (g - 1) * p**3 * d ** (g - 2)
                    )
                    c_sum = Fraction(0)
                    for u in range(1, a + 1):
                        for v in range(b, n + 1):
                            if v - u >= 2:
                                exp_p = 3 + (1 if u > 1 else 0) + (1 if v < n else 0)
                                c_sum += (v - u - 1) * (p**exp_p) * (d ** (v - u - 2))
                    assert c_direct == c_sum, f"Matrix mismatch n={n}, a={a}, b={b}"

    # Check exact E[A_3(Y)|X=x] on every binary word for n=3..8 and three rational d
    expected_min_counts = {3: 6, 4: 6, 5: 6, 6: 4, 7: 2, 8: 2}
    total_word_checks = 0
    for n in range(3, 9):
        for d in (Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)):
            p = 1 - d
            e_len_m2 = sum(
                Fraction(max(0, k - 2) * math.comb(n, k), 1) * (p**k) * (d ** (n - k))
                for k in range(n + 1)
            )
            masks = [
                (
                    tuple(i for i in range(n) if (mask >> i) & 1),
                    (p ** mask.bit_count()) * (d ** (n - mask.bit_count())),
                )
                for mask in range(1 << n)
            ]
            alt_formula = p**3 * sum(
                Fraction((n - g) * (g // 2 - 1), 1) * (d ** (g - 2))
                for g in range(4, n, 2)
            )
            min_val = None
            minimizers = []
            for bits in product((0, 1), repeat=n):
                s = [2 * b - 1 for b in bits]
                a3_direct = Fraction(0)
                for ids, prob in masks:
                    y = [bits[i] for i in ids]
                    a3_direct += prob * sum(
                        1 for t in range(len(y) - 2) if y[t] == y[t + 1] == y[t + 2]
                    )
                quad = Fraction(0)
                for u in range(1, n + 1):
                    for v in range(u + 2, n + 1):
                        exp_p = 3 + (1 if u > 1 else 0) + (1 if v < n else 0)
                        alpha = (v - u - 1) * (p**exp_p) * (d ** (v - u - 2))
                        wsum = sum(s[u - 1 : v])
                        quad += alpha * (wsum * wsum - (v - u + 1))
                a3_quad = Fraction(1, 4) * e_len_m2 + Fraction(1, 8) * quad
                assert a3_direct == a3_quad
                total_word_checks += 1
                if min_val is None or a3_direct < min_val:
                    min_val = a3_direct
                    minimizers = [bits]
                elif a3_direct == min_val:
                    minimizers.append(bits)
            assert min_val == alt_formula, f"Min mismatch at n={n}, d={d}"
            assert len(minimizers) == expected_min_counts[n], f"Count mismatch n={n}"
            alt0 = tuple(i % 2 for i in range(n))
            alt1 = tuple(1 - (i % 2) for i in range(n))
            assert alt0 in minimizers and alt1 in minimizers
    print(f"A3 exact identity & minimizer checks PASSED ({total_word_checks} word-parameter pairs).")


def H(probs):
    return -sum(q * math.log2(q) for q in probs if q > 0)


def verify_delta3_multinomial():
    def mult_entropy(k, r):
        m = len(r)
        # enumerate compositions of k into m nonnegative parts
        probs = []
        def rec(idx, rem, cur_prob, denom_fact):
            if idx == m - 1:
                probs.append(cur_prob * (r[idx] ** rem) * math.factorial(k) / (denom_fact * math.factorial(rem)))
                return
            for c in range(rem + 1):
                rec(idx + 1, rem - c, cur_prob * (r[idx] ** c), denom_fact * math.factorial(c))
        rec(0, k, 1.0, 1)
        return H(probs)

    for r in [(0.5, 0.5), (0.2, 0.8), (0.2, 0.3, 0.5), (0.1, 0.2, 0.3, 0.4)]:
        f1 = mult_entropy(1, r)
        f2 = mult_entropy(2, r)
        f3 = mult_entropy(3, r)
        d2 = 2 * f1 - f2
        d3 = 2 * f2 - f3 - f1
        s2 = sum(x**2 for x in r)
        s3 = sum(x**3 for x in r)
        d2_closed = 1.0 - s2
        d3_closed = (1.0 - s3) * math.log2(3) - 1.0 - s2 + 2.0 * s3
        assert abs(d2 - d2_closed) < 1e-12
        assert abs(d3 - d3_closed) < 1e-12
        assert d3 > 0
    print("Multinomial Delta_2 and Delta_3 formulas PASSED.")


def del_dist(x, s):
    n = len(x)
    d = 1.0 - s
    dist = defaultdict(float)
    for mask in range(1 << n):
        k = mask.bit_count()
        prob = (s**k) * (d ** (n - k))
        y = "".join(x[i] for i in range(n) if (mask >> i) & 1)
        dist[y] += prob
    return dist


def runs(z):
    out = []
    i = 0
    while i < len(z):
        j = i
        while j < len(z) and z[j] == z[i]:
            j += 1
        out.append((i, j - i))
        i = j
    return out


def kl(p_dist, q_dist):
    return sum(py * math.log2(py / q_dist[y]) for y, py in p_dist.items() if py > 0)


def verify_debruijn_identities():
    # 1. I-MMSE identity: d/dp I_P(X^n; Y(p)) = (1/p) E[sum_r l_r D(pi(.|Y) || pi(.|Y_{-r}))]
    def mi_and_deriv(px, p):
        py = defaultdict(float)
        pxy = defaultdict(lambda: defaultdict(float))
        for x, w in px.items():
            if w == 0:
                continue
            for y, pyx in del_dist(x, p).items():
                py[y] += w * pyx
                pxy[y][x] += w * pyx
        mi = H(py.values()) - sum(w * H(del_dist(x, p).values()) for x, w in px.items() if w > 0)
        rhs = 0.0
        for y, py_val in py.items():
            if py_val == 0 or not y:
                continue
            for idx, length in runs(y):
                ym = y[:idx] + y[idx + 1 :]
                kl_val = 0.0
                for x, joint in pxy[y].items():
                    if joint > 0:
                        p_x_y = joint / py_val
                        p_x_ym = pxy[ym][x] / py[ym]
                        kl_val += p_x_y * math.log2(p_x_y / p_x_ym)
                rhs += py_val * length * kl_val
        return mi, rhs / p

    test_laws = [
        {"".join(b): 1.0 / 16 for b in product("01", repeat=4)},
        {"00000": 0.2, "11111": 0.15, "01010": 0.3, "00111": 0.25, "10010": 0.1},
        {"0000": 0.5, "1111": 0.5},
    ]
    eps = 1e-6
    for px in test_laws:
        for p in (0.25, 0.45, 0.75):
            mi_p, _ = mi_and_deriv(px, p + eps)
            mi_m, _ = mi_and_deriv(px, p - eps)
            _, ana = mi_and_deriv(px, p)
            assert abs((mi_p - mi_m) / (2 * eps) - ana) < 1e-8

    # 2. Cascade de Bruijn identity: d/du H(Y(p) | Y(u))
    def h_cond(x, p, u):
        d_u = del_dist(x, u)
        s = p / u
        return sum(pz * H(del_dist(z, s).values()) for z, pz in d_u.items())

    def h_cond_deriv(x, p, u):
        d_u = del_dist(x, u)
        s = p / u
        tot = 0.0
        for z, pz in d_u.items():
            if not z:
                continue
            qz = del_dist(z, s)
            for idx, length in runs(z):
                q_del = del_dist(z[:idx] + z[idx + 1 :], s)
                tot += pz * length * kl(q_del, qz)
        return tot / u

    for x in ("001101", "010101", "000011", "000000"):
        for p, u in ((0.25, 0.6), (0.2, 0.8)):
            num = (h_cond(x, p, u + eps) - h_cond(x, p, u - eps)) / (2 * eps)
            ana = h_cond_deriv(x, p, u)
            assert abs(num - ana) < 1e-8
    print("Deletion I-MMSE and cascade de Bruijn derivative checks PASSED.")


if __name__ == "__main__":
    verify_a3_identity_and_minimizers()
    verify_delta3_multinomial()
    verify_debruijn_identities()
