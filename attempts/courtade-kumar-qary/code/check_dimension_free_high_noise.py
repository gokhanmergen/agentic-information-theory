"""Finite checks for the dimension-free q-ary high-noise and perturbation bounds."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, prod

from verify_ternary import SCALE, log_range, ratio


def cutoff(q):
    return F(1, (1 << 68) * q**11)


def log_bounds(x):
    # Near one, keep the error relative to the deviation from one.
    if abs(x - 1) <= F(1, 1 << 32):
        w = (x - 1) / (x + 1)
        partial = 2 * (w + w**3 / 3)
        tail = 2 * abs(w)**5 / (5 * (1 - w*w))
        if w < 0:
            return partial - tail, partial
        return partial, partial + tail
    lower, upper = log_range(ratio(x.numerator, x.denominator))
    return F(lower, SCALE), F(upper, SCALE)


def phi_bounds(p, x):
    if not x:
        return p, p
    lower, upper = log_bounds(x / p)
    return x*lower - x + p, x*upper - x + p


def average_score(prior, rows):
    lower = upper = F(0)
    for weight, posterior in rows:
        assert weight >= 0 and sum(posterior) == 1
        for p, x in zip(prior, posterior):
            if not p:
                assert not x
                continue
            lo, hi = phi_bounds(p, x)
            lower += weight * lo
            upper += weight * hi
    return lower, upper


def coordinate_score(q, rho):
    u = F(1, q)
    hit, miss = u + rho*(1-u), u*(1-rho)
    return average_score([u] * q, [(1, [hit] + [miss]*(q-1))])


def check_small_cube(q, n):
    words = list(product(range(q), repeat=n))
    size = q**n
    rho = cutoff(q)
    miss = (1-rho)/q
    hit = miss + rho
    transition = [
        [prod(hit if a == b else miss for a, b in zip(x, y)) for x in words]
        for y in words
    ]
    fiber_upper = {}
    for mask in range(1 << size):
        indices = [i for i in range(size) if (mask >> i) & 1]
        p = F(len(indices), size)
        if not p:
            fiber_upper[mask] = F(0)
            continue
        values = [F(i in indices) for i in range(size)]
        means = Counter((j, words[i][j]) for i in indices for j in range(n))
        add = [
            sum(F(means[j, symbol], size//q) - p for j, symbol in enumerate(x))
            for x in words
        ]
        first = sum(a*a for a in add) / size
        high = sum((x-p-a)**2 for x, a in zip(values, add)) / size
        assert first + high == p*(1-p)
        posterior = [sum(row[i] for i in indices) for row in transition]
        assert sum(posterior) / size == p
        variance = sum((x-p)**2 for x in posterior) / size
        assert variance <= rho*rho*(first+rho*rho*high)
        fiber_upper[mask] = sum(phi_bounds(p, x)[1] for x in posterior) / size
        if high and first:
            variances = [
                sum((F(means[j, a], size//q)-p)**2 for a in range(q))/q
                for j in range(n)
            ]
            assert sum(variances) == first
            pair_sum = sum(v*w for i, v in enumerate(variances) for w in variances[i+1:])
            assert pair_sum <= (16*q)**3 * high

    dictator = coordinate_score(q, rho)[0]
    projections = {
        tuple(order[x[j]] for x in words)
        for j in range(n)
        for order in permutations(range(q))
    }
    checked = 0
    for labels in product(range(q), repeat=size):
        if labels in projections:
            continue
        masks = [0] * q
        for i, a in enumerate(labels):
            masks[a] |= 1 << i
        distance = min(sum(a != b for a, b in zip(labels, g)) for g in projections)
        lower_gap = dictator - sum(fiber_upper[mask] for mask in masks)
        assert lower_gap >= F(distance, size*(1 << 52)*q**7) * rho*rho
        checked += 1
    return checked


def sparse_example(q, n, rho, pattern):
    """Aggregate output words by first symbol and number of remaining zeros."""
    u, atom = F(1, q), F(1, q**n)
    hit, miss = u + rho*(1-u), u*(1-rho)
    if pattern == "rare":
        prior = [1-atom, atom] + [F(0)]*(q-2)
    else:
        prior = [u]*q
        if pattern == "edit":
            prior[0] -= atom
            prior[1] += atom
    rows = []
    for a, k in product(range(q), range(n)):
        weight = F(comb(n-1, k)*(q-1)**(n-1-k), q**n)
        common = hit**k * miss**(n-1-k)
        event0 = common*(hit if a == 0 else miss)
        event1 = common*(hit if a == 1 else miss)
        if pattern == "rare":
            row = [1-event0, event0] + [F(0)]*(q-2)
        else:
            row = [hit if i == a else miss for i in range(q)]
            moved = event0 - (event1 if pattern == "swap" else 0)
            row[0] -= moved
            row[1] += moved
        rows.append((weight, row))
    assert sum(w for w, _ in rows) == 1
    assert [sum(w*row[a] for w, row in rows) for a in range(q)] == prior
    return average_score(prior, rows)


def check_sparse_examples():
    checked = 0
    for q, n in [(2, 30), (3, 18), (5, 14)]:
        atom = F(1, q**n)
        d0 = F(1, (1 << 20)*q*q)
        for pattern in ("edit", "swap", "rare"):
            rho = cutoff(q)
            lower_gap = coordinate_score(q, rho)[0] - sparse_example(q, n, rho, pattern)[1]
            if pattern == "rare":
                assert atom < F(1, (1 << 14)*q*q)
                assert lower_gap >= rho*rho / ((1 << 52)*q**7)
            else:
                delta = (2 if pattern == "swap" else 1)*atom
                assert delta <= d0
                assert lower_gap >= q*rho*rho*delta/4
            checked += 1

        rho = F(1, 16*q)
        for pattern, delta in [("edit", atom), ("swap", 2*atom)]:
            # Use a lower bound on sqrt(delta) to test with a smaller error term.
            assert n % 2 == 0 and 16*q*rho*rho <= 1
            root_lower = F(1, q**(n//2)) * (F(7, 5) if pattern == "swap" else 1)
            assert root_lower**2 <= delta
            check_first_variation(q, n, rho, pattern, delta, delta*root_lower)
            checked += 1

    # Here t=1/8 and rho=1/2 give theta=1/3, with delta^(7/6)=4^(-28).
    check_first_variation(4, 24, F(1, 2), "edit", F(1, 4**24), F(1, 4**28))
    return checked + 1


def check_first_variation(q, n, rho, pattern, delta, error_power):
    coordinate_lo, coordinate_hi = coordinate_score(q, rho)
    score_lo, score_hi = sparse_example(q, n, rho, pattern)
    log_lo, log_hi = log_bounds((1+(q-1)*rho)/(1-rho))
    assert coordinate_hi - score_lo <= rho*log_lo*delta
    assert coordinate_lo - score_hi >= rho*log_hi*delta - 2*q*error_power/(1-rho)


if __name__ == "__main__":
    finite = check_small_cube(2, 3) + check_small_cube(3, 2)
    sparse = check_sparse_examples()
    print(f"Verified {finite:,} nondictator quantizers and {sparse} sparse-perturbation or rare-label cases.")
