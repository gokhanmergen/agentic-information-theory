"""Exact regression tests for the fixed-list deletion threshold proof. Python 3."""
from fractions import Fraction
from itertools import combinations, product
from random import Random


def inventory(g):
    """Dyadic cell sums, capped excess, deficit, maximal heavy lengths."""
    n = len(g)
    assert n and n & (n - 1) == 0 and sum(g) < 2*n
    sums = {1: list(g)}
    w = 1
    while w < n:
        sums[2*w] = [x+y for x, y in zip(sums[w][::2], sums[w][1::2])]
        w *= 2
    cap, deficit, heavy = {}, {}, {}
    covered = set()
    for w in reversed(sums):
        cells = sums[w]
        cap[w] = sum(min(w, max(z-w, 0)) for z in cells)
        deficit[w] = sum(max(w-z, 0) for z in cells)
        heavy[w] = []
        for i, z in enumerate(cells):
            if i*w not in covered and z >= 2*w:
                assert z < 4*w
                heavy[w].append(i*w)
                covered.update(range(i*w, (i+1)*w))
        assert w*len(heavy[w]) <= cap[w]
        if w < n:
            assert deficit[w] <= deficit[2*w]+cap[w]
    assert sum(g) <= 4*len(covered)+sum(z > 0 for z in g)
    for u in sums:
        larger = sum(w*len(heavy[w]) for w in sums if w > u)
        if u < n:
            assert deficit[u] <= abs(n-sum(g))+4*larger+cap[2*u]+cap[u]
        for h in sums:
            if h < 2*u:
                continue
            # Sum over every possible start, stronger than a restricted shift set.
            actual = sum(max(0, h-sum(g[a:a+h])) for a in range(n-h+1))
            bound = h*deficit[u]+sum(v*deficit[v] for v in sums if v < u)
            assert actual <= bound
    return sums, cap, deficit, heavy


def local_checks():
    count = 0
    for n in (2, 4, 8):
        # All weak compositions of at most 2n-1 zeros into n gaps.
        for cuts in combinations(range(3*n-1), n):
            g = [b-a-1 for a, b in zip((-1,)+cuts, cuts)]
            inventory(g)
            count += 1
    return count


def cover_checks():
    # Independently count the windows using each maximal dyadic subinterval.
    cases = 0
    for n in (8, 16, 32, 64):
        for i in range(n.bit_length()-1):
            u = 1 << i
            for h in range(2*u, n+1):
                used = {}
                for start in range(n-h+1):
                    a = start
                    while a < start+h:
                        v = u
                        while a % v or a+v > start+h:
                            v //= 2
                        used[a, v] = used.get((a, v), 0)+1
                        a += v
                for (a, v), times in used.items():
                    assert times <= (h if v == u else v)
                    cases += 1
    return cases


def is_subsequence(s, t):
    stream = iter(t)
    return all(bit in stream for bit in s)


def word(g):
    return ''.join('1'+'0'*z for z in g)


def alignment(gaps, blocks, shifts):
    """Replay the virtual clock and check the resulting bits against every word."""
    j = len(gaps)
    m = len(gaps[0])
    saving = [0]*j
    p = loss = 0
    out = []
    for options in blocks:
        leader = saving.index(min(saving))
        for start, w in options[leader]:
            target = start-shifts[leader]+saving[leader]
            assert p <= target
            out.append('1'*(target-p))
            p = target
            counts = []
            for i in range(j):
                a = p+shifts[i]-saving[i]
                end = a+(w if i == leader else 2*w)
                assert 0 <= a < end <= m
                counts.append(sum(gaps[i][a:end]))
            assert counts[leader] >= 2*w
            matched = min(2*w, *counts)
            out.append('0'*matched)
            loss += 2*w-matched
            p += 2*w
            saving[leader] += w
    stop = min(m-s+v for s, v in zip(shifts, saving))
    assert p <= stop
    out.append('1'*(stop-p))
    result = ''.join(out)
    assert len(result) == stop-loss
    assert all(is_subsequence(result, word(g)) for g in gaps)
    return loss, sum(saving), max(saving)-min(saving)


def alignment_checks():
    # Small blocks test the clock even when the asymptotic density tests fail.
    rng = Random(811)
    size = 32
    cases = 0
    for j in (2, 3, 4):
        for _ in range(5):
            gaps = [[] for _ in range(j)]
            blocks = []
            for b in range(2*j+1):
                choices = []
                for g in gaps:
                    cells = [rng.randrange(3) for _ in range(size)]
                    # Disjoint reservations at a mix of widths, total at most 3.
                    events = []
                    for a in rng.sample(range(8, 24, 2), rng.randrange(1, 3)):
                        w = rng.choice([1, 2]) if not events else 1
                        cells[a] = 2*w
                        events.append((size*b+a, w))
                    g.extend(cells)
                    choices.append(sorted(events))
                blocks.append(choices)
            for shifts in product(range(6), repeat=j):
                _, _, spread = alignment(gaps, blocks, shifts)
                assert spread <= 3
                cases += 1
    return cases


def sparse_block():
    # 4 identical quarters of H segments each. In segment k every p=2^k
    # units carry p zeros at the first gap and zero elsewhere.
    H = 1024
    S = 1 << H
    B = 4*H*S
    rhoB = B//512
    accumulated = 0
    crossing = None
    for k in range(H-1, -1, -1):
        w = 1 << k
        # Only periods > w contribute, one saturated cell per period.
        cap = sum(4*(S >> a)*w for a in range(k+1, H+1))
        assert cap < rhoB
        # Exactly one maximal heavy cell per period 2w.
        accumulated += 4*(S >> (k+1))*w
        if accumulated >= rhoB and crossing is None:
            crossing = w
            assert accumulated//2 == rhoB//2
    assert crossing == S//16
    # Compare compressed formulas with literal arrays at smaller sizes.
    for h in range(1, 9):
        for k in range(1, h+1):
            p = 1 << k
            _, cap, _, heavy = inventory(([p]+[0]*(p-1))*(1 << (h-k)))
            for w in cap:
                assert cap[w] == ((1 << (h-k))*w if w < p else 0)
                assert len(heavy[w]) == ((1 << (h-k)) if 2*w == p else 0)


def constants():
    for j in range(2, 101):
        rho = Fraction(1, 256*j*(j-1))
        gamma = rho**j/16
        assert Fraction(3, 16)+4*rho < Fraction(1, 4)
        assert (j-1)*23*rho*16/3 <= Fraction(1, 2*j)
        assert Fraction(1, 2)-2*gamma-3*gamma/rho-Fraction(1, 32) > Fraction(1, 4)
        assert rho/(64*j)-2*gamma >= gamma
        if j == 2:
            assert gamma == Fraction(1, 4194304)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions execute")
    constants()
    sparse_block()
    print("Constants and compressed mixed block OK", flush=True)
    print("Window multiplicities:", cover_checks(), flush=True)
    print("Clock alignments:", alignment_checks(), flush=True)
    print("Gap arrays:", local_checks(), flush=True)
