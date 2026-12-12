"""Exhaustive check of the residual case in the four-state reduction
(attempts/cerny-conjecture/2026-12-12-claude-opus-5-5-four-state-reduction.md).

Part 1 (the proof step, Claim 4): states Q = {0,1,2,3}, universe U of 18 transformations
    G0 = permutations pi with pi(0) in {0,1}                       (12 maps)
    N0 = maps with kernel pair {0,1} and image {1,2,3}             ( 6 maps)
For every subset L of U (2^18 subsets) we compute the exact reset threshold by BFS on the
subset automaton and check rt(L) <= 9 = (4-1)^2 whenever L is synchronizing.

Part 2 (statistics, not needed for the proof): minimal synchronizing subsets of U, maximal
non-synchronizing subsets of U, and the extremal (rt = 9) subsets.

Part 3 (sanity check of Claims 1-3 on random automata): for random synchronizing automata on
4 states with 1..6 letters we recompute the case split of the proof and check that the
bound claimed for that case holds.

Runtime: about 20 s (pure Python 3, no dependencies).  Deterministic (seed 20261212).
"""
import itertools
import random
from collections import Counter, deque

n = 4
Q = frozenset(range(n))
PAIRS = [frozenset(p) for p in itertools.combinations(range(n), 2)]
TRIPLES = [frozenset(p) for p in itertools.combinations(range(n), 3)]


def img(S, x):
    return frozenset(x[s] for s in S)


def dist_to_singleton(L, start=Q):
    """Length of a shortest word w over L with |start . w| <= 1, or None."""
    if len(start) <= 1:
        return 0
    dist = {start: 0}
    dq = deque([start])
    while dq:
        S = dq.popleft()
        for x in L:
            T = img(S, x)
            if T not in dist:
                dist[T] = dist[S] + 1
                if len(T) == 1:
                    return dist[T]
                dq.append(T)
    return None


def dist_to_rank(L, start, r):
    """Length of a shortest word w with |start . w| <= r, or None."""
    if len(start) <= r:
        return 0
    dist = {start: 0}
    dq = deque([start])
    while dq:
        S = dq.popleft()
        for x in L:
            T = img(S, x)
            if T not in dist:
                dist[T] = dist[S] + 1
                if len(T) <= r:
                    return dist[T]
                dq.append(T)
    return None


# ---------------------------------------------------------------- Part 1
G0 = [p for p in itertools.permutations(range(n)) if p[0] in (0, 1)]
N0 = [(t[0], t[0], t[1], t[2]) for t in itertools.permutations([1, 2, 3])]
U = G0 + N0
assert len(G0) == 12 and len(N0) == 6
for y in N0:
    assert y[0] == y[1] and img(Q, y) == frozenset({1, 2, 3})

rt = {}
hist = Counter()
for mask in range(1 << len(U)):
    L = [U[i] for i in range(len(U)) if mask >> i & 1]
    r = dist_to_singleton(L)
    rt[mask] = r
    if r is not None:
        hist[r] += 1
nsync = sum(hist.values())
print("Part 1: subsets of U:", 1 << len(U), " synchronizing:", nsync)
print("        reset-threshold histogram:", sorted(hist.items()))
assert max(hist) <= 9, "COUNTEREXAMPLE"
print("        max rt =", max(hist), "<= 9  OK")

# ---------------------------------------------------------------- Part 2
def is_sync(m):
    return rt[m] is not None

bits = range(len(U))
minimal = [m for m in rt if is_sync(m) and all(not is_sync(m & ~(1 << i)) for i in bits if m >> i & 1)]
full = (1 << len(U)) - 1
maximal_ns = [m for m in rt if not is_sync(m) and all(is_sync(m | (1 << i)) for i in bits if not m >> i & 1)]
print("Part 2: minimal synchronizing subsets:", len(minimal),
      " sizes", sorted(Counter(bin(m).count("1") for m in minimal).items()),
      " rt", sorted(Counter(rt[m] for m in minimal).items()))
print("        maximal non-synchronizing subsets:", len(maximal_ns),
      " sizes", sorted(Counter(bin(m).count("1") for m in maximal_ns).items()))
ext = [m for m in rt if rt[m] == 9]
ext_min = [m for m in ext if all(rt[m & ~(1 << i)] != 9 for i in bits if m >> i & 1)]
print("        rt = 9 subsets:", len(ext), "; inclusion-minimal among them:")
for m in ext_min:
    print("          ", [U[i] for i in bits if m >> i & 1])

# ---------------------------------------------------------------- Part 3
def kernel_pairs(x):
    return {frozenset((s, t)) for s, t in itertools.combinations(range(n), 2) if x[s] == x[t]}


def case_bound(L):
    """Return (case label, bound proved for that case in the attempt)."""
    ranks = [len(img(Q, x)) for x in L]
    if min(ranks) <= 2:
        return "1", 1 + 6
    K = set().union(*(kernel_pairs(x) for x in L))
    if len(K) >= 2:
        return "2", 9
    (kappa,) = K
    if any(kappa <= img(Q, x) for x in L if len(img(Q, x)) == 3):
        return "3i", 8
    l2 = dist_to_rank(L, Q, 2)
    if l2 <= 3:
        return "3ii", l2 + 6
    return "3iii", 9


rng = random.Random(20261212)
cases = Counter()
checked = 0
while checked < 20000:
    k = rng.randint(1, 6)
    L = [tuple(rng.randrange(n) for _ in range(n)) for _ in range(k)]
    r = dist_to_singleton(L)
    if r is None:
        continue
    lab, b = case_bound(L)
    assert r <= b, (L, r, lab, b)
    if lab == "3iii":
        # the residual case must embed in U after relabelling: check the structure claims
        (kappa,) = set().union(*(kernel_pairs(x) for x in L))
        nonperm_imgs = {img(Q, x) for x in L if len(img(Q, x)) == 3}
        assert len(nonperm_imgs) == 1, L
        (Aimg,) = nonperm_imgs
        (a,) = Q - Aimg
        assert a in kappa
        for x in L:
            if len(img(Q, x)) == 4:
                assert x[a] in kappa, L
    cases[lab] += 1
    checked += 1
print("Part 3: random synchronizing automata checked:", checked, " by case:", sorted(cases.items()))
print("ALL CHECKS PASSED")
