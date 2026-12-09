"""Exact integer/rational checks for 2026-12-08-claude-opus-5-5-overlap-universality.md.

State convention (as in four_message_feedback.py): integer score = initial score + mismatch
count; cutoff 0 at horizon h; count = number of the 2^h output words on which some label
ends with score <= 0, maximized over feedback questions.  A question is a mask S; the two
children increment S and its complement (output-label symmetry lets us keep bit 0 in S).

Usage: python3 overlap_universality.py [quick|full]
"""
import sys
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb

FULL_RUN = len(sys.argv) > 1 and sys.argv[1] == "full"


# ---------------------------------------------------------------- sorted-tuple DP (small M)
def make_tuple_dp(M):
    full = (1 << M) - 1
    actions = tuple(range(1, full + 1, 2))

    def child(s, m):
        return tuple(sorted(min(x + ((m >> i) & 1), 1) for i, x in enumerate(s)))

    @cache
    def V(s, h):
        if s[0] + h <= 0:
            return 2 ** h
        if s[0] > 0:
            return 0
        return max(Q(s, h, m) for m in actions)

    def Q(s, h, m):
        return V(child(s, m), h - 1) + V(child(s, m ^ full), h - 1)

    return actions, child, V, Q


# ---------------------------------------------------------------- 1. five-message rank rule
def check_five_rule(H):
    """Rule {1,3}|{2,4,5} by current rank attains the optimum count at every state."""
    actions, child, V, Q = make_tuple_dp(5)
    rule = 0b00101

    @cache
    def W(s, h):
        if s[0] + h <= 0:
            return 2 ** h
        if s[0] > 0:
            return 0
        return W(child(s, rule), h - 1) + W(child(s, rule ^ 31), h - 1)

    n = 0
    for h in range(1, H + 1):
        for s in combinations_with_replacement(range(1 - h, 2), 5):
            assert W(s, h) == V(s, h), (h, s)
            n += 1
    return n


# ---------------------------------------------------------------- 2. cutoff universality
def hist_dp():
    """State (h, c): c[j] = number of live labels with score j-(h-1), j = 0..h-1."""
    def children(h, c, k):
        out = []
        for inc in (k, tuple(a - b for a, b in zip(c, k))):
            win, nc = False, [0] * (h - 1)
            for j in range(h):
                s = j - (h - 1)
                for cnt, d in ((inc[j], 1), (c[j] - inc[j], 0)):
                    if cnt:
                        ns = s + d
                        if ns <= -(h - 1):
                            win = True
                        elif ns <= 0:
                            nc[ns + h - 2] += cnt
            out.append((win, tuple(nc)))
        return out

    @cache
    def V(h, c):
        if sum(c) == 0:
            return 0
        if h == 0:
            return 1
        return max(Qk(h, c, k) for k in product(*[range(x + 1) for x in c]))

    def Qk(h, c, k):
        total = 0
        for win, cc in children(h, c, k):
            total += 2 ** (h - 1) if win else V(h - 1, cc)
        return total

    return V, Qk


def check_universality(M, H):
    """For every integer score multiset (min 0) and horizon h <= H, some question is optimal
    simultaneously for all cutoffs t.  Returns number of states checked."""
    V, Qk = hist_dp()
    n = 0
    for h in range(1, H + 1):
        for comp in combinations_with_replacement(range(h + 1), M):
            if comp[0]:
                continue
            ah = [0] * (h + 1)
            for s in comp:
                ah[s] += 1
            acts = list(product(*[range(x + 1) for x in ah]))
            common = None
            for t in range(h):
                win, c = False, [0] * h
                for s, cnt in enumerate(ah):
                    r = s - t
                    if cnt and r <= -h:
                        win = True
                    elif cnt and r <= 0:
                        c[r + h - 1] += cnt
                if win or not sum(c):
                    continue
                vals = {}
                for a in acts:
                    k = [0] * h
                    for s, cnt in enumerate(ah):
                        r = s - t
                        if -h < r <= 0:
                            k[r + h - 1] += a[s]
                    vals[a] = Qk(h, tuple(c), tuple(k))
                best = max(vals.values())
                S = {a for a in acts if vals[a] == best}
                common = S if common is None else common & S
            assert common is None or common, ("not universal", M, h, comp)
            n += 1
    return n


# ---------------------------------------------------------------- 3. six-message witness
def six_witness():
    """At horizon 8, (0,1,1,1,1,1) and (0,4,4,4,4,4) have the same rank order but disjoint
    sets of optimal questions (up to permuting tied labels)."""
    actions, child, V, Q = make_tuple_dp(6)

    def kind(m):  # (is leader on the side?, how many trailing labels on the leader's side)
        trailing_with_leader = sum(((m >> i) & 1) for i in range(1, 6))
        return trailing_with_leader  # bit 0 (leader) is always set

    out = {}
    for g, t in ((1, 3), (4, 5)):
        s = tuple(x - t for x in (0, g, g, g, g, g))
        vals = {m: Q(s, 8, m) for m in actions}
        best = max(vals.values())
        out[g] = (best, sorted({kind(m) for m in actions if vals[m] == best}),
                  {kind(m): vals[m] for m in actions})
    # g=1, cutoff 3: only questions with 2 trailing labels beside the leader (3 opposite).
    assert out[1][1] == [2] and out[1][0] == 252
    # g=4, cutoff 5: only questions with 1 trailing label beside the leader (4 opposite).
    assert out[4][1] == [1] and out[4][0] == 254
    return out


# ---------------------------------------------------------------- 4. overlap identity
def exact_map_error(M, n, p):
    q = 1 - p
    z = p / q

    @cache
    def S(d, h):  # max over strategies of sum over leaves of z^(min final score), d sorted, min 0
        if h == 0:
            return Fraction(1)
        best = None
        for m in range(1, 1 << M, 2):
            tot = Fraction(0)
            for mm in (m, m ^ ((1 << M) - 1)):
                e = [x + ((mm >> i) & 1) for i, x in enumerate(d)]
                mn = min(e)
                e = tuple(sorted(min(x - mn, h) for x in e))  # gap >= h-1+1 never becomes min
                tot += z ** mn * S(e, h - 1)
            best = tot if best is None or tot > best else best
        return best

    return 1 - q ** n * S((0,) * M, n) / M


def overlap_formula(M, n, p):
    V, _ = hist_dp()
    q = 1 - p
    z = p / q
    total = Fraction(0)
    for t in range(n):
        c = [0] * n
        c[n - 1 - t] = M  # all labels at score -t
        Nstar = V(n, tuple(c))
        ex = M * sum(comb(n, j) for j in range(t + 1)) - Nstar
        total += (1 - z) * z ** t * ex
    total += (M - 1) * 2 ** n * z ** n
    return q ** n * total / M


def check_identity():
    rows = []
    for p in (Fraction(1, 9), Fraction(1, 4), Fraction(2, 5)):
        for M in (2, 3, 4, 5):
            for n in range(1, 9 if M <= 4 else 7):
                a, b = exact_map_error(M, n, p), overlap_formula(M, n, p)
                assert a == b, (M, n, p, a, b)
                rows.append((p, M, n, a))
    assert exact_map_error(3, 2, Fraction(1, 9)) == Fraction(43, 243)
    return rows


if __name__ == "__main__":
    H5 = 28 if FULL_RUN else 16
    print(f"five-message rule {{1,3}}|{{2,4,5}} optimal at {check_five_rule(H5)} states (h<={H5})")
    grid = ([(4, 12), (5, 11), (6, 12), (7, 8), (8, 10), (10, 7), (16, 5)] if FULL_RUN
            else [(4, 9), (5, 9), (6, 8), (7, 7), (8, 6)])
    for M, H in grid:
        print(f"cutoff-universal question exists: M={M}, h<={H}, states={check_universality(M, H)}")
    w = six_witness()
    print("six-message witness (best count, optimal #trailing beside leader):",
          {g: w[g][:2] for g in w}, "values:", {g: w[g][2] for g in w})
    rows = check_identity()
    print(f"overlap identity = exact optimal MAP error in {len(rows)} cases; e.g.",
          [(str(p), M, n, str(e)) for p, M, n, e in rows[:3]])
