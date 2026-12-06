"""Exact exhaustive search for one length profile: lengths {3: 1, 4: 6, 5: 1, 8: 56} (Kraft sum exactly 3/4), the only
L = 8 profile not resolved by the heuristic in ff_verify_independent.c.  Enumerates the length-3 word up to complement
symmetry (0xx..), all 6-subsets of compatible length-4 words, all compatible length-5 words, and counts length-8 words
having no codeword as prefix or suffix.  Prints a witness code (re-checked pairwise) if one exists."""
import itertools
def fb(c, i, j):           # bitmask over length-j words with length-i word c as prefix or suffix
    m = 0; sh = j - i
    for t in range(1 << sh):
        m |= 1 << ((c << sh) | t); m |= 1 << ((t << i) | c)
    return m
def ok_pair(a, la, b, lb):  # a shorter or equal; fix-free compatibility
    if la == lb: return a != b
    return (b >> (lb - la)) != a and (b & ((1 << la) - 1)) != a
found = None
for c3 in range(4):        # complement symmetry: first bit 0
    w4 = [w for w in range(16) if ok_pair(c3, 3, w, 4)]
    for S in itertools.combinations(w4, 6):
        F8 = fb(c3, 3, 8)
        for w in S: F8 |= fb(w, 4, 8)
        if 256 - bin(F8).count('1') < 56: continue
        for c5 in range(32):
            if not ok_pair(c3, 3, c5, 5) or not all(ok_pair(w, 4, c5, 5) for w in S): continue
            G = F8 | fb(c5, 5, 8)
            if 256 - bin(G).count('1') >= 56:
                found = (c3, S, c5, [x for x in range(256) if not (G >> x) & 1][:56]); break
        if found: break
    if found: break
if found:
    c3, S, c5, w8 = found
    code = [(c3, 3)] + [(w, 4) for w in S] + [(c5, 5)] + [(w, 8) for w in w8]
    assert all(ok_pair(a, la, b, lb) for (a, la), (b, lb) in itertools.permutations(code, 2) if la <= lb and (a, la) != (b, lb))
    fmt = lambda v, l: format(v, f'0{l}b')
    print("witness found (re-checked fix-free):", fmt(c3, 3), [fmt(w, 4) for w in S], fmt(c5, 5), f"+ {len(w8)} words of length 8")
else:
    print("NO fix-free code exists for profile {3:1, 4:6, 5:1, 8:56}  -> counterexample to the 3/4 conjecture")
