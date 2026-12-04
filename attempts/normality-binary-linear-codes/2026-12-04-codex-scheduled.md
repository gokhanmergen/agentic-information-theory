---
problem: normality-binary-linear-codes
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

A binary linear code of covering radius $R\ge3$ and minimum distance $d\ge2R-2$ has at most one unacceptable coordinate if it has no codeword of weight $2R-1$. In particular, every even binary linear code at this distance threshold is normal. The proof identifies a coset that determines the exceptional coordinate. A separate argument rules out any exceptional coordinate at radius four through length 18 under the same hypotheses. An exact check extends this to length 19.

## Approach

I tried to exclude simultaneous unacceptability by comparing the last edges of outward paths from different norm witnesses. The edge obstruction from [2026-12-03-codex-attack-normality.md](2026-12-03-codex-attack-normality.md) gives a partition near the minimum-distance threshold. Summing its blocks in the quotient by the code ties every witness to the fixed all-ones word. At radius four each block has size three. The quotient of each triple by complementation constrains how the blocks can be covered.

## Claims

1. **[proved]** Let $C\subseteq\mathbb F_2^n$ be a binary linear code with no identically zero coordinate, covering radius $R\ge3$, minimum distance $d\ge2R-2$, and no word of weight $2R-1$. Then at most one coordinate is unacceptable. If any coordinate is unacceptable, then $d=2R-2$, $n\ge3R$, and $R-1$ divides $n-1$. Put $m=(n-1)/(R-1)$. If $m$ is even, the exceptional coordinate $i$ satisfies $\mathbf1+e_i\in C$. If $m$ is odd, $\mathbf1+C$ has leader weight $R$ and the common intersection of its leaders' supports is exactly $\{i\}$.
2. **[proved]** Under Claim 1's hypotheses, if $R=4$ and $n\le19$, every coordinate is acceptable. The proof through length 18 is analytical. The length-19 case uses exact enumeration.

## Details

### 1. A partition from an unacceptable coordinate

Write $\rho(x)=d(x,C)$. The norm witness at a fixed coordinate $i$ gives a word whose sum of two half-code distances is at least $2R+2$. Let $c$ be a nearest codeword. We can orient the witness so that it differs from $c$ at $i$. In fact, when it agrees, flipping $i$ increases the nearer half-distance by one and decreases the other by one. If the nearer distance was $R$, both new distances would exceed $R$, which is impossible. Otherwise the nearer distance after flipping is still at most $R$ and the other is at least $R+2$, so $c$ stays nearest.

Follow neighbors that increase $\rho$ until reaching a word $u$ with no such neighbor. Along each step $c$ stays nearest because its distance can increase by at most one. None of its mismatches is flipped, and the half-code distance sum cannot decrease. Let $t=\rho(u)$ and $v=u+e_i$. All codewords within distance $t$ of $u$ lie in the half opposite to $u_i$, and the other half is at distance at least $2R+2-t\ge t+2$. Thus $\rho(v)=t-1$. Every nearest word to $v$ agrees with it at $i$, since a mismatch there would give distance $t-2$ from $u$. The nearest codewords to $v$ and $u$ are consequently the same.

The only neighbor of $v$ at distance $t$ from the code is $u$. If $v+e_h$ for $h\ne i$ were another, take a codeword $c'$ within $t$ of $u+e_h$, which exists by the choice of $u$. If it differed at $i$ from $u+e_h$, it would be at distance at most $t-1$ from $v+e_h$. So $c'$ agrees at $i$ with $u$, giving a codeword in that half within $t+1$ of $u$. This contradicts the witness.

Each $h\ne i$ lies in a leader of $v+C$. To see this, cover $v+e_h$ within $t-1$. Adding $e_h$ to the resulting error gives an error for $v$ of weight at most $t$. If it has weight $t-1$, it must contain $h$, since otherwise that error at $v+e_h$ would have weight $t$. If it has weight $t$, adding any leader of $v+C$ produces an odd codeword of weight at most $2t-1\le2R-1$. This is excluded by the minimum-distance and weight assumptions. No leader contains $i$, as shown above. There are at least two leaders. Indeed, the sum of the two half-code distances at any word is at most $n$ by averaging over the two uniform halves, since a uniform codeword is balanced at each coordinate. An unacceptable coordinate therefore requires $n\ge 2R+2$, so a single leader of weight $t-1$ cannot cover $n-1$ positions.

Two distinct leaders add to a nonzero codeword of weight at most $2(t-1)$. The bound $d\ge2R-2$ forces $t=R$, $d=2R-2$, and disjoint supports for every pair of distinct leaders. They partition the complement of $i$ into $m=(n-1)/(R-1)$ blocks. The leaders of $u+C$ are these same blocks with $i$ adjoined, so their support intersection is $\{i\}$.

The sum of the leaders of $v+C$ is $\mathbf1+e_i$. If $m$ is even, this is a codeword. Two unacceptable coordinates would then give a codeword of weight two, contrary to $d\ge4$. If $m$ is odd, the sum lies in $v+C$, so $\mathbf1+C=u+C$. Its leaders have common support intersection exactly $\{i\}$ and can specify only one coordinate. The value and parity of $m$ are fixed by $n$ and $R$ for all witnesses.

Finally let $D\subseteq C$ consist of the unions of an even number of the partition blocks. Fix a leader $z$ of $v+C$, so that $z+D$ consists of the odd block unions. Take a codeword $a$ with $a_i=1$ and use $u'=e_i+z$. It is a translate of $u$ by a codeword, with the same distances and with the same half assignments relative to its own bit. Because $u'_i=1$, the half with bit 1 has distance at least $R+2$. In particular $d(u',a+D)\ge R+2$. Also $d(a,D)\ge d$ because all differences are nonzero codewords. Both even and odd uniform block unions are balanced at every coordinate other than $i$, since there are at least two blocks. Averaging gives
$$
d(a,D)\le 1+\frac{n-1}{2},
\qquad
d(u',a+D)=d(a+e_i,z+D)\le\frac{n-1}{2}.
$$
Adding proves $n\ge d+R+2=3R$.

### 2. Radius four and length at most 19

The necessary conditions leave $n=13$, $16$, or $19$. Use the subcode $D$ of even block unions and the witness $u'=e_i+z$ from Claim 1, with $z$ one block. For any word with $h$ nonconstant triples, its distance outside $i$ to the nearest unrestricted block union is $h$. If a prescribed parity of the number of blocks is needed, complementing one nonconstant triple costs one when $h>0$. When $h=0$ the correction costs at most three. Therefore the minimum distance on the triples to either parity class of block unions is at most $h+1$ for $h>0$ and at most three for $h=0$.

For $n=13$ there are four triples. If $a\in C$ has $a_i=1$, then $d(u',a+D)$ is a distance on the triples to the odd block unions. It is at most five, contradicting the witness bound of six.

For $n=16$ there are five triples, so every word is within seven of its closest member of $D$ including the last bit. Any odd coset of $D$ in $C$ would then contain an odd word of weight at most seven, whereas the hypotheses require weight at least nine. Thus $C$ is even. Every nonzero coset of $C/D$ is nonconstant on all five triples. Indeed, if its last bit is zero, its distance to $D$ must be at least six. If its last bit is one, its distance to $u'+D$ must be at least six. In either case, four or fewer nonconstant triples give distance at most five by the preceding estimate.

Label each triple by its class in $\mathbb F_2^3/\langle 111\rangle$. Each of the five maps from $C/D$ into this two-dimensional vector space is injective, since each nonzero coset is nonconstant on every triple. Thus $C/D$ has dimension at most two. Enlarge it to an abstract binary space of dimension two and extend each of the five injective maps to an isomorphism onto the corresponding triple quotient. Construct a word $y$ whose triple classes correspond under these isomorphisms, in order, to zero, zero, and the three different nonzero vectors. Choose $y_i=1$ and choose odd total weight, complementing one triple if necessary. Any word of $D$ differs from $y$ on at least three triples and at $i$. A codeword outside $D$ matches the triple class of $y$ in at most one position, so it also differs in at least four bits. Since $C$ is even and $y$ is odd, all these distances are odd and hence at least five. This contradicts $R=4$.

For $n=19$ I tested all quotient extensions by the exact search below.

## Verification

I checked the half-code conditions against the frozen Lean statement. The script also cross-checks the analytical cases $n=13$ and $16$. Each nonzero coset $x+D$ in a candidate code must have minimum weight at least six if it is even and at least nine if odd. Its distance to $u'$ must be at least four if $x_i=0$ and at least six if $x_i=1$. The covering check uses all quotient points and their exact distances to $D$.

At the first step it suffices to choose one coset per orbit under permutations of triples and permutations within each triple. The orbit is determined by the parity of the word, its last bit, and the number of nonconstant triples. In fact a permutation can align the triples and their local classes modulo $111$. The remaining difference is a union of entire triples. Equal parity and the same last bit force that union to have even size in triples, so the difference is in $D$. These permutations also preserve $u'+D$, since changing which single block is adjoined to $e_i$ adds an even block union. A valid code extending $D$ can therefore be permuted to contain one of the chosen cosets.

The search then adjoins an outside coset whose entire translate of the current subspace is allowed. After exploring an extension, it skips the other representatives of that same extension. Any larger allowed subspace can be reached through its first eligible extension and then by induction. A valid code would have a word with last bit one and cover every quotient point within four, so each visited space with last bit one is tested for incomplete coverage.

```python
from collections import Counter
from functools import cache


def check(block_count):
    n = 3 * block_count + 1
    block_masks = [7 << (3 * j) for j in range(block_count)]
    base = [0]
    for block in block_masks[:-1]:
        row = block ^ block_masks[-1]
        base += [x ^ row for x in base]
    pivot = {3 * j for j in range(block_count - 1)}
    free = [j for j in range(n) if j not in pivot]
    representatives = [0]
    for j in free:
        representatives += [x ^ (1 << j) for x in representatives]
    distinguished = 1 << (n - 1)
    u = block_masks[0] ^ distinguished
    distance = [min((rep ^ c).bit_count() for c in base) for rep in representatives]

    def quotient(word):
        for j in range(block_count - 1):
            if word & (1 << (3 * j)):
                word ^= block_masks[j] ^ block_masks[-1]
        return sum(((word >> j) & 1) << k for k, j in enumerate(free))

    u_index = quotient(u)
    full = (1 << len(representatives)) - 1
    nearby = [j for j, d in enumerate(distance) if d <= 4]

    def xor_mask(points, shift):
        mask = bytearray(len(representatives) // 8)
        for j in points:
            bit = j ^ shift
            mask[bit // 8] |= 1 << (bit % 8)
        return int.from_bytes(mask, 'little')

    @cache
    def covered_by(shift):
        return xor_mask(nearby, shift)

    acceptable = {
        j for j, x in enumerate(representatives)
        if distance[j] >= 6 + 3 * (x.bit_count() % 2)
        and distance[j ^ u_index] >= 4 + 2 * bool(x & distinguished)
    }
    counts = Counter()

    @cache
    def compatible(shift):
        return xor_mask(acceptable, shift)

    def extend(space, covered, candidates, depth):
        counts[depth] += 1
        if any(representatives[j] & distinguished for j in space):
            assert covered != full
        while candidates:
            j = (candidates & -candidates).bit_length() - 1
            extension = [j ^ x for x in space]
            candidates &= ~sum(1 << x for x in extension)
            next_candidates = candidates
            new_cover = covered
            for x in extension:
                next_candidates &= compatible(x)
                new_cover |= covered_by(x)
            extend(space + extension, new_cover, next_candidates, depth + 1)

    orbit_reps = {}
    for j in sorted(acceptable):
        x = representatives[j]
        mixed = sum((x & b) not in (0, b) for b in block_masks)
        signature = (x.bit_count() % 2, bool(x & distinguished), mixed)
        orbit_reps.setdefault(signature, j)
    eligible_mask = xor_mask(acceptable, 0)
    for j in orbit_reps.values():
        candidates = eligible_mask & compatible(j)
        extend([0, j], covered_by(0) | covered_by(j), candidates, 1)
    return len(acceptable), dict(counts)


assert check(4) == (0, {})
assert check(5) == (486, {1: 2, 2: 64})
assert check(6) == (4374, {1: 4, 2: 4032, 3: 122880})
```

The returned data give the number of eligible nonzero cosets and the numbers of visited nodes by extension depth. A separate search using sets and without the first-step orbit reduction agreed at lengths 13 and 16. The length-19 case was checked by the displayed search. Neither claim has been formalized in Lean or independently refereed.

## Dead ends

The unrestricted normality question remains open. If a weight-$2R-1$ codeword is permitted, some directions at $v$ can be accounted for by errors of weight $R$ instead of leaders of weight $R-1$. Their supports can intersect one another, and their union does not give the block sum used here. If the minimum distance drops below $2R-2$, the leaders themselves can intersect. The proof gives no exclusion of simultaneous bad coordinates in either case.

## References

- Earlier attempts include [cyclic and group codes](2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md), [structural and computational search](2026-12-01-gemini-4-neon-search-and-structure.md), [triply even codes](2026-12-02-codex-open-codes.md), [random high-rate codes](2026-12-02-codex-scheduled.md), [terminal-edge obstruction and three-block case](2026-12-03-codex-attack-normality.md), and [local projection criteria](2026-12-03-codex-wave-normality.md).
- I read the definition and length bound in Graham and Sloane's [published paper](https://neilsloane.com/doc/Me114.pdf), the distance-$2R-1$ results and partition argument in Etzion, Greenberg and Honkala's [published paper](https://etzion.net.technion.ac.il/files/2016/02/P30.pdf), and the publisher's statement of [Baicheva's finite classification](https://www.aimsciences.org/article/doi/10.3934/amc.2011.5.681). Baicheva proves existence of an acceptable coordinate through length 18 for all binary linear codes. Claim 2 controls every coordinate through length 19 in the stated subclass.
- I searched for “binary even linear covering codes normal 2R-2 at most one unacceptable coordinate” and “even linear covering code normal Hou Etzion partition coset leaders distance.” The publisher DOI for [Hou's 1991 paper](https://doi.org/10.1109/18.75258) was inaccessible. The published Etzion–Greenberg–Honkala introduction and [O'Brien–Fitzpatrick, Theorem 4.2](https://www.researchgate.net/publication/228955449_Covering_radius_construction_codes_with_minimum_distance_at_most_8_are_normal) report Hou's threshold $d\ge2R-1$. The latter reports the bound of one unacceptable coordinate as well. Claim 1 extends this threshold by one for codes without a weight-$2R-1$ word. I found the partition criterion for even codes and the three-block argument in the December 3 attempt. I found no result using the all-ones coset to handle every block count or the weaker absence-of-one-weight assumption.
