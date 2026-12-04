---
problem: fix-free-codes-three-quarters
date: 2026-12-03
attempter: codex-attack-fix-free
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

Every finite binary length profile with Kraft sum at most $5/8+2^{-24}$ admits a fix-free code. This improves the general $5/8$ threshold without restrictions on the gaps or multiplicities. The construction reserves a border box for the first large level and uses retired border boxes to control profiles that have already accumulated enough mass before that level.

## Approach

The desired $3/4$ would follow from putting sufficiently many initial codewords in a single endpoint quadrant and completing in the other three quadrants. Yekhanin's argument starts that completion with quadrant mass $1/4$. I tried to enlarge this initial mass using the border-box and monotone-shadow methods of the November 30 attempt. The gap-one contribution is handled by collecting the first light levels in boxes that leave one row and column entirely unused. A heavy level either gives overlapping shadows in the reserved box or can be split across quadrants with a controlled loss.

## Claims

1. **[proved]** For every finite multiset of positive integer lengths of Kraft sum at most
   $$
   \frac58+2^{-24},
   $$
   there is a binary fix-free code realizing the multiset.

## Details

Let $a_\ell$ be the requested mass at length $\ell$, namely its multiplicity times $2^{-\ell}$. The density of a subset of $\{0,1\}^\ell$ is its size times $2^{-\ell}$. Write $Q_{ab}(\ell)$ for the words whose first bit is $a$ and last bit is $b$, for $\ell\ge2$. Each quadrant has density $1/4$. A shorter codeword in $Q_{ab}$ contributes exactly half its Kraft weight to the prefix shadow in each quadrant with first bit $a$, and half to the suffix shadow in each quadrant with last bit $b$. In particular, a word in $Q_{00}$ removes at most its own weight from $Q_{00}$ at any later level, and $Q_{01}$ and $Q_{10}$ have no prefix or suffix conflicts with each other. Within one level only duplicate words matter.

Put
$$
\tau=2^{-12},\qquad
\theta=\frac{23}{65536},\qquad
g=2^{-23},\qquad
P=\frac14+g,\qquad
p_0=\frac3{64}.
$$
We use $g<\theta^2$. If a length-one word is requested, exactly one can be present at the claimed threshold. Take it to be $0$. The remaining words have mass at most $1/4$ and can be chosen greedily in $Q_{11}$, since each word there removes at most its own weight at any later level. Henceforth all lengths are at least two. The empty profile is realized by the empty code.

### 1. Completion in the other quadrants

Suppose a partial fix-free code consists of words in $Q_{00},Q_{01},Q_{10}$ with weights $x,b_1,b_2$, respectively, where $0<x\le1/2$ and $0\le b_i\le1/4$. Let $m$ be the largest selected length in $Q_{00}$. Assume that all other selected words have length at most $m$, and all remaining requested words have length at least $m$. Define $D=1/4-x/2$. Completion is possible if
$$
K\le x+\frac14+\frac12\bigl(\max(b_1,D)+\max(b_2,D)\bigr).
\tag{1}
$$

To prove this, take the remaining lengths in increasing order and add to $Q_{01}$ until its weight is at least $D$, or until the list is exhausted. If its starting weight is at least $D$, leave that quadrant alone. At lengths above $m$, the $Q_{00}$ prefix shadow has density $x/2$ in $Q_{01}$, and the old $Q_{01}$ words block at most their own weight. At length $m$ the $Q_{00}$ contribution is $x_{<m}/2$, where $x_{<m}$ is the weight of the $Q_{00}$ words strictly shorter than $m$. The analogous statements hold for $Q_{10}$ by interchanging prefix and suffix.

Here is the rounding at the switch. The number $D$ is a multiple of $2^{-(m+1)}$. For an item of length $\ell\ge m+1$, both $D$ and the weights already used in the quadrant are multiples of $2^{-\ell}$. Thus the first crossing by such an item hits $D$ exactly. If the first crossing occurs at length $m$, the overshoot can be at most $2^{-(m+1)}$, which is supplied by the relaxation $(x-x_{<m})/2\ge2^{-(m+1)}$. More explicitly, at that level the blocking from words shorter than $m$ leaves at least $(1/4-x_{<m}/2-b_{<m})2^m$ positions. Subtracting the already selected length-$m$ positions in that quadrant gives enough space for the possible overshoot. The completed weight in each of these quadrants is at most $1/4$ because $D+2^{-(m+1)}\le1/4$ and the initial $b_i$ also satisfies this bound.

If both quadrants are reached and the request list still has words, their resulting weights $u_1,u_2$ satisfy $u_i\ge\max(b_i,D)$. At every remaining length, earlier words in $Q_{01}$ and $Q_{10}$ together block at most $(u_1+u_2)/2$ of $Q_{11}$ and no words in $Q_{00}$ block it. The remaining requested mass by (1) is at most $1/4-(u_1+u_2)/2$. Greedy assignment in $Q_{11}$ works because each new word blocks at most its own weight at later levels. In particular, (1) accommodates at least $1/2+x/2$, so apportioning mass $x\ge P$ to $Q_{00}$ suffices for the claimed bound.

We will also use a stopping rule within $Q_{00}$. If the current code leaves at least density $P-x$ available there at every eligible future length and all unassigned words are longer than the current code, then either all remaining words can be placed there or the $Q_{00}$ weight can be brought to at least $P$. Every further strictly earlier word in that quadrant decreases the guaranteed available density by at most its own weight. At length $\ell$, the integer number of available words is therefore at least the ceiling of $2^\ell$ times the remaining target weight, until the target is reached. Stop after that many words if the level permits, and otherwise take the whole level. The overshoot is less than $2^{-\ell}$, so $x<1/2$ whenever the stopping level is at least three. At a stopping level $m$, the remaining list begins at length at least $m$, as required by (1).

### 2. Packing the initial light levels

In this proof a level is light when $a_\ell\le\theta$, and any nonempty light level has $\ell\ge12$ because $\tau\le\theta<2\tau$. Consider the initial levels before the first level that is not light. Within their $Q_{00}$, use four-bit prefixes that begin in $0$ and four-bit suffixes that end in $0$. There are eight of each. Leave the prefix and suffix $0000$ out of the choices. The seven remaining prefixes and seven remaining suffixes give a grid of $49$ boxes of density $c=1/256$ at every relevant length. Choose any ordering of the allowed prefixes and the allowed suffixes, and process boxes in row-major order. For row and column indices $0\le i,j<7$ use the quotas
$$
F_{ij}=\frac{\binom{i+j}{i}}{32\cdot 2^{i+j}},
\qquad
X_{ij}=\tau\left\lfloor \frac{\alpha F_{ij}}{\tau}\right\rfloor,
\qquad
\alpha=\frac{771}{1024}.
$$
The ideal quotas satisfy
$$
\frac{F_{ij}}8+\frac1{16}\left(\sum_{j'<j}F_{ij'}+\sum_{i'<i}F_{i'j}\right)=c.
\tag{2}
$$

To see that the quotas can be filled, stream the light codewords in increasing length and stop each phase when its quota is reached. An item of length at least twelve has weight dividing $\tau$, so it can hit a quota without rounding. In the current box, shorter words with gap at least four block $1/16$ of their total weight per matching prefix row or suffix column. The two possible matches of words already in the current box contribute at most $X_{ij}/8$. By (2) and the scaling, all such short words block at most $\alpha c$. For each of the three gaps $d=1,2,3$, a shorter word has at most one prefix extension and one suffix extension in the target box because the new $d$ bits are fixed by its four-bit border. Its contribution per orientation is at most $2^{-d}$ times its weight. These gaps therefore contribute at most $(1+1/2+1/4)\theta=7\theta/4$. The remaining density is at least
$$
c-\alpha c-\frac74\theta=\theta .
$$
The density bound counts positions after removing strictly shorter shadows. The total requested density at the current level in this box is at most $\theta$, counting any positions already streamed in the box. Earlier boxes are disjoint at the same level. Thus there are enough distinct positions for the current request. Thus the construction is valid up to the sum of the quotas, $525/2048>P+\tau$. The finite identities and sums used here are checked by the exact code below.

If the initial light levels have enough mass to cross $P$, use this packing on their first sorted segment of mass at least $P$. The crossing uses at most $P+\tau$ and leaves a partial code to which (1) applies. If all levels are light and their total is below $P$, the packing realizes all of them. In the remaining case let $k$ be the first level with $a_k>\theta$, and let $p<P$ be the weight of the light code already placed in $Q_{00}$. None of its words uses the prefix or suffix $0000$.

### 3. The first heavy level after a substantial prefix

Suppose $p\ge p_0$. The first row of the grid has reached all its quotas. In units of $\tau$ these are $(96,48,24,12,6,3,1)$, totaling $190\tau< p_0$. At any length $\ell\ge k$, count with multiplicity the prefix and suffix shadows falling in the first box of the first row. Among the placed light words with gap at least four, those from that first box contribute $1/8$ of their mass, and all other words from that row contribute $1/16$ of their mass. Ignoring the at most three too-recent levels loses at most $3\theta/8$. Thus the multiplicity-weighted sum inside the first box has density at least
$$
\frac{96\tau}8+\frac{94\tau}{16}-\frac{3\theta}8
= c+\frac{171}{524288}>c+g .
$$
In all of $Q_{00}$, the sum of the prefix and suffix shadow densities counted with multiplicity is exactly $p$. The union inside the first box has density at most $c$. Subtracting its overcount from the global sum shows that at every length $\ell\ge k$, the light code leaves at least $P-p$ available in $Q_{00}$. The stopping rule followed by (1) completes the construction, including when $k$ is adjacent to the preceding occupied level.

### 4. The heavy level after a small prefix

Assume $p<p_0$. Write $a_k$ for the weight of the heavy level and $t$ for the available density at length $k$ in $Q_{00}$ after the light code. We have $1/4-p\le t\le1/4$.

**If $a_k\le t$.** When $k\ge12$, put a seed of $\lceil\theta 2^k\rceil$ words in the reserved box with both borders $0000$. Every position in that box is free because the old prefix and suffix rows were excluded. Its capacity $1/256$ exceeds $\theta+\tau$, and there are at least this many requested seed words since $a_k>\theta$. Choose the seed as a downward-closed set in its free coordinates. It is also downward-closed as a subset of the entire quadrant under coordinatewise order on its interior bits. Fill the rest of the request from the positions still available in $Q_{00}(k)$. When $k<12$ the earlier light code is empty. Use the whole level as the downward-closed seed in $Q_{00}(k)$.

The seed density $d$ is at least $\theta$. At each future length the prefix and suffix shadow events of the seed, conditioned on the two endpoint bits being zero, are both downward-closed and each has conditional mass $2d$. The Harris inequality gives overlap density at least $d^2$ in the full level. One proof of the inequality is induction on the number of independent fair bits. The within-bit conditional covariances are nonnegative by induction, and the two conditional means are ordered in the same direction as the bit varies, giving nonnegative covariance of the means. Thus with the entire prefix through length $k$ chosen, of weight $x=p+a_k$, the free density at all future lengths is at least $1/4-x+d^2\ge P-x$. If the target has already been reached, apply (1) directly. Otherwise the stopping rule followed by (1) completes the construction.

**If $a_k>t$.** Fill all available positions in $Q_{00}(k)$, so its accumulated weight is $x=p+t\ge1/4$, and let $\beta=a_k-t$ be the overflow at length $k$. If $x\ge P$, apply (1) with the overflow treated as unassigned. Otherwise there are $1/4-p/2$ free positions in density units at length $k$ in each of $Q_{01},Q_{10}$. If $\beta\ge33/256$, put as much of it as possible in $Q_{01}$ and the rest in $Q_{10}$. The two quadrants have enough capacity since $\beta\le K-x$ and $p<p_0$. The assigned weight $b_1$ in $Q_{01}$ is at least $33/256$. The right side of (1) is at least
$$
x+\frac14+\frac12(b_1+D)
=\frac38+\frac34x+\frac12 b_1\ge\frac58+\frac1{512}.
$$

For the remaining case $0<\beta<33/256$, take a downward-closed set $B^*$ of density $\beta+p/2$ in $Q_{01}(k)$, ordered on the interior coordinates. The requested count for $B^*$ is integral because all light lengths are strictly below $k$. Since their $Q_{01}$ shadow at length $k$ has density $p/2$, choose $\beta 2^k$ words of $B^*$ outside the shadow. Write $S$ for the upward-closed complement of $B^*$ within $Q_{01}(k)$.

For $\ell>k$, use words in $Q_{00}(\ell)$ whose length-$k$ prefix belongs to $S$ and whose bit at position $\ell-k+1$ is one. The length-$k$ prefix ends in one and the length-$k$ suffix starts in one, protecting against the chosen length-$k$ words of $Q_{00}$. Membership in $S$ protects against the overflow in $Q_{01}$, whose words also cannot be suffixes of a word ending in zero. The prefix condition by itself has density $\frac12(1/4-\beta-p/2)$ in the full level. Imposing the bit at position $\ell-k+1$ keeps at least half of this density. If the position falls inside the prefix it is either its last bit, already one, or an interior bit of the upward-closed set. If the position falls beyond the prefix it is a fresh fair bit, distinct from either endpoint.

Finally, within the prefix shadow of each older codeword, the constraint that bit $k$ is one halves its density in $Q_{00}$, since the old word is shorter than $k$ and bit $k$ is internal. Within the suffix shadow of an older word, the bit at position $\ell-k+1$ has the same property. Therefore the older code removes at most $p/2$ from the protected words, and a free density remains of at least
$$
\frac1{16}-\frac{\beta}{4}-\frac{5p}{8}
\ge \frac1{1024}>g .
$$
Use the stopping rule in $Q_{00}$ from its starting weight $x\ge1/4$, with the selected $Q_{01}$ words already in place. Any new $Q_{00}$ word blocks at most its own weight there. If the list is not exhausted, the resulting mass is at least $P$ and (1) applies with the already selected overflow and largest $Q_{00}$ length. This concludes the construction in all cases.

## Verification

The following checks the finite quota identity, their totals and the constant comparisons in exact rational arithmetic. The proof of realizability uses greedy counts and the shadow estimates above. Assigning the chosen words of each length to the corresponding list positions gives the frozen formulation. A length zero would contribute one to the Kraft sum, so the hypothesis excludes it.

```python
from fractions import Fraction
from math import comb

unit = Fraction(1, 4096)
theta = Fraction(23, 65536)
gain = Fraction(1, 2**23)
p0 = Fraction(3, 64)
capacity = Fraction(1, 256)
scale = Fraction(771, 1024)
ideal = [
    [Fraction(comb(i + j, i), 32 << (i + j)) for j in range(7)]
    for i in range(7)
]
for i, row in enumerate(ideal):
    for j, weight in enumerate(row):
        earlier_row = sum(row[:j])
        earlier_column = sum(ideal[k][j] for k in range(i))
        assert weight / 8 + (earlier_row + earlier_column) / 16 == capacity

quotas = [[unit * (scale * weight // unit) for weight in row] for row in ideal]
assert quotas[0] == [unit * n for n in (96, 48, 24, 12, 6, 3, 1)]
assert sum(quotas[0]) < p0
assert sum(map(sum, quotas)) == Fraction(525, 2048)
assert sum(map(sum, quotas)) > Fraction(1, 4) + gain + unit
assert (1 - scale) * capacity == Fraction(11, 4) * theta
overcount = quotas[0][0] / 8 + sum(quotas[0][1:]) / 16 - 3 * theta / 8
assert overcount - capacity == Fraction(171, 524288) > gain
assert unit <= theta < 2 * unit
assert gain < theta**2
assert theta + unit < capacity
assert Fraction(1, 16) - Fraction(33, 256) / 4 - 5 * p0 / 8 == Fraction(1, 1024) > gain
```

## Dead ends

Completing by the quadrant lemma at the full $3/4$ target would require weight $1/2$ in $Q_{00}$. The reserved seed supplies a much smaller improvement, and even the fixed grid quotas for light levels cannot reach that weight. For unrestricted profiles, the first heavy level can occur before any quota is reached, so a proof based only on retired boxes leaves this obstruction in place. The downward-closed seed and overflow cases supply the missing positive slack at $5/8$, while the unrestricted $3/4$ target remains open.

## Novelty check

The earlier attempts handle small per-level mass, restricted gaps, and bounded length ratios. The November 30 attempt records numerical support for an unconditional improvement and identifies gap one as the obstacle in its analytic argument. The December 2 border recurrence supplies the Pascal coefficients behind (2). Here the reserved row and column are compatible with every gap, and the first-row multiplicity count gives positive slack regardless of the heavy level's gap. The other two attempts use marker constructions for bounded intervals. I searched for “binary fix-free universal Kraft threshold strictly above 5/8,” “fix-free greater than 5/8 unconditional,” and recent work citing the three-length theorem. Yekhanin gives the published unrestricted $5/8$ bound, and the works of Kukorelly–Zeger, Congero–Zeger, and Gao–Shan restrict the admissible profiles. I did not find a prior unrestricted binary bound above $5/8$.

## References

- Earlier attempts [2026-11-30-gemini-4-neon-threshold-and-search.md](2026-11-30-gemini-4-neon-threshold-and-search.md), [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md), and [2026-12-03-codex-wave-fix-free.md](2026-12-03-codex-wave-fix-free.md).
- R. Ahlswede, B. Balkenhol and L. Khachatrian, [Some properties of fix-free codes](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/118.pdf), 1996.
- S. Yekhanin, [Improved upper bound for the redundancy of fix-free codes](https://doi.org/10.1109/TIT.2004.836703), *IEEE Trans. Inf. Theory*, 2004. [Author preprint](https://arxiv.org/abs/cs/0408017).
- Z. Kukorelly and K. Zeger, [Sufficient conditions for existence of binary fix-free codes](https://doi.org/10.1109/TIT.2005.855581), *IEEE Trans. Inf. Theory*, 2005.
- S. Congero and K. Zeger, [The 3/4 conjecture for fix-free codes with at most three distinct codeword lengths](https://doi.org/10.1109/TIT.2022.3218212), *IEEE Trans. Inf. Theory*, 2023. [Reprint in the first author's dissertation, Chapter 4](https://escholarship.org/content/qt7933q81d/qt7933q81d.pdf#page=123).
- W. Gao and Z. Shan, [The 3/4 conjecture for q-ary fix-free codes with at most three distinct codeword lengths](https://arxiv.org/abs/2609.18237), preprint, 2026.
