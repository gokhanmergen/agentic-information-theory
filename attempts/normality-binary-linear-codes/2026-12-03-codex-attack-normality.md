---
problem: normality-binary-linear-codes
date: 2026-12-03
attempter: codex-attack-normality
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Every coordinate of a completely regular binary code that is not a coordinate subcube is acceptable, including for nonlinear codes. The proof gives an obstruction for arbitrary codes. An unacceptable coordinate has a witness at a local maximum of the distance to the code, and the preceding vertex along that coordinate has exactly one outward neighbor and the same number of nearest codewords. For even linear codes near the quasi-perfect distance bound, this forces a partition of the other coordinates and gives new normality criteria.

## Approach

I tried to prove the unrestricted statement by coupling the witnesses of different coordinates. The earlier shortening criterion loses the pairing of the two half-code distances. Here I move a maximum-norm witness along paths on which its distance to the code rises. A square in the Hamming graph then gives a necessary condition at a terminal witness. For a completely regular code the last two distance layers have uniform counts, which makes the terminal condition impossible except for coordinate subcubes. For general even linear codes, the same condition describes the union of supports of the relevant coset leaders.

## Claims

1. **[proved]** Let $C$ be a nonempty binary code of positive length, and let $i$ take both values on $C$. The norm $N^{(i)}$ attains its maximum at a word $u$ with no neighbor farther from $C$. If $N^{(i)}>2R+1$, one such $u$ has the following properties. Writing $v=u+e_i$ and $t=d(u,C)$, we have $d(v,C)=t-1$. The only neighbor of $v$ at distance $t$ from $C$ is $u$. The sets of nearest codewords to $v$ and $u$ are identical, and their words differ from $u$ in coordinate $i$.
2. **[proved]** Let $C$ be a completely regular binary code of positive length. If it is not a coordinate subcube, every coordinate is acceptable. More precisely, if each word at distance $R$ has a unique nearest codeword, all norms are $2R+1$. If each has at least two, the norm at $i$ is $2R+1$ exactly when an edge in direction $i$ joins two words at distance $R$, and is $2R$ otherwise. A coordinate subcube has norm $2R+1$ at each free coordinate. In particular every nonzero completely regular binary linear code is normal, and every coordinate is acceptable when none is identically zero.
3. **[proved]** Let $C$ be a nonzero even binary linear code of positive length with no identically-zero coordinate, covering radius $R\ge4$, and minimum distance $d\ge 2R-2$. If there is an unacceptable coordinate $i$, then $d=2R-2$ and there is a syndrome whose leaders partition all $n-1$ other coordinates into blocks of size $R-1$. Consequently all coordinates are acceptable if $(R-1)\nmid(n-1)$, or if $C$ is self-orthogonal and $R$ is even. When $n=3(R-1)+1$, at most one coordinate is unacceptable, so $C$ is normal at this length as well.

## Details

Write $\rho(x)=d(x,C)$ and let $\mathcal L(x)$ be the set of nearest codewords to $x$. An outward neighbor of a word $x$ is a word $x+e_h$ with $\rho(x+e_h)=\rho(x)+1$. A terminal word has no outward neighbor. All additions are over $\mathbb F_2$.

### 1. Moving the norm witness

For any fixed $i$, flipping bit $i$ increases one half-code distance by one and decreases the other by one. Their sum is unchanged. Since a word with $\rho(x)=R$ is at distance at least $R$ from each half, $N^{(i)}\ge2R$. If equality holds, every outer word attains the norm and is terminal.

Suppose instead $N^{(i)}\ge2R+1$. Take a maximizer $x$ and a nearest codeword $c$ at distance $j$. If $j=R$, the word $x$ is already terminal. When $j=R$ and $x_i=c_i$, the distance $\Delta$ to the opposite half is at least $R+1$. Flipping $i$ gives distances $R+1$ and $\Delta-1$ to the two halves. The covering radius forces $\Delta=R+1$. Hence if $N^{(i)}>2R+1$ and $j=R$, the chosen $x$ already differs at $i$ from its nearest word.

For the case $j<R$, orient the bit of $x$ so it differs from $c_i$, flipping $i$ if necessary. Its distance from the half containing $c$ rises by at most one, to at most $j+1\le R$. The other half is at distance at least $2R-j\ge R+1$, so $c$ is still nearest. Follow any sequence of outward neighbors until a terminal word $u$ is reached. Along every step the distance to $c$ also rises by one, by the triangle inequality and nearestness before the step. Thus $c$ stays nearest, none of its mismatch positions is flipped, and the $i$ bit still differs from $c_i$. The distance to the opposite half can decrease by at most one per step, so the norm sum never decreases. This proves the claim about attainment at terminal words. For the obstruction below, an unacceptable witness with $x_i\ne c_i$ and $j=R$ can be used directly, as in the first case above.

Assume $N^{(i)}>2R+1$ and use such a terminal maximizer $u$ differing at $i$ from its nearest word $c$. Every nearest word to $u$ differs at $i$, since otherwise the norm sum would be $2\rho(u)$. Set $t=\rho(u)$ and $v=u+e_i$. Then $\rho(v)=t-1$ as witnessed by $c$ and the triangle inequality. Every nearest word to $u$ is nearest to $v$. Conversely any nearest word to $v$ must agree with $v$ at $i$, since otherwise it would be at distance $t-2$ from $u$. Therefore $\mathcal L(u)=\mathcal L(v)$.

If a second outward step of $v$ existed, use coordinate $h\ne i$ so that $\rho(v+e_h)=t$. Let $w=u+e_h$. Terminality gives $\rho(w)\le t$. If a nearest word to $w$ differed from $w$ at $i$, it would be at distance at most $t-1$ from $v+e_h$, a contradiction. Thus every nearest word to $w$ agrees with $w$ at $i$. Such a word is in the opposite half to $c$ and is within $t+1$ of $u$. This contradicts the norm sum at $u$. This square argument proves Claim 1.

### 2. Completely regular codes

A binary code is completely regular if the number of neighbors in each layer of its distance partition depends only on the layer of the current word. In particular, for words of distance $j$, the numbers $b_j$ of outward neighbors and $c_j$ of inward neighbors are constant. For $j<R$ we have $b_j>0$, since a shortest Hamming path from a codeword to an outer word contains an edge from layer $j$ to layer $j+1$.

Let $g_j$ be the number of nearest codewords at any word of layer $j$. These counts are constant because $g_j=c_1c_2\cdots c_j/j!$ for $j\ge1$. Indeed there are $c_1\cdots c_j$ ordered paths down to the code, while each nearest codeword contributes $j!$ paths by permuting the differing coordinates. Consider first any binary code with positive $R$ having $b_j>0$ at every word of distance below $R$, and constant $g_R$ and $g_{R-1}$ on the two final layers. These weaker hypotheses suffice for the multiple-nearest case.

If $g_R>1$, for each outer word $u$ and each $i$ there is a nearest codeword agreeing with $u$ at $i$. Indeed, if all nearest words differed at $i$, then $v=u+e_i$ would be in layer $R-1$ and $\mathcal L(u)=\mathcal L(v)$ by the argument of Claim 1. Hence $g_R=g_{R-1}$. For every index $h$ in the error support of any one nearest codeword at $u$, the word $u+e_h$ is in layer $R-1$. Its $g_{R-1}$ nearest words are exactly the nearest words to $u$ that differ at $h$. Thus every nearest word at $u$ differs at every index in the chosen size-$R$ error support. They must all be the same codeword, a contradiction. An unacceptable coordinate would have a terminal witness by Claim 1, which by outward extension would be in layer $R$. This proves acceptability of every coordinate, including nonemptiness of its halves. Alternatively, a constant coordinate would itself give a terminal word with no agreeing nearest codeword by starting with a word mismatching that coordinate and extending outward.

For the exact norm, let $x$ be a norm maximizer. If $\rho(x)=j<R$ and its norm sum is at least $2R+1$, orient $x_i$ to mismatch a nearest word $c$ and go outward in the manner of Claim 1 until an outer $u$. A nearest codeword at $u$ agreeing at $i$ belongs to the opposite half to $c$. Its distance from the original $x$ is at most $2R-j$ if a flip was used, since the path from the flipped word to $u$ has length $R-j-1$. With no flip the same bound follows from a path of length $R-j$. Thus the norm sum at the original $x$ is at most $2R$. It follows that a norm of $2R+1$ is attained at a word of distance $R$. For an outer $u$ with a nearest word agreeing at $i$, denote the distance to the other half by $d'$. The distance of $u+e_i$ from the code is $\min(R+1,d'-1)$. Both it and $u$ are outer exactly when $d'=R+1$. This proves the exact norm characterization when $g_R>1$.

Now assume complete regularity and $g_R=1$. Nearest codewords are unique at every word because every lower word has an outward extension to the outer layer, and every initial nearest word stays nearest along it. If $R=0$ the code is the full cube. Let $R>0$, and write $E_u$ for the error support of an outer word $u$ relative to its unique nearest word. For $h\notin E_u$ the word $u+e_h$ is outer. A word at distance $R-1$ from $u+e_h$ would be a second nearest word at $u$, since the old nearest word is now at distance $R+1$.

If $b_{R-1}\ge2$, Claim 1 gives normality in every nonconstant coordinate. A constant coordinate is impossible: starting with a word that mismatches it and going outward produces an outer $u$ with that coordinate $i$ in $E_u$. Apply the square construction from Claim 1 to $v=u+e_i$ and its second outward neighbor. The resulting outer word $u+e_h$ has a nearest codeword agreeing at $i$, a contradiction. More generally, for each $i$ start with any outer $u$. If $i\notin E_u$, then $u+e_i$ is outer. If $i\in E_u$, the second outward neighbor at $u+e_i$ produces an outer $u+e_h$ with $i\notin E_{u+e_h}$, by the same square. Thus every direction has an edge in the outer layer, which forces norm $2R+1$ because the nearest words at its endpoints lie in different halves.

It remains that $b_{R-1}=1$. Let $u$ be outer with unique nearest word $c$. For $h\notin E_u$ and $i\in E_u$, the word $u+e_i$ has only one outward neighbor $u$. Hence $u+e_i+e_h$ is not outer. Since $u+e_h$ is outer, $u+e_i+e_h$ is in layer $R-1$, and this means $i\in E_{u+e_h}$. The two error supports have size $R$, so $E_{u+e_h}=E_u$ and the unique nearest word to $u+e_h$ is $c+e_h$. Conversely $c+e_i$ cannot be a codeword for $i\in E_u$, since it would be closer to $u$. Thus the coordinates of the codeword-neighbors of $c$ are precisely the complement of $E_u$.

Every $c$ has an outward extension to an outer word for which it is nearest. The preceding description of its neighbors shows that every such outer word has the same error support, say $E_c$. Any word nearest to $c$ can be extended outward, so its error support is contained in $E_c$. Every subset of $E_c$ does give a word nearest to $c$, by taking a shortest path to that outer extension and using uniqueness. Thus the set of words nearest to $c$ is a coordinate subcube on the directions $E_c$. If $c'=c+e_h$ is a codeword-neighbor of $c$ and $i\in E_c\setminus E_{c'}$, then $c'+e_i$ is also a codeword. This gives the word $c+e_i$ two nearest codewords, a contradiction. Therefore $E_c=E_{c'}$, since they have the same size. Starting at one codeword and repeatedly taking its codeword-neighbors fills the coordinate subcube on the complementary directions. The nearest cells of this subcube cover the whole ambient cube, leaving no other codeword. The code is a coordinate subcube as claimed. Its free-coordinate norm is $2R+1$ by evaluating the fixed-coordinate mismatches and the one-bit choice in that free direction.

### 3. Even linear codes near the quasi-perfect bound

Assume the hypotheses of Claim 3. A standard linear-code bound gives $N^{(i)}\le n$ at every coordinate with both halves nonempty. To see this, in the two uniform half-codes together each coordinate takes both values equally often, so the sum of the two expected distances from any $x$ is $n$, bounding the sum of the minima. Thus any unacceptable coordinate requires $n>2R+1$.

Since $C$ is even, passing to a neighbor changes the parity of every distance to $C$, so it always changes $\rho$ by exactly one. Use the terminal edge of Claim 1 at an unacceptable $i$. Every $h\ne i$ gives an inward neighbor of $v$, since $v+e_i$ is its sole outward neighbor. This means $h$ belongs to some error support of a nearest codeword at $v$, and $i$ belongs to none. These error supports are the syndromic leaders of $v$, all of size $t-1$. Their union has size $n-1>t-1$, so at least two are distinct. The symmetric difference of any two distinct leaders is a codeword, hence
$$
2R-2\le d\le 2(t-1)\le 2R-2.
$$
Equality forces $t=R$, $d=2R-2$, and all distinct leaders disjoint. They partition the complement of $i$ into sets of size $s=R-1$. This proves the divisibility claim. If $C$ is self-orthogonal and $s$ is odd, take three distinct blocks $A,B,D$, which exist since $n>2R+1$. The two codewords supported on $A\cup B$ and $A\cup D$ have odd intersection, a contradiction.

Finally let $n=3s+1$ and $s\ge3$, and suppose that $i\ne j$ are both unacceptable. Write their partitions as $A_1,A_2,A_3$ of the complement of $i$, and $B_1,B_2,B_3$ of the complement of $j$, with $j\in A_1$ and $i\in B_1$. The supports $A_2\cup A_3$ and $B_2\cup B_3$ both lie in the $3s-1$ coordinates outside $\{i,j\}$ and each has size $2s$. They therefore intersect in at least $s+1$ positions. Since both support codewords, the minimum distance $2s$ forces their equality. In the common union, fix $a,b\in\{2,3\}$. The codewords on $A_1\cup A_a$ and $B_1\cup B_b$ are distinct because one contains $j$ and the other contains $i$ exclusively. Their intersection includes the common $s-1$ coordinates of $A_1\setminus\{j\}=B_1\setminus\{i\}$. The minimum distance bounds their total intersection by $s$, so $|A_a\cap B_b|\le1$. The sets $B_2,B_3$ partition the common union and thus cover $A_a$ by at most two elements, contradicting $s\ge3$.

## Verification

The arguments use Hamming distances and both exact half-code distances, as in the frozen Lean statement. The outward path keeps an initial nearest word and its mismatch in the distinguished coordinate. The square uses one terminal distance inequality and the fact that changing the distinguished bit changes the distance to each half by exactly one. For Claim 3, all statements about intersections use codewords formed by adding leaders of the same syndrome, with no assumption on how their supports are distributed outside the proved partition. No numerical premise or Lean certification is used.

As a finite cross-check, I enumerated the $65{,}808$ nonempty binary codes of lengths one through four. The check covers all $244$ completely regular codes in this range, including $124$ that are not coordinate subcubes. It also checks the terminal obstruction on $1{,}024$ unacceptable coordinate instances with both half-codes nonempty.

```python
from itertools import combinations

counts = [0, 0, 0, 0]
for n in range(1, 5):
    words = range(1 << n)
    bits = [1 << i for i in range(n)]
    hamming = [[(x ^ y).bit_count() for y in words] for x in words]
    for size in range(1, len(words) + 1):
        for code in combinations(words, size):
            distance = [min(hamming[x][c] for c in code) for x in words]
            radius = max(distance)
            outward = [sum(distance[x ^ b] > distance[x] for b in bits) for x in words]
            nearest = [{c for c in code if hamming[x][c] == distance[x]} for x in words]
            active = [b for b in bits if any((c ^ code[0]) & b for c in code)]
            subcube = len(code) == 1 << len(active)

            profiles = {}
            for x in words:
                profile = tuple(sorted(distance[x ^ b] for b in bits))
                profiles.setdefault(distance[x], set()).add(profile)
            regular = all(len(layer) == 1 for layer in profiles.values())
            counts[0] += 1
            counts[1] += regular
            counts[2] += regular and not subcube
            if regular and not subcube:
                assert len(active) == n

            for bit in active:
                halves = ([c for c in code if not c & bit], [c for c in code if c & bit])
                sums = [sum(min(hamming[x][c] for c in half) for half in halves) for x in words]
                norm = max(sums)
                witnesses = [u for u in words if outward[u] == 0 and sums[u] == norm]
                assert witnesses
                if norm > 2 * radius + 1:
                    counts[3] += 1
                    assert any(
                        distance[u ^ bit] + 1 == distance[u] and outward[u ^ bit] == 1
                        and nearest[u ^ bit] == nearest[u]
                        and all((u ^ c) & bit for c in nearest[u])
                        for u in witnesses
                    )
                if regular:
                    top_edge = any(distance[x] == distance[x ^ bit] == radius for x in words)
                    assert norm == 2 * radius + top_edge

assert counts == [65808, 244, 124, 1024]
```

## Dead ends

In a general linear code the last two layers need not have uniform nearest-word counts, and some local maxima occur below the covering radius. A terminal edge with one outward neighbor and unchanged nearest words can therefore occur. The proof of Claim 3 exploits both parity and the minimum distance near $2R$. For larger discrepancies between minimum distance and covering radius, the leader supports required by the same obstruction can overlap. The unrestricted statement remains open.

A separate approach to the first-order Reed–Muller subproblem is to ask whether the Walsh spectrum of every Boolean function has span at least twice the minimum possible maximum absolute Walsh coefficient. This is exactly normality for those codes because the span is divisible by four and the maximum absolute coefficient is even. Recent work determines the maximum nonlinearity in nine variables as $242$, so the remaining normality condition there is a Walsh span of at least $56$. Parseval with a bounded asymmetric interval does not suffice, and the Walsh sign changes that normalize residues in the covering-radius proof do not preserve the span. This attempt leaves that subproblem open.

## Novelty check

I compared the results with Graham–Sloane, Hou's quasi-perfect result, Etzion–Greenberg–Honkala, and the primary definitions and constructions for completely regular codes. I searched for “completely regular binary codes normality acceptable coordinate,” “abnormal completely regular binary covering code,” “coset graph distance regular norm code,” and “even binary code normal 2R−2.” Etzion–Greenberg–Honkala obtain abnormal codes from certain Preparata codes by modifying their words, rather than asserting abnormality of the original completely regular codes. I did not find the general completely regular result or the partition and three-block criteria for even codes. The December 3 wave handles the self-orthogonal case $R=4,d=6$ by local projections. The terminal-edge argument covers that case and all even $R$ at $d=2R-2$.

## References

- Earlier attempts [2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md](2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md), [2026-12-01-gemini-4-neon-search-and-structure.md](2026-12-01-gemini-4-neon-search-and-structure.md), [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md), and [2026-12-03-codex-wave-normality.md](2026-12-03-codex-wave-normality.md).
- R. L. Graham and N. J. A. Sloane, [On the covering radius of codes](https://neilsloane.com/doc/Me114.pdf), *IEEE Trans. Inf. Theory*, 1985.
- P. Solé, [Completely regular codes and completely transitive codes](https://doi.org/10.1016/0012-365X(90)90152-8), *Discrete Math.*, 1990.
- X.-D. Hou, [Binary linear quasi-perfect codes are normal](https://doi.org/10.1109/18.75258), *IEEE Trans. Inf. Theory*, 1991.
- T. Etzion, G. Greenberg, and I. S. Honkala, [Normal and abnormal codes](https://etzion.net.technion.ac.il/files/2016/02/P30.pdf), *IEEE Trans. Inf. Theory*, 1993.
- N. I. Gillespie and C. E. Praeger, [New characterisations of the Nordstrom–Robinson codes](https://doi.org/10.1112/blms.12016), *Bull. Lond. Math. Soc.*, 2017, for completely regular nonlinear families.
- X.-D. Hou, E. Sabo, and F. Slaughter, [The covering radius of RM(1,9) is precisely 242](https://arxiv.org/abs/2611.00070), 2026 preprint.
